#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""自建记账应用 v1（本地优先 + JSONL）。
只用 Python 标准库。数据是唯一的 JSONL 文件，追加写：
新增一条写一行；改一条、删一条都追加新行（同 uuid、新的 updated_at，删除用 deleted=true），
不原地改文件。当前状态 = 每个 uuid 的最后一行（deleted 的不显示）。

启动：python app.py
配置：config.json（数据文件路径、端口、账本、每张卡的账单日）。
环境变量：BOOKKEEP_DATA（数据文件路径）、BOOKKEEP_PORT（端口）会覆盖配置。
"""
import calendar
import functools
import html
import io
import json
import os
import re
import sys
import threading
import time

# exe 优先运行同目录的外置 app.py（改代码同步过去重启即可，不用重新打包）；
# 外置文件不存在或读不了时用内置代码。BOOKKEEP_EXTERNAL=0 可关掉。
if getattr(sys, "frozen", False) and os.environ.get("BOOKKEEP_EXTERNAL") != "0" \
        and not os.environ.get("BOOKKEEP_EXTERNAL_LOADED"):
    _ext = os.path.join(os.path.dirname(os.path.abspath(sys.executable)), "app.py")
    if os.path.isfile(_ext):
        try:
            with open(_ext, encoding="utf-8") as _f:
                _src = _f.read()
            os.environ["BOOKKEEP_EXTERNAL_LOADED"] = "1"
            os.environ["BOOKKEEP_APP_PY"] = _ext  # 标记加载的是外置这份
            exec(compile(_src, _ext, "exec"), {"__name__": "__main__", "__file__": _ext})
            sys.exit(0)
        except SystemExit:
            raise
        except Exception as _e:
            import traceback
            sys.stderr.write("[loader] 外置 app.py 加载失败，回退内置：" + str(_e) + "\n")
            sys.stderr.write(traceback.format_exc())
import zipfile
from datetime import date, datetime, timedelta

VERSION = "0.4.0"
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, quote, unquote, urlparse
from decimal import Decimal, InvalidOperation, ROUND_HALF_UP

MAX_BODY = 32 * 1024 * 1024          # 单次请求体上限 32MB
MAX_PACKAGE = 64 * 1024 * 1024       # 同步包解压后大小上限 64MB
MAX_PACKAGE_LINES = 200000           # 同步包行数上限

ZERO = Decimal("0")
ONE = Decimal("1")
CENT = Decimal("0.01")
EPS = Decimal("0.005")               # 分位显示阈值（与 money() 的 0.005 口径一致）


def dec(v):
    """金额转 Decimal：float 先经 str() 去掉二进制尾差，字符串/Decimal 取十进制字面量。"""
    if isinstance(v, Decimal):
        return v
    if v is None or v == "":
        return ZERO
    try:
        return Decimal(str(v))
    except (InvalidOperation, ValueError, TypeError):
        return ZERO


def fnum(v):
    """量化到分并返回 float，供写回 JSONL 与 HTML/JS 数值使用（保持原有存储类型不变）。"""
    return float(dec(v).quantize(CENT, rounding=ROUND_HALF_UP))


def strict_amount(v, label="金额"):
    """表单金额严格校验：非法/NaN/Inf/超范围一律拒绝，不静默按 0 落库。
    支持四则算式（如 36.9+12.9、100÷3），安全解析求值不用 eval。"""
    txt = str(v).strip().replace("×", "*").replace("÷", "/").replace("−", "-")
    try:
        d = Decimal(txt)
    except (InvalidOperation, ValueError, TypeError):
        d = _eval_amount_expr(txt, label, v)
    if not d.is_finite() or abs(d) > Decimal("1e12"):
        raise ValueError(f"{label}超出允许范围：{v}")
    return d.quantize(CENT, rounding=ROUND_HALF_UP)


def _eval_amount_expr(txt, label, orig):
    """递归下降解析 + - * / 括号一元负号，Decimal 计算；非法抛 ValueError。"""
    import re as _re
    toks = _re.findall(r"\d+(?:\.\d*)?|\.\d+|[+\-*/()]", txt)
    if not toks or "".join(toks) != txt.replace(" ", ""):
        raise ValueError(f"{label}不是合法数字：{orig}")
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def take():
        t = peek(); pos[0] += 1; return t

    def parse_expr():
        val = parse_term()
        while peek() in ("+", "-"):
            op = take(); rhs = parse_term()
            val = val + rhs if op == "+" else val - rhs
        return val

    def parse_term():
        val = parse_factor()
        while peek() in ("*", "/"):
            op = take(); rhs = parse_factor()
            if op == "*":
                val = val * rhs
            else:
                if rhs == 0:
                    raise ValueError(f"{label}算式除数为 0：{orig}")
                val = val / rhs
        return val

    def parse_factor():
        t = take()
        if t is None:
            raise ValueError(f"{label}算式不完整：{orig}")
        if t == "-":
            return -parse_factor()
        if t == "+":
            return parse_factor()
        if t == "(":
            val = parse_expr()
            if take() != ")":
                raise ValueError(f"{label}算式括号不配对：{orig}")
            return val
        try:
            return Decimal(t)
        except InvalidOperation:
            raise ValueError(f"{label}不是合法数字：{orig}")

    out = parse_expr()
    if pos[0] != len(toks):
        raise ValueError(f"{label}算式不合法：{orig}")
    return out


# 破坏性操作的一次性确认 token：页面渲染时签发，提交后立即消费，重放/伪造直接拒绝
_CONFIRM_TOKENS = {}


def new_confirm_token():
    import secrets
    tok = secrets.token_urlsafe(16)
    with _state_lock:
        now = time.time()
        for k in [k for k, v in _CONFIRM_TOKENS.items() if v < now]:
            _CONFIRM_TOKENS.pop(k, None)
        if len(_CONFIRM_TOKENS) > 500:
            for k in list(_CONFIRM_TOKENS)[:100]:
                _CONFIRM_TOKENS.pop(k, None)
        _CONFIRM_TOKENS[tok] = now + 3600
    return tok


def check_confirm_token(tok):
    if not tok:
        raise ValueError("确认已失效，请刷新页面后重新操作")
    with _state_lock:
        exp = _CONFIRM_TOKENS.pop(tok, None)
    if exp is None or exp < time.time():
        raise ValueError("确认已失效，请刷新页面后重新操作")


# 待确认操作暂存：第一次 POST 只存下表单并 303 跳到 GET 确认页（PRG），
# 确认页不再是 POST 返回的页面。否则删除后按返回会回到那个 POST 页面，
# WebView 无缓存（页面 no-store）就报 net::ERR_CACHE_MISS。
_PENDING_CONFIRMS = {}


def new_pending_confirm(path, form):
    import secrets
    cid = secrets.token_urlsafe(16)
    with _state_lock:
        now = time.time()
        for k in [k for k, v in _PENDING_CONFIRMS.items() if v["exp"] < now]:
            _PENDING_CONFIRMS.pop(k, None)
        if len(_PENDING_CONFIRMS) > 100:
            for k in list(_PENDING_CONFIRMS)[:20]:
                _PENDING_CONFIRMS.pop(k, None)
        _PENDING_CONFIRMS[cid] = {"path": path,
                                  "form": {k: list(v) for k, v in form.items()},
                                  "exp": now + 3600, "done": False, "back": ""}
    return cid


def pending_confirm(cid):
    with _state_lock:
        return _PENDING_CONFIRMS.get(cid or "")


def audit_log(action, detail=""):
    """破坏性/写操作审计日志（同步文件夹根目录 audit.jsonl，不进同步包）。"""
    try:
        line = json.dumps({"ts": now_str(), "space": CURRENT_SPACE_ID,
                           "action": action, "detail": detail}, ensure_ascii=False)
        with open(os.path.join(HERE, "audit.jsonl"), "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception as ex:
        print("审计日志写入失败：" + str(ex), file=sys.stderr)

HERE = os.environ.get("BOOKKEEP_HOME") or (
    os.path.dirname(os.path.abspath(sys.executable)) if getattr(sys, "frozen", False)
    else os.path.dirname(os.path.abspath(__file__)))


def sync_display_dir():
    """同步页要告诉用户同步哪个目录：手机端 HERE 是 App 内部副本目录，
    真正的同步文件夹在 BOOKKEEP_DATA 指向的外部目录。"""
    data = os.environ.get("BOOKKEEP_DATA")
    if data:
        d = os.path.dirname(os.path.abspath(data))
        if os.path.basename(d) == "default" and \
                os.path.basename(os.path.dirname(d)) == "spaces":
            d = os.path.dirname(os.path.dirname(d))
        return d
    return HERE

# 诊断：当前加载的 app.py 路径，用于排查 exe 是否读到了外置 app.py
APP_PY_LOADED = os.environ.get("BOOKKEEP_APP_PY") or os.path.abspath(
    os.path.join(HERE, "app.py") if getattr(sys, "frozen", False) else __file__)


def _migrate_default_space():
    """默认记账空间迁移到 spaces/default/（与其它空间同构，结构清爽）。
    旧布局：根目录 config.json + config.data_file 指向的数据文件（如 data/records.jsonl
    或同步文件夹根目录 records.jsonl）。首次启动发现旧布局且 spaces/default 不存在时，
    先把旧 config+数据备份到 backup-before-space-migrate-<时间>/，校验复制无误后
    迁移进去并移除旧文件。spaces/default 已存在则直接用它（旧文件若被同步软件
    带回来也不覆盖）。BOOKKEEP_NO_MIGRATE=1 可跳过（测试用）。"""
    # 手机端启动器（loader.py）会设置 BOOKKEEP_DATA，直接指向同步文件夹里的
    # spaces/default/records.jsonl。这种情况必须跳过迁移：迁移会把那个文件复制进
    # App 私有目录再删掉，手机端随后就只剩空账本。
    if os.environ.get("BOOKKEEP_DATA"):
        # 手机端 config 必须跟数据文件放同一同步目录：loader 每次启动会
        # 用外部/内置配置覆盖 App 内部 config.json，开关等保存写内部
        # 重开就被冲掉（ignore_balance 保存不到就是这个原因）。
        _ext_cfg = os.path.join(
            os.path.dirname(os.path.abspath(os.environ["BOOKKEEP_DATA"])),
            "config.json")
        if os.path.exists(_ext_cfg):
            return _ext_cfg
        _here_cfg = os.path.join(HERE, "config.json")
        if os.path.exists(_here_cfg):
            try:
                import shutil as _sh2
                os.makedirs(os.path.dirname(_ext_cfg), exist_ok=True)
                _sh2.copyfile(_here_cfg, _ext_cfg)
                return _ext_cfg
            except OSError:
                pass
        return _here_cfg
    default_dir = os.path.join(HERE, "spaces", "default")
    default_cfg = os.path.join(default_dir, "config.json")
    if os.path.exists(default_cfg):
        return default_cfg
    legacy_cfg = os.path.join(HERE, "config.json")
    if os.environ.get("BOOKKEEP_NO_MIGRATE") == "1":
        return legacy_cfg
    import hashlib as _hl, shutil as _sh
    os.makedirs(default_dir, exist_ok=True)
    if not os.path.exists(legacy_cfg):
        # 全新安装：直接在 spaces/default 建默认空间
        with open(default_cfg, "w", encoding="utf-8") as f:
            json.dump({"data_file": "records.jsonl", "ledgers": ["日常账本"]},
                      f, ensure_ascii=False, indent=1)
            f.write("\n")
        open(os.path.join(default_dir, "records.jsonl"), "a",
             encoding="utf-8").close()
        return default_cfg
    with open(legacy_cfg, encoding="utf-8") as f:
        cfg = json.load(f)
    orig_data = cfg.get("data_file", "records.jsonl")
    legacy_data = orig_data if os.path.isabs(orig_data) else os.path.join(HERE, orig_data)
    # 迁移前备份旧 config + 数据文件（+ spaces.json）
    stamp = datetime.now().strftime("%Y%m%d%H%M%S")
    backup_dir = os.path.join(HERE, "backup-before-space-migrate-" + stamp)
    n = 1
    while os.path.exists(backup_dir):
        n += 1
        backup_dir = os.path.join(HERE, f"backup-before-space-migrate-{stamp}-{n}")
    os.makedirs(backup_dir)
    _sh.copyfile(legacy_cfg, os.path.join(backup_dir, "config.json"))
    if os.path.exists(os.path.join(HERE, "spaces.json")):
        _sh.copyfile(os.path.join(HERE, "spaces.json"),
                     os.path.join(backup_dir, "spaces.json"))
    new_data = os.path.join(default_dir, "records.jsonl")
    if os.path.exists(legacy_data):
        _sh.copyfile(legacy_data,
                     os.path.join(backup_dir, os.path.basename(legacy_data)))
        _sh.copyfile(legacy_data, new_data)
        def _sha(path):
            h = _hl.sha256()
            with open(path, "rb") as fh:
                for chunk in iter(lambda: fh.read(1 << 20), b""):
                    h.update(chunk)
            return h.hexdigest()
        if _sha(legacy_data) != _sha(new_data):
            raise RuntimeError("默认空间迁移校验失败，旧数据未动，备份在 " + backup_dir)
    else:
        open(new_data, "a", encoding="utf-8").close()
    # data_file 统一存相对路径：配置跟着同步文件夹走，换一台电脑（盘符不同）也能用
    cfg["data_file"] = "records.jsonl"
    with open(default_cfg, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=1)
        f.write("\n")
    with open(default_cfg, encoding="utf-8") as f:
        json.load(f)  # 写坏了就报错，旧文件还在
    # 校验通过才移除旧文件（备份目录里留有副本）
    os.remove(legacy_cfg)
    if os.path.exists(legacy_data) and os.path.abspath(legacy_data) != os.path.abspath(new_data):
        os.remove(legacy_data)
    # 旧版 images/ 目录（挖财导入附件等）迁到 spaces/default/attachments/
    _legacy_att = os.path.join(HERE, "images")
    if os.path.isdir(_legacy_att):
        _dst_att = os.path.join(default_dir, "attachments")
        os.makedirs(_dst_att, exist_ok=True)
        for _f in os.listdir(_legacy_att):
            _src = os.path.join(_legacy_att, _f)
            _tgt = os.path.join(_dst_att, _f)
            if os.path.isfile(_src) and not os.path.exists(_tgt):
                _sh.copy2(_src, _tgt)
        try:
            _sh.rmtree(_legacy_att)
        except OSError:
            pass
    # 旧版 attachments/（根目录下的）也搬到 default
    _legacy_att2 = os.path.join(HERE, "attachments")
    if os.path.isdir(_legacy_att2) and os.path.abspath(_legacy_att2) != os.path.abspath(
            os.path.join(default_dir, "attachments")):
        _dst_att = os.path.join(default_dir, "attachments")
        os.makedirs(_dst_att, exist_ok=True)
        for _f in os.listdir(_legacy_att2):
            _src = os.path.join(_legacy_att2, _f)
            _tgt = os.path.join(_dst_att, _f)
            if os.path.isfile(_src) and not os.path.exists(_tgt):
                _sh.copy2(_src, _tgt)
        try:
            _sh.rmtree(_legacy_att2)
        except OSError:
            pass
    return default_cfg


CONFIG_PATH = _migrate_default_space()

with open(CONFIG_PATH, encoding="utf-8") as f:
    CONFIG = json.load(f)
# 配置三方合并基准：上次读/写磁盘时的快照与文件戳。同步软件把新 config
# 送进来后，旧内存整份写回会把新配置冲掉（类别被带回就是这么来的）。
import copy as _copy_mod
_CFG_BASE = _copy_mod.deepcopy(CONFIG)
def _cfg_stamp_of(path):
    try:
        st = os.stat(path)
        return (st.st_mtime_ns, st.st_size)
    except OSError:
        return None
_CFG_STAMP = _cfg_stamp_of(CONFIG_PATH)

DATA_FILE = os.environ.get("BOOKKEEP_DATA") or CONFIG.get("data_file", "records.jsonl")
if not os.path.isabs(DATA_FILE):
    DATA_FILE = os.path.join(os.path.dirname(CONFIG_PATH), DATA_FILE)
elif not os.path.exists(DATA_FILE):
    # 配置来自另一台电脑时绝对路径会失效，退回本机空间目录下的记录文件
    DATA_FILE = os.path.join(os.path.dirname(CONFIG_PATH), "records.jsonl")
HOST = CONFIG.get("host", "0.0.0.0")
PORT = int(os.environ.get("BOOKKEEP_PORT") or CONFIG.get("port", 8899))
LEDGERS = CONFIG.setdefault("ledgers", ["日常账本"])
HISTORICAL_LEDGERS = CONFIG.get("historical_ledgers", [])
STMT_DAY = {k: int(v) for k, v in CONFIG.get("statement_day", {}).items()}
DEFAULT_MEMBER = CONFIG.get("default_member", "")
TYPES = ["支出", "收入", "转账"]
LOAN_TYPES = ("借入", "借出", "还款", "收款")
# 界面/搜索用的语义类型：借贷是转账的 cat1 细分，落库 type 只有三种
SEMANTIC_TYPES = ["支出", "收入", "转账", "借入", "借出", "还款", "收款"]
# 转账大类固定（不可改名删除，只能改小类）；支出/收入大类可新增改名删除
INCOME_GROUPS = {
    "工作收入": ["工资薪水", "奖金", "兼职外快", "福利补贴"],
    "往来收入": ["报销款", "公积金", "应收款"],
    "人情收入": ["红包", "礼金"],
    "投资收入": ["租金", "利息", "分红", "基金", "股票", "余额宝", "理财产品", "证券期货", "外汇", "贵金属"],
    "经营收入": ["营业收入"],
    "其他收入": ["赔付款", "生活费", "回收款", "其他收入", "退款返款", "漏记款"],
}
INCOME_CAT1 = {sub: grp for grp, subs in INCOME_GROUPS.items() for sub in subs}
TRANSFER_GROUPS = ["转账", "借入", "借出", "还款", "收款"]
FIXED_CAT1 = {"transfer": list(TRANSFER_GROUPS)}


def income_group(cat2, cat1=""):
    # 收入大类可改：记录里已有大类就以它为准（改名后的新名不能被默认分组覆盖）；
    # 旧数据 cat1 为空或旧占位「收入」时才按小类查默认分组
    if cat1 and cat1 != "收入":
        return cat1
    return INCOME_CAT1.get(cat2 or "", "其他收入")


def cat_dict(kind, raw=None):
    """类别配置统一成 大类->[小类] dict（兼容旧 income/transfer 平铺 list）。"""
    if raw is None:
        raw = (CONFIG.get("categories", {}) or {}).get(kind)
    if isinstance(raw, dict):
        out = {k: list(v or []) for k, v in raw.items()}
    elif isinstance(raw, list):
        out = {}
        if kind == "income":
            for v in raw:
                out.setdefault(income_group(v), []).append(v)
        elif kind == "transfer":
            out["转账"] = [v for v in raw if v not in LOAN_TYPES]
        else:
            out = {"": list(raw)}
    else:
        out = {}
    # 转账固定大类补齐（顺序固定），借贷小类默认同名（小类必填、显示去重）
    for grp in FIXED_CAT1.get(kind, []):
        out.setdefault(grp, [])
    if kind in FIXED_CAT1:
        out = {grp: out.get(grp, []) for grp in FIXED_CAT1[kind]}
    if kind == "transfer":
        for grp in LOAN_TYPES:
            # 借贷默认同名小类固定：不可改名删除，整表编辑删掉也自动补回
            subs = out.get(grp) or []
            if grp not in subs:
                subs.insert(0, grp)
            out[grp] = subs
        if not out.get("转账"):
            out["转账"] = ["转账"]
    return out


def effective_type(r):
    """还原语义方向：type=转账时按 cat1 区分借入/借出/还款/收款；
    旧数据 type 本身是借贷四类时原样返回（迁移前兼容）。"""
    t = r.get("type")
    if t == "转账":
        c1 = r.get("cat1") or ""
        return c1 if c1 in LOAN_TYPES else "转账"
    return t


def normalize_record_type(r):
    """落库归一化：借贷四类 -> type=转账、cat1=原type、cat2 空填同名小类；
    普通转账 cat1=转账；收入 cat1 空时按默认六组补齐。幂等。"""
    t = r.get("type")
    if t in LOAN_TYPES:
        r["type"] = "转账"
        r["cat1"] = t
        if not (r.get("cat2") or ""):
            r["cat2"] = t
    elif t == "转账":
        if (r.get("cat1") or "") in LOAN_TYPES:
            if not (r.get("cat2") or ""):
                r["cat2"] = r["cat1"]
        else:
            r["cat1"] = "转账"
            if not (r.get("cat2") or ""):
                r["cat2"] = "转账"
    elif t == "收入":
        r["cat1"] = income_group(r.get("cat2"), r.get("cat1") or "")
    return r
# 已删除账户名单在 config.json 的 deleted_accounts 里（个人数据不进代码库）
DELETED_ACCOUNTS = set(CONFIG.get("deleted_accounts", []))

# ===== 记账空间：多套完全独立（账本/账户/类别/商家/标签/成员/记录互不混）=====
# 每套在 spaces/<id>/ 下有自己的 config.json + records.jsonl，默认空间是
# spaces/default/（旧布局启动时自动迁移，见 _migrate_default_space）。
# 空间列表存根目录 spaces.json，显示名在里面，改名不改目录。
CURRENT_SPACE_ID = "default"
CURRENT_SPACE_NAME = "我的记账空间"
SPACES_PATH = os.path.join(sync_display_dir(), "spaces.json")

# 全局状态（CONFIG / DATA_FILE / _state 等）由这把可重入锁串行保护：
# 请求处理、空间切换、后台自动同步都在同一把锁内运行，避免跨空间串写。
_state_lock = threading.RLock()


def _atomic_json_write(path, obj):
    """原子写 JSON：同目录临时文件 + flush/fsync + os.replace。
    避免并发写或进程中断留下半截配置；_state_lock 保证同进程内不互相覆盖。"""
    with _state_lock:
        d = os.path.dirname(os.path.abspath(path))
        os.makedirs(d, exist_ok=True)
        tmp = os.path.join(d, ".%s-%d-%d.tmp" % (
            os.path.basename(path), os.getpid(), threading.get_ident()))
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(obj, f, ensure_ascii=False, indent=1)
                f.write("\n")
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp, path)
        finally:
            if os.path.exists(tmp):
                try:
                    os.remove(tmp)
                except OSError:
                    pass


def spaces_registry():
    try:
        with open(SPACES_PATH, encoding="utf-8") as f:
            reg = json.load(f)
        spaces = [x for x in reg.get("spaces", [])
                  if isinstance(x, dict) and x.get("id") and x.get("name")]
        if spaces and any(x["id"] == "default" for x in spaces):
            cur = reg.get("current") or "default"
            if not any(x["id"] == cur for x in spaces):
                cur = "default"
            return {"current": cur, "spaces": spaces}
    except (OSError, ValueError):
        pass
    return {"current": "default",
            "spaces": [{"id": "default", "name": "我的记账空间"}]}


def _save_registry(reg):
    _atomic_json_write(SPACES_PATH, reg)


def space_dir(space_id):
    return os.path.join(sync_display_dir(), "spaces", space_id)


def _new_space_config():
    import copy as _copy
    return {
        "data_file": "records.jsonl",
        "ledgers": ["日常账本"],
        "categories": _copy.deepcopy(DEFAULT_CATEGORIES),
        "custom_accounts": list(DEFAULT_ACCOUNTS),
        "account_groups": {"现金": "现金", "银行卡": "存款账户", "信用卡": "信用卡",
                           "支付宝": "存款账户", "微信": "存款账户", "公积金": "投资账户"},
        "members": list(DEFAULT_MEMBERS),
        "tags": list(DEFAULT_TAGS),
        "merchants": [],
        "default_member": DEFAULT_MEMBERS[0],
    }


def load_space(space_id):
    """切换到某记账空间：重载该套 config/数据文件等全部全局状态。"""
    global CONFIG, CONFIG_PATH, DATA_FILE, LEDGERS, HISTORICAL_LEDGERS
    global STMT_DAY, DEFAULT_MEMBER, DELETED_ACCOUNTS, ACCT_GROUP_MAP
    global CURRENT_SPACE_ID, CURRENT_SPACE_NAME
    reg = spaces_registry()
    entry = next((x for x in reg["spaces"] if x["id"] == space_id), None)
    if entry is None:
        raise ValueError("记账空间不存在：" + str(space_id))
    d = space_dir(space_id)
    os.makedirs(d, exist_ok=True)
    cfg_path = os.path.join(d, "config.json")
    if not os.path.exists(cfg_path):
        if space_id == "default":
            raise ValueError("默认记账空间的 config.json 不存在")
        with open(cfg_path, "w", encoding="utf-8") as f:
            json.dump(_new_space_config(), f, ensure_ascii=False, indent=1)
            f.write("\n")
    with open(cfg_path, encoding="utf-8") as f:
        cfg = json.load(f)
    data_file = cfg.get("data_file", "records.jsonl")
    if space_id == "default" and os.environ.get("BOOKKEEP_DATA"):
        data_file = os.environ["BOOKKEEP_DATA"]
    if not os.path.isabs(data_file):
        data_file = os.path.join(d, data_file)
    elif not os.path.exists(data_file):
        data_file = os.path.join(d, "records.jsonl")
    CONFIG = cfg
    CONFIG_PATH = cfg_path
    DATA_FILE = data_file
    LEDGERS = CONFIG.setdefault("ledgers", ["日常账本"])
    HISTORICAL_LEDGERS = CONFIG.get("historical_ledgers", [])
    STMT_DAY = {k: int(v) for k, v in CONFIG.get("statement_day", {}).items()}
    DEFAULT_MEMBER = CONFIG.get("default_member", "")
    DELETED_ACCOUNTS = set(CONFIG.get("deleted_accounts", []))
    ACCT_GROUP_MAP = CONFIG.setdefault("account_groups", {})
    CURRENT_SPACE_ID = space_id
    CURRENT_SPACE_NAME = entry["name"]
    globals()["_CFG_BASE"] = _copy_mod.deepcopy(CONFIG)
    globals()["_CFG_STAMP"] = _cfg_stamp_of(CONFIG_PATH)
    if "_state" in globals():
        _state.update(mtime=None, size=None, by_uuid={}, records=[], bad_lines=0)
    return entry


def switch_space(space_id):
    reg = spaces_registry()
    if not any(x["id"] == space_id for x in reg["spaces"]):
        raise ValueError("记账空间不存在：" + str(space_id))
    reg["current"] = space_id
    _save_registry(reg)
    return load_space(space_id)


def create_space(name, source_id="", include_records=False):
    """新建记账空间：source_id 为空=全新（默认账户/类别/账本，无记录）；
    指定来源=复制该空间的结构设置（账本/账户/类别/商家/标签/成员等），
    默认不带记录，include_records 时连记录一起复制。副本完全独立。"""
    import uuid as _u, shutil as _sh, copy as _copy
    name = (name or "").strip()
    if not name:
        raise ValueError("记账空间名字不能为空")
    reg = spaces_registry()
    if any(x["name"] == name for x in reg["spaces"]):
        raise ValueError(f"已经有这个记账空间了：{name}")
    sid = _u.uuid4().hex[:8]
    while os.path.exists(space_dir(sid)) or any(x["id"] == sid for x in reg["spaces"]):
        sid = _u.uuid4().hex[:8]
    d = space_dir(sid)
    os.makedirs(d, exist_ok=True)
    if source_id:
        if not any(x["id"] == source_id for x in reg["spaces"]):
            raise ValueError("来源记账空间不存在")
        src_dir = space_dir(source_id)
        with open(os.path.join(src_dir, "config.json"), encoding="utf-8") as f:
            cfg = _copy.deepcopy(json.load(f))
        src_data = cfg.get("data_file", "records.jsonl")
        if not os.path.isabs(src_data):
            src_data = os.path.join(src_dir, src_data)
        elif not os.path.exists(src_data):
            src_data = os.path.join(src_dir, "records.jsonl")
        cfg["data_file"] = "records.jsonl"
        # 账户名单多靠记录派生；只复制结构时把来源账户写入 custom_accounts，
        # 否则副本账户列表为空。商家/成员/标签同理从来源记录补齐名单。
        try:
            _accts, _merchs, _members, _tags = set(), set(), set(), set()
            if os.path.exists(src_data):
                with open(src_data, encoding="utf-8") as _f:
                    for _line in _f:
                        _line = _line.strip()
                        if not _line:
                            continue
                        _r = json.loads(_line)
                        if _r.get("deleted"):
                            continue
                        for _k in ("account", "account2"):
                            if _r.get(_k):
                                _accts.add(_r[_k])
                        if _r.get("merchant"):
                            _merchs.add(_r["merchant"])
                        if _r.get("member"):
                            _members.add(_r["member"])
                        _tags.update(_r.get("tags") or [])
            cfg["custom_accounts"] = sorted(
                set(cfg.get("custom_accounts", [])) | _accts
                | set(cfg.get("account_groups", {})))
            cfg["merchants"] = sorted(set(cfg.get("merchants", [])) | _merchs)
            cfg["members"] = sorted(set(cfg.get("members", [])) | _members)
            cfg["tags"] = sorted(set(cfg.get("tags", [])) | _tags)
        except (OSError, ValueError):
            pass
        cfg.pop("trash", None)
        cfg.pop("books", None)
        with open(os.path.join(d, "config.json"), "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=1)
            f.write("\n")
        if include_records and os.path.exists(src_data):
            _sh.copyfile(src_data, os.path.join(d, "records.jsonl"))
        else:
            open(os.path.join(d, "records.jsonl"), "a", encoding="utf-8").close()
    else:
        with open(os.path.join(d, "config.json"), "w", encoding="utf-8") as f:
            json.dump(_new_space_config(), f, ensure_ascii=False, indent=1)
            f.write("\n")
        open(os.path.join(d, "records.jsonl"), "a", encoding="utf-8").close()
    reg["spaces"].append({"id": sid, "name": name})
    _save_registry(reg)
    return sid

def rename_space(space_id, new):
    new = (new or "").strip()
    if not new:
        raise ValueError("记账空间新名字不能为空")
    reg = spaces_registry()
    if not any(x["id"] == space_id for x in reg["spaces"]):
        raise ValueError("记账空间不存在")
    if any(x["name"] == new and x["id"] != space_id for x in reg["spaces"]):
        raise ValueError(f"已经有同名的记账空间了：{new}")
    for x in reg["spaces"]:
        if x["id"] == space_id:
            x["name"] = new
    _save_registry(reg)
    if space_id == CURRENT_SPACE_ID:
        globals()["CURRENT_SPACE_NAME"] = new
    return new


def delete_space(space_id):
    """删除记账空间：不能删当前套/默认套；数据目录移到 spaces/.trash 备份，不真删。"""
    import shutil as _sh
    reg = spaces_registry()
    entry = next((x for x in reg["spaces"] if x["id"] == space_id), None)
    if entry is None:
        raise ValueError("记账空间不存在")
    if space_id == "default":
        raise ValueError("默认记账空间不能删除")
    if space_id == CURRENT_SPACE_ID:
        raise ValueError("正在使用的记账空间不能删除，先切换到其他空间")
    src = space_dir(space_id)
    if os.path.isdir(src):
        trash = os.path.join(HERE, "spaces", ".trash")
        os.makedirs(trash, exist_ok=True)
        dst = os.path.join(trash, space_id + "-" +
                           datetime.now().strftime("%Y%m%d%H%M%S"))
        _sh.move(src, dst)
    reg["spaces"] = [x for x in reg["spaces"] if x["id"] != space_id]
    _save_registry(reg)
    return entry["name"]


def _space_files(space_id):
    """某空间的 (config 路径, 数据文件路径, config dict)。"""
    d = space_dir(space_id)
    cfg_path = os.path.join(d, "config.json")
    with open(cfg_path, encoding="utf-8") as f:
        cfg = json.load(f)
    data_file = cfg.get("data_file", "records.jsonl")
    if not os.path.isabs(data_file):
        data_file = os.path.join(d, data_file)
    elif not os.path.exists(data_file):
        data_file = os.path.join(d, "records.jsonl")
    return cfg_path, data_file, cfg


def _safe_filename(s):
    """空间名转安全文件名：去掉路径分隔符和 Windows 非法字符。"""
    s = re.sub(r'[\\/:*?"<>|\x00-\x1f]', "_", str(s or "")).strip(" .")
    return s or "spaces"


def export_space_bytes(space_id):
    """导出整个记账空间为 zip：space.json 元信息 + config.json + records.jsonl。
    同步凭据（WebDAV 密码）和线上同步 ID 不进导出包，避免副本冒充原空间同步。"""
    import copy as _copy
    reg = spaces_registry()
    entry = next((x for x in reg["spaces"] if x["id"] == space_id), None)
    if entry is None:
        raise ValueError("记账空间不存在：" + str(space_id))
    _, data_file, cfg = _space_files(space_id)
    cfg = _copy.deepcopy(cfg)
    cfg["data_file"] = "records.jsonl"
    sync = cfg.get("sync")
    if isinstance(sync, dict):
        sync.pop("webdav_pass", None)
        sync.pop("sync_id", None)
        sync.pop("seen_packages", None)
        sync["enabled"] = False
    meta = {"kind": "bookkeeping-space", "version": 1,
            "space_id": space_id, "name": entry["name"],
            "exported_at": now_str()}
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("space.json", json.dumps(meta, ensure_ascii=False, indent=1))
        z.writestr("config.json", json.dumps(cfg, ensure_ascii=False, indent=1))
        if os.path.exists(data_file):
            z.write(data_file, "records.jsonl")
        else:
            z.writestr("records.jsonl", "")
    return buf.getvalue(), entry["name"]


def import_space_bytes(raw):
    """导入空间 zip 为新空间。ID 已存在（本机已有同 ID 空间）时自动生成新 ID，
    不覆盖现有空间；名称重名自动加「（导入）」后缀。返回 (id, name, 笔数, 说明)。"""
    import uuid as _u
    try:
        z = zipfile.ZipFile(io.BytesIO(raw))
        names = z.namelist()
    except Exception:
        raise ValueError("不是有效的 zip 文件")
    def _find(base):
        hits = [n for n in names if n == base or n.endswith("/" + base)]
        return hits[0] if hits else None
    cfg_name, rec_name, meta_name = _find("config.json"), _find("records.jsonl"), _find("space.json")
    if not cfg_name or not rec_name:
        raise ValueError("zip 里缺少 config.json 或 records.jsonl，不是空间导出包")
    try:
        cfg = json.loads(z.read(cfg_name).decode("utf-8-sig"))
    except Exception:
        raise ValueError("zip 里的 config.json 解析不了")
    if not isinstance(cfg, dict) or not isinstance(cfg.get("ledgers", []), list):
        raise ValueError("zip 里的 config.json 格式不对")
    rec_raw = z.read(rec_name)
    try:
        rec_text = rec_raw.decode("utf-8-sig")
    except Exception:
        raise ValueError("zip 里的 records.jsonl 不是 UTF-8 文本")
    count, seen = 0, set()
    for line in rec_text.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            r = json.loads(line)
        except Exception:
            raise ValueError("records.jsonl 里有解析不了的行，导入已取消")
        if not isinstance(r, dict) or not r.get("uuid") or "ts" not in r:
            raise ValueError("records.jsonl 格式不对（缺 uuid/ts），导入已取消")
        if r["uuid"] not in seen:
            seen.add(r["uuid"])
            if not r.get("deleted"):
                count += 1
    meta = {}
    if meta_name:
        try:
            meta = json.loads(z.read(meta_name).decode("utf-8-sig")) or {}
        except Exception:
            meta = {}
    reg = spaces_registry()
    orig_id = str(meta.get("space_id") or "")
    notes = []
    if re.fullmatch(r"[A-Za-z0-9_-]{1,32}", orig_id) and orig_id != "default" \
            and not any(x["id"] == orig_id for x in reg["spaces"]) \
            and not os.path.exists(space_dir(orig_id)):
        sid = orig_id
    else:
        sid = _u.uuid4().hex[:8]
        while os.path.exists(space_dir(sid)) or any(x["id"] == sid for x in reg["spaces"]):
            sid = _u.uuid4().hex[:8]
        if orig_id:
            notes.append(f"原空间 ID「{orig_id}」与本机已有空间冲突或不可用，"
                         f"已自动换新 ID「{sid}」，没有覆盖任何现有空间")
    name = str(meta.get("name") or "导入的记账空间").strip() or "导入的记账空间"
    if any(x["name"] == name for x in reg["spaces"]):
        base, i = name + "（导入）", 2
        name = base
        while any(x["name"] == name for x in reg["spaces"]):
            name = f"{base[:-1]}{i}）"
            i += 1
        notes.append("名称与现有空间重名，已自动加后缀")
    cfg["data_file"] = "records.jsonl"
    sync = cfg.get("sync")
    if isinstance(sync, dict):
        sync.pop("webdav_pass", None)
        sync.pop("sync_id", None)
        sync.pop("seen_packages", None)
        sync["enabled"] = False
    d = space_dir(sid)
    os.makedirs(d, exist_ok=False)
    try:
        with open(os.path.join(d, "config.json"), "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=1)
            f.write("\n")
        with open(os.path.join(d, "records.jsonl"), "wb") as f:
            f.write(rec_raw)
    except Exception:
        import shutil as _sh
        _sh.rmtree(d, ignore_errors=True)
        raise
    reg["spaces"].append({"id": sid, "name": name})
    _save_registry(reg)
    return sid, name, count, "；".join(notes)


def merge_spaces(source_id, target_id):
    """把来源记账空间合并进目标空间：记录走统一 merge_records（uuid 去重、
    新者胜、墓碑生效、冲突进列表）；账本/账户/类别/商家/标签/成员取并集，
    同名合并（目标已有设置优先）。合并前备份目标空间；来源空间保留不删。
    返回 (统计dict, 来源名, 目标名, 备份目录)。"""
    import shutil as _sh
    if source_id == target_id:
        raise ValueError("来源空间和目标空间不能是同一个")
    reg = spaces_registry()
    src = next((x for x in reg["spaces"] if x["id"] == source_id), None)
    tgt = next((x for x in reg["spaces"] if x["id"] == target_id), None)
    if src is None or tgt is None:
        raise ValueError("记账空间不存在")
    src_cfg_path, src_data, src_cfg = _space_files(source_id)
    tgt_cfg_path, tgt_data, tgt_cfg = _space_files(target_id)
    # 合并前备份目标空间
    stamp = datetime.now().strftime("%Y%m%d%H%M%S")
    backup_dir = os.path.join(HERE, "spaces", ".backups",
                              f"merge-{target_id}-{stamp}")
    os.makedirs(backup_dir, exist_ok=True)
    _sh.copyfile(tgt_cfg_path, os.path.join(backup_dir, "config.json"))
    if os.path.exists(tgt_data):
        _sh.copyfile(tgt_data, os.path.join(backup_dir, "records.jsonl"))
    # 来源记录（每 uuid 最新版，含墓碑）+ 名单派生
    incoming, by = [], {}
    accts, merchs, members, tags = set(), set(), set(), set()
    if os.path.exists(src_data):
        with open(src_data, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                r = json.loads(line)
                if r.get("uuid"):
                    by[r["uuid"]] = normalize_record_type(r)
    incoming = list(by.values())
    for r in incoming:
        if r.get("deleted"):
            continue
        for k in ("account", "account2"):
            if r.get(k):
                accts.add(r[k])
        if r.get("merchant"):
            merchs.add(r["merchant"])
        if r.get("member"):
            members.add(r["member"])
        tags.update(r.get("tags") or [])
    # 结构并集（目标优先）
    def _union_list(key, extra=()):
        cur = list(tgt_cfg.get(key, []) or [])
        for v in list(src_cfg.get(key, []) or []) + list(extra):
            if v and v not in cur:
                cur.append(v)
        tgt_cfg[key] = cur
    _union_list("ledgers")
    _union_list("custom_accounts", accts | set(src_cfg.get("account_groups", {})))
    _union_list("merchants", merchs)
    _union_list("members", members)
    _union_list("tags", tags)
    for key in ("account_groups", "statement_day", "due_day", "due_day_mode", "credit_limit",
                "annual_fee", "annual_fee_rule", "expiry"):
        d = dict(src_cfg.get(key, {}) or {})
        d.update(tgt_cfg.get(key, {}) or {})
        if d:
            tgt_cfg[key] = d
    cats = tgt_cfg.setdefault("categories", {})
    src_cats = src_cfg.get("categories", {}) or {}
    exp = cats.setdefault("expense", {})
    for parent, subs in (src_cats.get("expense", {}) or {}).items():
        cur = list(exp.get(parent, []) or [])
        for v in subs or []:
            if v not in cur:
                cur.append(v)
        exp[parent] = cur
    for kind in ("income", "transfer"):
        cur = cat_dict(kind, cats.get(kind))
        for grp, subs in cat_dict(kind, src_cats.get(kind)).items():
            for v in subs or []:
                if v not in cur.setdefault(grp, []):
                    cur[grp].append(v)
        cats[kind] = cur
    with open(tgt_cfg_path, "w", encoding="utf-8") as f:
        json.dump(tgt_cfg, f, ensure_ascii=False, indent=1)
        f.write("\n")
    # 记录合并：切到目标空间走统一 merge_records，再切回原空间
    orig = CURRENT_SPACE_ID
    try:
        load_space(target_id)
        stats = merge_records(incoming, source=f"空间合并：{src['name']}→{tgt['name']}")
    finally:
        load_space(orig)
    return stats, src["name"], tgt["name"], backup_dir


def hidden_accounts():
    """用户在设置页隐藏的账户（config.json 的 hidden_accounts）。"""
    return set(CONFIG.get("hidden_accounts", []))


def hidden_ledgers():
    """用户在账本设置里隐藏的账本（config.json 的 hidden_ledgers）。数据保留，只是不出现在选择里。"""
    return set(CONFIG.get("hidden_ledgers", []))


def visible_ledgers():
    """可见账本（至少保留一个：全被隐藏时退回第一个，避免页面无账本可用）。"""
    hid = hidden_ledgers()
    vis = [l for l in LEDGERS if l not in hid]
    return vis or list(LEDGERS[:1])


def all_ledger_names(recs=None):
    """全部可选账本：config + 历史账本 + 记录里实际有的（手机 config 可能只有日常账本）。"""
    out = list(LEDGERS)
    for _l in list(HISTORICAL_LEDGERS) + [x.get("ledger", "") for x in (recs or [])]:
        if _l and _l not in out:
            out.append(_l)
    return out


def default_ledger():
    vis = visible_ledgers()
    return vis[0] if vis else "日常账本"


def _attach_dir():
    """当前空间的附件目录（spaces/<id>/attachments/）。
    自动放 .nomedia，手机相册不收录票据附件图。"""
    _d = os.path.join(space_dir(CURRENT_SPACE_ID), "attachments")
    os.makedirs(_d, exist_ok=True)
    try:
        _nm = os.path.join(_d, ".nomedia")
        if not os.path.exists(_nm):
            with open(_nm, "w", encoding="utf-8"):
                pass
    except OSError:
        pass
    return _d


def _attach_path(fname):
    """安全解析附件文件名到真实磁盘路径，防止目录穿越。"""
    if not fname or "\\" in fname or ".." in fname or fname.startswith("/"):
        return None
    _root = os.path.abspath(_attach_dir())
    _p = os.path.abspath(os.path.join(_root, fname))
    try:
        if os.path.commonpath([_root, _p]) != _root:
            return None
    except ValueError:
        return None
    return _p


def _attach_mime(fname):
    """简单的 mime 判断。"""
    fn = fname.lower()
    if fn.endswith((".jpg", ".jpeg")): return "image/jpeg"
    if fn.endswith(".png"): return "image/png"
    if fn.endswith(".gif"): return "image/gif"
    if fn.endswith(".webp"): return "image/webp"
    if fn.endswith(".pdf"): return "application/pdf"
    if fn.endswith(".mp4"): return "video/mp4"
    return "application/octet-stream"


def _is_image_att(fname):
    return fname.lower().endswith((".jpg", ".jpeg", ".png", ".gif", ".webp"))


def _fmt_bytes(n):
    n = int(n or 0)
    if n < 1024:
        return f"{n} B"
    if n < 1024 * 1024:
        return f"{n / 1024:.1f} KB"
    if n < 1024 * 1024 * 1024:
        return f"{n / 1024 / 1024:.1f} MB"
    return f"{n / 1024 / 1024 / 1024:.2f} GB"


def attachment_stats(recs):
    """当前空间附件统计：磁盘文件、被记录引用的、孤儿（没记录引用）、缺失（引用了但文件不在）。

    回收站里已删除记录引用的也算被引用（恢复后还要用），不算孤儿。
    """
    _dir = _attach_dir()
    files = {}
    try:
        for _name in os.listdir(_dir):
            if _name == ".nomedia":
                continue  # 系统标记文件，不算附件/孤儿，清理时也不删
            _p = os.path.join(_dir, _name)
            if os.path.isfile(_p):
                try:
                    files[_name] = os.path.getsize(_p)
                except OSError:
                    files[_name] = 0
    except OSError:
        pass
    referenced = set()
    recs_with = 0
    for r in recs:
        _atts = [a for a in (r.get("attachments") or []) if a]
        if _atts:
            recs_with += 1
            referenced.update(_atts)
    try:
        for r in load_deleted_records():
            referenced.update(a for a in (r.get("attachments") or []) if a)
    except Exception:
        pass
    orphans = sorted((n for n in files if n not in referenced),
                     key=lambda n: files[n], reverse=True)
    missing = sorted(n for n in referenced if n not in files)
    return {
        "files": files, "referenced": referenced, "orphans": orphans,
        "missing": missing, "recs_with": recs_with,
        "total_size": sum(files.values()),
        "ref_size": sum(files[n] for n in files if n in referenced),
        "orphan_size": sum(files[n] for n in orphans),
    }


def clean_orphan_attachments(recs):
    """删掉孤儿附件文件（执行时重新算，只删当下确实没记录引用的）。返回 (个数, 字节)。"""
    _st = attachment_stats(recs)
    _n, _size = 0, 0
    for _name in _st["orphans"]:
        _p = _attach_path(_name)
        if _p and os.path.isfile(_p):
            try:
                _sz = os.path.getsize(_p)
                os.remove(_p)
                _n += 1
                _size += _sz
            except OSError:
                pass
    return _n, _size


def _img_viewer_html():
    """附件大图查看器：双指捏合 / 双击 / ＋－按钮缩放，放大后拖动平移，点关闭或 Esc 退出。"""
    return """<div id="bkImgViewer" style="display:none;position:fixed;inset:0;z-index:9999;background:rgba(0,0,0,.92);touch-action:none;overflow:hidden">
<div style="position:absolute;top:calc(env(safe-area-inset-top,0px) + 10px);right:12px;display:flex;gap:8px;z-index:2">
<button type="button" onclick="bkImgZoom(1.4)" style="display:flex;align-items:center;justify-content:center;padding:0;line-height:1;min-height:44px;width:44px;height:44px;border-radius:50%;font-size:22px;background:rgba(17,17,17,.55);color:#fff;border:1px solid rgba(255,255,255,.45);box-shadow:0 2px 10px rgba(0,0,0,.35)">＋</button>
<button type="button" onclick="bkImgZoom(1/1.4)" style="display:flex;align-items:center;justify-content:center;padding:0;line-height:1;min-height:44px;width:44px;height:44px;border-radius:50%;font-size:22px;background:rgba(17,17,17,.55);color:#fff;border:1px solid rgba(255,255,255,.45);box-shadow:0 2px 10px rgba(0,0,0,.35)">－</button>
<button type="button" onclick="bkImgReset()" style="display:flex;align-items:center;justify-content:center;line-height:1;min-height:44px;height:44px;padding:0 14px;border-radius:22px;font-size:14px;background:rgba(17,17,17,.55);color:#fff;border:1px solid rgba(255,255,255,.45);box-shadow:0 2px 10px rgba(0,0,0,.35)">还原</button>
<button type="button" onclick="bkCloseImg()" style="display:flex;align-items:center;justify-content:center;padding:0;line-height:1;min-height:44px;width:44px;height:44px;border-radius:50%;font-size:20px;background:rgba(17,17,17,.55);color:#fff;border:1px solid rgba(255,255,255,.45);box-shadow:0 2px 10px rgba(0,0,0,.35)">✕</button>
</div>
<img id="bkImgBig" alt="附件大图" draggable="false" style="position:absolute;left:50%;top:50%;max-width:100vw;max-height:100vh;transform-origin:center;user-select:none;-webkit-user-select:none">
<div style="position:absolute;left:0;right:0;bottom:calc(env(safe-area-inset-bottom,0px) + 12px);text-align:center;color:#fff;font-size:13px;pointer-events:none"><span style="background:rgba(17,17,17,.55);padding:6px 14px;border-radius:999px;border:1px solid rgba(255,255,255,.35)">双指缩放 · 双击放大/还原 · 拖动查看</span></div>
</div>
<script>
(function(){
var v=document.getElementById('bkImgViewer'),im=document.getElementById('bkImgBig');
var scale=1,tx=0,ty=0,pointers={},lastDist=0,lastTap=0;
function apply(){im.style.transform='translate(calc(-50% + '+tx+'px),calc(-50% + '+ty+'px)) scale('+scale+')';}
window.bkOpenImg=function(src){im.src=src;scale=1;tx=0;ty=0;apply();v.style.display='block';document.body.style.overflow='hidden';};
window.bkCloseImg=function(){v.style.display='none';im.removeAttribute('src');document.body.style.overflow='';};
window.bkImgReset=function(){scale=1;tx=0;ty=0;apply();};
window.bkImgZoom=function(f){scale=Math.min(8,Math.max(1,scale*f));if(scale===1){tx=0;ty=0;}apply();};
v.addEventListener('pointerdown',function(e){if(e.target.tagName==='BUTTON')return;pointers[e.pointerId]={x:e.clientX,y:e.clientY};v.setPointerCapture(e.pointerId);
 var now=Date.now();if(now-lastTap<320&&Object.keys(pointers).length===1){if(scale>1){bkImgReset();}else{scale=2.5;apply();}lastTap=0;}else{lastTap=now;}
 var ps=Object.values(pointers);if(ps.length===2){lastDist=Math.hypot(ps[0].x-ps[1].x,ps[0].y-ps[1].y);}});
v.addEventListener('pointermove',function(e){if(!pointers[e.pointerId])return;var prev=pointers[e.pointerId];pointers[e.pointerId]={x:e.clientX,y:e.clientY};
 var ps=Object.values(pointers);
 if(ps.length===2){var d=Math.hypot(ps[0].x-ps[1].x,ps[0].y-ps[1].y);if(lastDist>0){scale=Math.min(8,Math.max(1,scale*d/lastDist));if(scale===1){tx=0;ty=0;}apply();}lastDist=d;}
 else if(ps.length===1&&scale>1){tx+=e.clientX-prev.x;ty+=e.clientY-prev.y;apply();}});
function up(e){delete pointers[e.pointerId];lastDist=0;}
v.addEventListener('pointerup',up);v.addEventListener('pointercancel',up);
v.addEventListener('wheel',function(e){e.preventDefault();bkImgZoom(e.deltaY<0?1.15:1/1.15);},{passive:false});
document.addEventListener('keydown',function(e){if(e.key==='Escape'&&v.style.display!=='none')bkCloseImg();});
})();
</script>"""


def _render_attachments(att_list, detail=True, with_remove=False):
    """渲染附件区。detail=True 时显示大图/链接；with_remove=True 时带删除勾选。"""
    if not att_list:
        return ""
    imgs = [a for a in att_list if _is_image_att(a) and _attach_path(a)]
    others = [a for a in att_list if a not in imgs and _attach_path(a)]
    # 无效文件过滤掉
    imgs = [a for a in imgs if os.path.isfile(_attach_path(a))]
    others = [a for a in others if os.path.isfile(_attach_path(a))]
    if not imgs and not others:
        return ""
    parts = ['<div class="card" style="margin-top:12px">']
    parts.append('<div style="font-weight:600;margin-bottom:8px">附件</div>')
    if detail:
        parts.append('<div style="display:flex;flex-wrap:wrap;gap:8px">')
        for a in imgs:
            parts.append(f'<img src="/attach/{quote(a)}" alt="附件" '
                         f'onclick="bkOpenImg(this.src)" '
                         f'style="max-width:120px;max-height:120px;border-radius:8px;'
                         f'border:1px solid var(--line);cursor:zoom-in">')
        if imgs:
            parts.append(_img_viewer_html())
        for a in others:
            _size = os.path.getsize(_attach_path(a))
            parts.append(f'<a href="/attach/{quote(a)}" target="_blank" '
                         f'style="display:inline-block;padding:8px 12px;border:1px solid var(--line);'
                         f'border-radius:6px;text-decoration:none;color:var(--fg);'
                         f'font-size:13px">📎 {esc(a.split("_", 2)[-1] if "_" in a else a)} '
                         f'<span class="muted">({_size // 1024}KB)</span></a>')
        parts.append('</div>')
    else:
        # 编辑页：缩略图 + 删除勾选
        for a in imgs:
            parts.append(f'<div style="display:inline-flex;align-items:center;gap:6px;margin:4px">'
                         f'<img src="/attach/{quote(a)}" '
                         f'style="max-width:80px;max-height:80px;border-radius:6px;border:1px solid var(--line)">')
            if with_remove:
                parts.append(f'<label style="display:inline-flex;align-items:center;gap:4px;margin:0;font-size:13px;color:var(--red)"><input type="checkbox" name="remove_att" value="{esc(a)}"> 删除</label>')
            parts.append('</div>')
        for a in others:
            _size = os.path.getsize(_attach_path(a))
            parts.append(f'<div style="margin:4px 0;display:flex;align-items:center;gap:8px">'
                         f'<a href="/attach/{quote(a)}" target="_blank" style="font-size:13px">'
                         f'📎 {esc(a.split("_", 2)[-1] if "_" in a else a)} ({_size // 1024}KB)</a>')
            if with_remove:
                parts.append(f'<label style="display:inline-flex;align-items:center;gap:4px;margin:0;font-size:13px;color:var(--red)"><input type="checkbox" name="remove_att" value="{esc(a)}"> 删除</label>')
            parts.append('</div>')
    parts.append('</div>')
    return "".join(parts)


def _attach_add_block():
    """新增附件区：默认隐藏，点字段胶囊「附件」才显示圆形添加按钮。
    已有附件的列表由 _render_attachments 单独显示，不在这里常显。"""
    return ('<div class="card" id="fieldAttach" style="display:none">'
            '<div class="attach-add-wrap">'
            '<label class="attach-add-btn" title="添加附件">＋'
            '<input type="file" name="attach" multiple accept="image/*,.pdf" style="display:none">'
            '</label>'
            '<div><div style="font-weight:600">添加附件</div>'
            '<div class="attach-sel-list" id="attachSelList">图片或 PDF，可多选；桌面可把文件直接拖进页面</div></div>'
            '</div></div>')


def acct_meta(name):
    """账户附加设置：账单日/还款日/信用额度/年费（config 各 dict，缺省为空）。"""
    return {
        "statement_day": CONFIG.get("statement_day", {}).get(name),
        "due_day": CONFIG.get("due_day", {}).get(name),
        "due_day_mode": CONFIG.get("due_day_mode", {}).get(name) or "fixed",
        "credit_limit": CONFIG.get("credit_limit", {}).get(name),
        "annual_fee": CONFIG.get("annual_fee", {}).get(name),
        "annual_fee_rule": CONFIG.get("annual_fee_rule", {}).get(name) or {},
        "expiry": CONFIG.get("expiry", {}).get(name) or "",
    }


def _due_day_label(meta):
    """还款日文案：固定日期 / 账单日后 N 天。无则空。"""
    dd = meta.get("due_day")
    if not dd:
        return ""
    mode = meta.get("due_day_mode") or "fixed"
    return f"每月 {dd} 号" if mode == "fixed" else f"账单日后 {dd} 天"


def _expiry_label(meta):
    """有效期文案：有效期至 YYYY-MM；已过期/3个月内到期带提醒。无则空。"""
    v = str((meta or {}).get("expiry") or "").strip()
    if not re.fullmatch(r"\d{4}-(0[1-9]|1[0-2])", v):
        return ""
    today = date.today()
    left = (int(v[:4]) - today.year) * 12 + int(v[5:7]) - today.month
    if left < 0:
        return f"有效期至 {v}（已过期）"
    if left <= 3:
        return f"有效期至 {v}（{left}个月内到期）" if left else f"有效期至 {v}（本月到期）"
    return f"有效期至 {v}"


def fee_due_month(rule):
    """年费到期月份（1-12）。新格式 month；兼容旧 due_ym/expire 的 YYYY-MM，取月份。"""
    rule = rule or {}
    v = rule.get("month")
    if v is not None and str(v).strip() != "":
        try:
            m = int(v)
        except (TypeError, ValueError):
            return None
        return m if 1 <= m <= 12 else None
    for key in ("due_ym", "expire"):
        v = str(rule.get(key) or "").strip()
        mm = re.fullmatch(r"\d{4}-(0[1-9]|1[0-2])", v)
        if mm:
            return int(mm.group(1))
    return None


def toggle_ledger_hidden(name):
    """隐藏/取消隐藏账本。至少保留一个可见账本。返回 True=现在隐藏。"""
    if name not in LEDGERS:
        raise ValueError("账本不存在：" + name)
    hid = _cfg_list("hidden_ledgers")
    if name in hid:
        CONFIG["hidden_ledgers"] = [x for x in hid if x != name]
        save_config()
        return False
    if len(visible_ledgers()) <= 1:
        raise ValueError("至少保留一个可见账本，不能把最后一个也隐藏")
    hid.append(name)
    save_config()
    return True


def update_account_settings(name, group, hide, ignore, statement_day,
                            due_day, due_day_mode="fixed", credit_limit=None, annual_fee=None,
                            fee_mode="", fee_need="", fee_month="", expiry=""):
    """账户编辑页保存：分组/隐藏/不计净资产/账单日/还款日/额度/年费。
    只改这一个账户的条目，不误清其他账户。due_day_mode: fixed=每月N号，offset=账单日后N天。"""
    def _day(v, label, lo=1, hi=31):
        v = (v or "").strip()
        if not v:
            return None
        try:
            d = int(v)
        except ValueError:
            raise ValueError(label + f"要填 {lo}-{hi} 的数字，或留空")
        if not lo <= d <= hi:
            raise ValueError(label + f"要填 {lo}-{hi} 的数字，或留空")
        return d

    def _amt(v, label):
        v = (v or "").strip()
        if not v:
            return None
        try:
            x = fnum(v)
        except ValueError:
            raise ValueError(label + "要填数字，或留空")
        if x < 0:
            raise ValueError(label + "不能是负数")
        return x

    sd = _day(statement_day, "账单日")
    due_day_mode = (due_day_mode or "fixed").strip()
    if due_day_mode not in ("fixed", "offset"):
        due_day_mode = "fixed"
    dd = _day(due_day, "还款日", lo=1, hi=60 if due_day_mode == "offset" else 31)
    lim = _amt(credit_limit, "信用额度")
    fee = _amt(annual_fee, "年费")
    expiry = (expiry or "").strip()
    if expiry and not re.fullmatch(r"\d{4}-(0[1-9]|1[0-2])", expiry):
        raise ValueError("有效期要填 YYYY-MM，或留空")
    if group in ACCOUNT_GROUPS:
        CONFIG.setdefault("account_groups", {})[name] = group
        ACCT_GROUP_MAP[name] = group
    for key, on in (("hidden_accounts", hide), ("ignore_balance", ignore)):
        if on is None:
            continue  # 开关已移到改名上方单独保存，保存账户设置时不误清
        lst = [x for x in _cfg_list(key) if x != name]
        if on:
            lst.append(name)
        CONFIG[key] = lst
    for key, val in (("statement_day", sd), ("due_day", dd),
                     ("credit_limit", lim), ("annual_fee", fee),
                     ("expiry", expiry or None)):
        d = CONFIG.setdefault(key, {})
        if val is None:
            d.pop(name, None)
        else:
            d[name] = val
    # due_day_mode 跟着 due_day：没填 due_day 时 mode 也清掉
    dmode = CONFIG.setdefault("due_day_mode", {})
    if dd is None:
        dmode.pop(name, None)
    else:
        dmode[name] = due_day_mode
    if sd is None:
        STMT_DAY.pop(name, None)
    else:
        STMT_DAY[name] = sd
    # 年费规则：方式/要求/到期月，只改该账户
    mode = (fee_mode or "").strip()
    if mode in ("count", "points", "amount", "free", "none", "valid"):
        rule = {"mode": mode}
        need = _amt(fee_need, "免年费要求")
        if need is not None:
            rule["need"] = int(need) if mode in ("count", "points") else need
        fm = str(fee_month or "").strip()
        if fm:
            # 只选月份（1-12），年份自动算；兼容旧表单传 YYYY-MM
            mm = re.fullmatch(r"\d{4}-(0[1-9]|1[0-2])", fm)
            if mm:
                rule["month"] = int(mm.group(1))
            else:
                try:
                    m = int(fm)
                except ValueError:
                    raise ValueError("年费到期月要选 1-12 月，或留空")
                if not 1 <= m <= 12:
                    raise ValueError("年费到期月要选 1-12 月，或留空")
                rule["month"] = m
        CONFIG.setdefault("annual_fee_rule", {})[name] = rule
    elif not mode:
        CONFIG.setdefault("annual_fee_rule", {}).pop(name, None)
    save_config()


def account_names(recs):
    """记录里出现过的全部账户名（account + account2，含已隐藏、含已删除）。"""
    return sorted({r["account"] for r in recs if r.get("account")} |
                  {r["account2"] for r in recs if r.get("account2")})


def visible_accounts(recs):
    """记账表单/账户列表里可用的账户：记录里的 + 设置里新增的，去掉已删除和已隐藏的。"""
    hid = hidden_accounts()
    names = sorted(set(account_names(recs)) | set(CONFIG.get("custom_accounts", [])))
    return [a for a in names if a not in DELETED_ACCOUNTS and a not in hid]


def settings_accounts(recs):
    """设置页列出的账户：记录里的 + 新增的，去掉已删除的（含已隐藏，方便取消隐藏）。"""
    names = sorted(set(account_names(recs)) | set(CONFIG.get("custom_accounts", [])))
    return [a for a in names if a not in DELETED_ACCOUNTS]


def account_balances(recs, end=None):
    """全部账本账户余额（账户跨账本共用）。end 为 date 时只算该日及以前的记录，
    供统计页算期初/期末净资产；口径与账户页一致：支出减、退款加、收入加、
    转账/借出/收款/还款 account->account2，借入 account 是债权人
    （backfill-db 的专用现金3 相反），利息已拆独立行不重复扣。"""
    bal = {}
    _end = end.isoformat() if end else None
    for r in recs:
        if _end and (r.get("ts") or "")[:10] > _end:
            continue
        amt = dec(r["amount"])
        a = r.get("account") or ""
        a2 = r.get("account2") or ""
        t = effective_type(r)
        if t == "支出":
            if a:
                bal[a] = bal.get(a, ZERO) + (amt if is_refund(r) else -amt)
        elif t == "收入":
            if a:
                bal[a] = bal.get(a, ZERO) + amt
        elif t in ("转账", "借出", "收款", "还款"):
            if a:
                bal[a] = bal.get(a, ZERO) - amt
            if a2:
                bal[a2] = bal.get(a2, ZERO) + amt
        elif t == "借入":
            if r.get("source") == "backfill-db" and a == "专用现金3":
                bal[a] = bal.get(a, ZERO) + amt
                if a2:
                    bal[a2] = bal.get(a2, ZERO) - amt
            else:
                if a2:
                    bal[a2] = bal.get(a2, ZERO) + amt
                if a:
                    bal[a] = bal.get(a, ZERO) - amt
    return bal


def net_assets(recs, end=None):
    """净资产（口径同账户页）：计入账户（去掉已删除与 ignore_balance 名单）
    余额正负分开算总资产/总负债，待报销计入资产。end 为 date 时算该日
    末的净资产（待报销只算该日及以前发生、现在仍待报销的）。"""
    bal = account_balances(recs, end)
    ignore = set(CONFIG.get("ignore_balance", []))
    counted = [bal.get(a, ZERO) for a in settings_accounts(recs) if a not in ignore]
    _end = end.isoformat() if end else None
    pend_total = sum(dec(r["amount"]) for r in recs
                     if r["type"] == "支出" and reimburse_status(r) == 1
                     and (not _end or (r.get("ts") or "")[:10] <= _end))
    total_assets = sum((b for b in counted if b > 0), ZERO) + pend_total
    total_liab = -sum((b for b in counted if b < 0), ZERO)
    return {"bal": bal, "pend": pend_total, "assets": total_assets,
            "liab": total_liab, "net": total_assets - total_liab}


def _cfg_apply_diff(base, cur, disk):
    """三方合并：把 base->cur 的改动叠到 disk 上，其余以 disk 为准。
    dict 逐键递归；list/标量整项取 cur（改动方意图）；cur 删掉的键在 disk 删。"""
    if isinstance(base, dict) and isinstance(cur, dict) and isinstance(disk, dict):
        out = dict(disk)
        for k in base:
            if k not in cur:
                out.pop(k, None)
        for k, v in cur.items():
            if k not in base or base[k] != v:
                out[k] = _cfg_apply_diff(base.get(k), v, disk.get(k))
        return out
    return _copy_mod.deepcopy(cur)


def _cfg_refresh_derived():
    globals()["LEDGERS"] = CONFIG.setdefault("ledgers", ["日常账本"])
    globals()["HISTORICAL_LEDGERS"] = CONFIG.get("historical_ledgers", [])
    globals()["STMT_DAY"] = {k: int(v) for k, v in CONFIG.get("statement_day", {}).items()}
    globals()["DEFAULT_MEMBER"] = CONFIG.get("default_member", "")
    globals()["DELETED_ACCOUNTS"] = set(CONFIG.get("deleted_accounts", []))
    globals()["ACCT_GROUP_MAP"] = CONFIG.setdefault("account_groups", {})


def maybe_reload_config():
    """磁盘 config 被同步软件更新过就重读进内存（不用重启应用）。
    只在请求开始、还没做任何改动时调用，所以直接以磁盘为准。"""
    global _CFG_BASE, _CFG_STAMP
    stamp = _cfg_stamp_of(CONFIG_PATH)
    if stamp is None or stamp == _CFG_STAMP:
        return
    try:
        with open(CONFIG_PATH, encoding="utf-8") as f:
            disk = json.load(f)
    except (OSError, ValueError):
        return
    if not isinstance(disk, dict):
        return
    CONFIG.clear()
    CONFIG.update(disk)
    _cfg_refresh_derived()
    _CFG_BASE = _copy_mod.deepcopy(CONFIG)
    _CFG_STAMP = stamp


def save_config():
    """把 CONFIG 写回 config.json。写前若磁盘已被同步更新，三方合并：
    以磁盘最新版为底，只叠本次改动，旧内存不整份覆盖新文件。"""
    global _CFG_BASE, _CFG_STAMP
    stamp = _cfg_stamp_of(CONFIG_PATH)
    if stamp is not None and stamp != _CFG_STAMP:
        try:
            with open(CONFIG_PATH, encoding="utf-8") as f:
                disk = json.load(f)
        except (OSError, ValueError):
            disk = None
        if isinstance(disk, dict):
            merged = _cfg_apply_diff(_CFG_BASE, CONFIG, disk)
            CONFIG.clear()
            CONFIG.update(merged)
            _cfg_refresh_derived()
    _atomic_json_write(CONFIG_PATH, CONFIG)
    _CFG_BASE = _copy_mod.deepcopy(CONFIG)
    _CFG_STAMP = _cfg_stamp_of(CONFIG_PATH)


# 账户分组映射在 config.json 的 account_groups 里（个人账户名不进代码库）
ACCT_GROUP_MAP = CONFIG.setdefault("account_groups", {})

def acct_group(a):
    """账户分组（表单 chips、账户页、设置页共用）。先查映射表，查不到的按名字兜底。"""
    if a in ACCT_GROUP_MAP and ACCT_GROUP_MAP[a] in ("现金", "存款账户", "信用卡", "投资账户", "储值卡", "固定资产", "应收应付"):
        return ACCT_GROUP_MAP[a]
    if "花呗" in a or "白条" in a or "信用卡" in a:
        return "信用卡"
    if "储蓄卡" in a or "借记卡" in a or "存款" in a or a in ("支付宝", "微信", "银行卡") or "支付宝余额" in a or "微信余额" in a:
        return "存款账户"
    if a.startswith("现金"):
        return "现金"
    if "基金" in a or "股权" in a or "公积金" in a:
        return "投资账户"
    if "房产" in a:
        return "固定资产"
    if "油卡" in a or "广佛通" in a:
        return "储值卡"
    return "应收应付"


# ===== 程序自带默认数据（与用户自加区分；恢复默认/清除自加只动配置，不动历史记录）=====
DEFAULT_CATEGORIES = {
    "expense": {
        "餐饮": ["早餐", "午餐", "晚餐", "夜宵", "零食", "饮料水果", "买菜原料", "油盐酱醋", "餐饮其他"],
        "交通": ["打车", "公交", "加油", "停车费", "地铁", "火车", "长途汽车", "飞机", "自行车", "签证费", "船舶", "保养维修", "过路过桥", "罚款赔偿", "车款车贷", "车险", "驾照费用", "交通其他"],
        "购物": ["服饰鞋包", "家居百货", "宝宝用品", "化妆护肤", "烟酒", "电子数码", "文具玩具", "报刊书籍", "珠宝首饰", "家具家纺", "保健用品", "电器", "摄影文印", "购物其他"],
        "娱乐": ["物品租赁", "酒店旅馆", "旅游度假", "电影", "网游电玩", "麻将棋牌", "洗浴足浴", "运动健身", "花鸟宠物", "聚会玩乐", "茶酒咖啡", "卡拉OK", "歌舞演出", "电视", "娱乐其他"],
        "医教": ["学校住宿", "学费", "医疗药品", "挂号门诊", "养生保健", "住院费", "养老院", "学杂教材", "培训考试", "幼儿教育", "家教补习", "出国留学", "助学贷款", "医教其他"],
        "居家": ["维修", "手机电话", "水电燃气", "生活费", "美发美容", "住宿房租", "材料建材", "房款房贷", "快递邮政", "电脑宽带", "家政服务", "物业", "税费手续费", "保险费", "消费贷款", "婚庆摄影", "漏记款", "生活其他"],
        "投资": ["利息支出", "保险", "出资", "基金", "股票", "余额宝", "理财产品", "投资贷款", "银行存款", "证券期货", "外汇", "贵金属", "收藏品", "投资其他"],
        "人情": ["礼金红包", "物品", "孝敬", "请客", "给予", "代付款", "慈善捐款", "人情其他"],
        "生意": ["进货采购", "人工支出", "材料辅料", "办公费用", "交通运输", "工程付款", "运营费", "会务费", "营销广告", "店面租金", "注册登记", "生意其他"],
        "装修": ["家电", "家装建材", "家具", "厨房卫浴", "五金电子", "人工费", "配饰", "灯具照明"],
    },
    "income": {k: list(v) for k, v in INCOME_GROUPS.items()},
    "transfer": {"转账": ["转账", "投资", "赎回", "存钱", "取钱"],
                 "借入": ["借入"], "借出": ["借出"],
                 "还款": ["还款"], "收款": ["收款"]},
}
DEFAULT_ACCOUNTS = ["现金", "银行卡", "信用卡", "支付宝", "微信", "公积金"]
DEFAULT_MEMBERS = ["自己", "家庭公共", "父母", "亲戚", "朋友"]
DEFAULT_MERCHANTS = []
DEFAULT_TAGS = ["日常", "婚嫁", "旅游", "装修", "公司", "房产"]

def _src_badge(is_builtin):
    return ('<span class="src-badge builtin">自带</span>' if is_builtin
            else '<span class="src-badge custom">自加</span>')

def _cat_is_builtin(kind, name, parent=""):
    d = DEFAULT_CATEGORIES.get(kind, {})
    if isinstance(d, dict):
        return name in d.get(parent, []) or (not parent and name in d)
    return name in d


# 账户徽标：首字圆形色块，按银行/渠道配色区分（不用真实 logo 图片）
_BANK_COLORS = [
    ("交通", "#1d4f9c"), ("交行", "#1d4f9c"), ("招商", "#c7000b"), ("招行", "#c7000b"),
    ("工商", "#c7000b"), ("工行", "#c7000b"), ("农业", "#009444"), ("农行", "#009444"),
    ("建设", "#005bac"), ("建行", "#005bac"), ("平安", "#f26522"), ("广发", "#c7000b"),
    ("浦发", "#004b8d"), ("中信", "#c7000b"), ("华夏", "#c7000b"), ("光大", "#6a2c91"),
    ("汇丰", "#db0011"), ("东亚", "#005eb8"), ("顺德", "#009444"), ("邮储", "#007a3d"),
    ("邮政", "#007a3d"), ("广州银行", "#005bac"), ("现金", "#16a34a"), ("支付宝", "#1677ff"),
    ("花呗", "#1677ff"), ("借呗", "#1677ff"), ("微信", "#07c160"), ("京东", "#e1251b"),
    ("白条", "#e1251b"), ("公积金", "#0e7490"), ("基金", "#b45309"), ("房产", "#78716c"),
    ("油卡", "#b91c1c"), ("广佛通", "#0e7490"), ("日产", "#334155"),
]
def acct_color(a):
    for k, c in _BANK_COLORS:
        if k in (a or ""):
            return c
    return cat_color(a) if "cat_color" in globals() else "#64748b"

def acct_badge(a):
    a = a or ""
    return f'<span class="abadge" style="background:{acct_color(a)}">{esc(a[:1])}</span>'


# 可搜索下拉的 JS（商家、账户共用）：输入过滤，点选填入，也能自由输入新值。
# items 是 [名字, 笔数] 的数组；onPick 是点选后的回调（可空）。
COMBO_JS = """
function escAttr(v){return v.replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;");}
function makeCombo(inputId,listId,items,onPick){ if(inputId==="cat2")window._cat2Items=items;
  var input=document.getElementById(inputId),list=document.getElementById(listId);
  if(!input||!list)return;
  var hits=[],sel=-1;
  function render(){
    var q=input.value.trim().toLowerCase();
    hits=(inputId==="cat2"&&window._cat2Items?window._cat2Items:items).filter(function(it){return it[0].toLowerCase().indexOf(q)!==-1;}).slice(0,30);
    if(sel>=hits.length)sel=hits.length-1;
    if(!hits.length){list.style.display="none";return;}
    list.innerHTML=hits.map(function(it,i){return "<div class='combo-item"+(i===sel?" sel":"")+"' data-v='"+escAttr(it[0])+"'>"+escAttr(it[0])+(it[1]>1?"<span class='cnt'>"+it[1]+"笔</span>":"")+"</div>";}).join("");
    list.style.display="block";
  }
  function pick(v){input.value=v;list.style.display="none";sel=-1;if(onPick)onPick(v);}
  input.addEventListener("input",function(){sel=-1;render();});
  input.addEventListener("focus",render);
  input.addEventListener("keydown",function(ev){
    if(ev.key==="ArrowDown"){if(!hits.length)return;ev.preventDefault();sel=Math.min(sel+1,hits.length-1);render();}
    else if(ev.key==="ArrowUp"){if(!hits.length)return;ev.preventDefault();sel=Math.max(sel-1,0);render();}
    else if(ev.key==="Enter"&&sel>=0&&hits[sel]){ev.preventDefault();pick(hits[sel][0]);}
    else if(ev.key==="Escape"){list.style.display="none";}
  });
  list.addEventListener("mousedown",function(ev){var t=ev.target.closest?ev.target.closest(".combo-item"):null;if(t)pick(t.getAttribute("data-v"));});
  input.addEventListener("blur",function(){setTimeout(function(){list.style.display="none";},180);});
}
"""
# 需要双账户的类型（转出账户 + 转入账户）
DUAL_ACCOUNT_TYPES = {"转账"}

_lock = threading.Lock()
_state = {"mtime": None, "size": None, "sig": None, "by_uuid": {}, "records": []}


def _state_sig(st):
    """文件签名：mtime_ns + size + inode + ctime_ns，避免同尺寸同 mtime 的漏检。"""
    return (st.st_mtime_ns, st.st_size, getattr(st, "st_ino", 0),
            getattr(st, "st_ctime_ns", 0))
try:
    _cur_space = spaces_registry()["current"]
    if _cur_space != "default":
        load_space(_cur_space)
    else:
        CURRENT_SPACE_NAME = next(
            x["name"] for x in spaces_registry()["spaces"] if x["id"] == "default")
except Exception:
    pass  # 空间加载失败时退回默认套，不挡启动


def load_records(force=False):
    """读 JSONL，取每个 uuid 的最后一行；deleted 的排除。文件变了就重读。"""
    try:
        st = os.stat(DATA_FILE)
    except FileNotFoundError:
        _state.update(mtime=None, size=None, sig=None, by_uuid={}, records=[], bad_lines=0)
        return _state["records"]
    sig = _state_sig(st)
    if not force and _state["sig"] == sig:
        return _state["records"]
    by_uuid = {}
    order = []
    bad = 0
    with open(DATA_FILE, encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            line = line.strip()
            if not line:
                continue
            try:
                r = json.loads(line)
                u = r["uuid"]
            except (ValueError, KeyError, TypeError):
                bad += 1
                print(f"{DATA_FILE}: 第 {lineno} 行无法解析，已跳过", file=sys.stderr)
                continue
            if u not in by_uuid:
                order.append(u)
            by_uuid[u] = normalize_record_type(r)
    recs = [by_uuid[u] for u in order if not by_uuid[u].get("deleted")]
    recs.sort(key=lambda r: (r["ts"], r["uuid"]))
    _state.update(mtime=st.st_mtime_ns, size=st.st_size, sig=sig,
                  by_uuid=by_uuid, records=recs, bad_lines=bad)
    return recs


# ===== 变更记录（history）：所有字段变更标准化记录，可单条/批量恢复 =====
HISTORY_FIELDS = ("ts", "ledger", "type", "cat1", "cat2", "amount", "interest",
                  "account", "account2", "merchant", "tags", "note", "member",
                  "reimburse", "refund_of", "reimburse_of", "interest_of", "principal_of",
                  "attachments", "source", "deleted")
HISTORY_LABELS = {"ts": "时间", "ledger": "账本", "type": "类型", "cat1": "大类",
                  "cat2": "小类", "amount": "金额", "interest": "利息",
                  "account": "账户", "account2": "账户2", "merchant": "商家",
                  "tags": "标签", "note": "备注", "member": "使用人",
                  "reimburse": "报销", "refund_of": "退款关联",
                  "reimburse_of": "报销关联", "interest_of": "利息关联主记录",
                  "principal_of": "关联本金",
                  "attachments": "附件",
                  "source": "来源", "deleted": "状态"}


def _hist_key(e):
    return json.dumps(e, ensure_ascii=False, sort_keys=True, default=str)


def merge_history(*hists):
    """合并多份 history：按条目内容去重，按时间排序（同步合并用）。"""
    out, seen = [], set()
    for h in hists:
        for e in (h or []):
            if not isinstance(e, dict) or not e.get("at"):
                continue
            k = _hist_key(e)
            if k not in seen:
                seen.add(k)
                out.append(e)
    out.sort(key=lambda e: str(e.get("at") or ""))
    return out


def _hist_now():
    return datetime.now().strftime("%Y-%m-%dT%H:%M:%S.%f")


def _hist_diff(old, new, at=None):
    """对比两版记录，生成字段变更条目 [{at,field,old,new}]；
    删除/恢复记事件条目 {at,event,field,old,new}。"""
    at = at or _hist_now()
    out = []
    for f in HISTORY_FIELDS:
        ov, nv = old.get(f), new.get(f)
        if ov == nv:
            continue
        # 空值等价（旧记录缺字段 vs 新表单空值）不算变更
        if ov in (None, "", []) and nv in (None, "", []):
            continue
        if f == "source" and not ov:
            continue
        if f == "deleted":
            out.append({"at": at, "event": "delete" if nv else "restore",
                        "field": "deleted", "old": bool(ov), "new": bool(nv)})
        else:
            out.append({"at": at, "field": f, "old": ov, "new": nv})
    return out


def _history_cutoff(*recs):
    """历史变更明细清理标记：清理时刻之前的条目同步合并时不再带回。"""
    vals = [str(r.get("history_cleared_at") or "") for r in recs if r]
    return max(vals) if vals else ""


def _filter_cleared_history(hist, cutoff):
    if not cutoff:
        return hist
    return [e for e in hist if str(e.get("at") or "") > cutoff]


def _attach_history(rec, prev):
    """给新版本挂 history：合并旧版与自带 history，再补本次字段变更。
    已清理的历史明细（history_cleared_at 之前）不再带回。"""
    _cut = _history_cutoff(prev, rec)
    if _cut:
        rec["history_cleared_at"] = _cut
    base = _filter_cleared_history(
        merge_history((prev or {}).get("history"), rec.get("history")), _cut)
    if prev is None:
        if not any(e.get("event") == "create" for e in base):
            base.append({"at": _hist_now(),
                         "event": "create", "field": "_event",
                         "old": None, "new": "创建"})
    else:
        have = {_hist_key(e) for e in base}
        for e in _hist_diff(prev, rec):
            if _hist_key(e) not in have:
                base.append(e)
    rec["history"] = merge_history(base)
    return rec


def append_record(rec):
    """追加一行到 JSONL，并更新内存状态。新版本打上本设备 device_id（同步合并用）。
    变更记录在这里统一生成：与上一版对比，所有字段变更自动记入 history，
    编辑/删除/恢复/报销状态变化/冲突恢复都覆盖。"""
    normalize_record_type(rec)
    load_records()
    _prev = _state.get("by_uuid", {}).get(rec.get("uuid"))
    _attach_history(rec, dict(_prev) if _prev else None)
    rec["device_id"] = device_id()
    os.makedirs(os.path.dirname(DATA_FILE), exist_ok=True)
    line = json.dumps(rec, ensure_ascii=False)
    with _lock:
        with open(DATA_FILE, "a", encoding="utf-8") as f:
            f.write(line + "\n")
            f.flush()
            os.fsync(f.fileno())
        load_records(force=True)


def now_str():
    return datetime.now().strftime("%Y-%m-%dT%H:%M:%S")


# ===== 线上同步一期：事件合并（uuid+updated_at+device_id+墓碑，LWW）=====
def device_id():
    """本设备 ID，存 HERE/device.json（各空间共用同一设备身份）。"""
    path = os.path.join(HERE, "device.json")
    try:
        with open(path, encoding="utf-8") as f:
            did = json.load(f).get("device_id")
        if did:
            return did
    except (OSError, ValueError):
        pass
    import uuid as _u
    did = "dev-" + _u.uuid4().hex[:8]
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump({"device_id": did}, f)
            f.write("\n")
    except OSError:
        pass
    return did


def _sync_cfg():
    return CONFIG.setdefault("sync", {})


def _space_sync(space_id):
    """读取某个空间的同步配置（不切换当前空间）。"""
    if space_id == CURRENT_SPACE_ID:
        return _sync_cfg()
    try:
        with open(os.path.join(space_dir(space_id), "config.json"), encoding="utf-8") as f:
            return json.load(f).get("sync", {}) or {}
    except (OSError, ValueError):
        return {}


def _update_space_sync(space_id, fn):
    """直接修改某个空间的 sync 配置，不切换当前空间。"""
    path = os.path.join(space_dir(space_id), "config.json")
    with _state_lock:
        try:
            with open(path, encoding="utf-8") as f:
                cfg = json.load(f)
        except (OSError, ValueError):
            return None
        sync = cfg.setdefault("sync", {})
        fn(sync)
        _atomic_json_write(path, cfg)
        if space_id == CURRENT_SPACE_ID:
            CONFIG["sync"] = sync
        return sync


def _ensure_sync_id(sync):
    if not sync.get("sync_id"):
        import uuid as _u
        sync["sync_id"] = "space-" + _u.uuid4().hex[:12]
    return sync["sync_id"]


def _latest_by_uuid():
    """本地每 uuid 最新一版（含墓碑）。"""
    by = {}
    try:
        with open(DATA_FILE, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                if isinstance(r, dict) and r.get("uuid"):
                    by[r["uuid"]] = r
    except FileNotFoundError:
        pass
    return by


def _ver_key(r):
    return (str(r.get("updated_at") or r.get("ts") or ""),
            str(r.get("device_id") or ""))


def _same_record(a, b):
    ka = {k: v for k, v in a.items() if k not in ("device_id",)}
    kb = {k: v for k, v in b.items() if k not in ("device_id",)}
    return ka == kb


def merge_records(incoming, source="", force_conflicts=False):
    """统一冲突处理：所有来源（冲突副本文件、同步包导入、文件夹/WebDAV 拉取）
    都走这一个合并函数。按 uuid 比 (updated_at, device_id)，大者胜；墓碑同样
    参与。内容不同且修改时间接近（1天内）的记入冲突列表，败者可恢复；
    force_conflicts 时败者一律进冲突列表。返回统计 dict。"""
    from datetime import datetime as _dt
    local = _latest_by_uuid()
    stats = {"added": 0, "updated": 0, "deleted": 0, "ignored": 0, "conflicts": 0}
    winners = []
    conflicts = _sync_cfg().setdefault("conflicts", [])
    for r in incoming:
        if isinstance(r, dict):
            normalize_record_type(r)
        if not _valid_record(r):
            stats["ignored"] += 1
            continue
        u = r["uuid"]
        cur = local.get(u)
        if cur is None:
            winners.append(r)
            local[u] = r
            stats["deleted" if r.get("deleted") else "added"] += 1
            continue
        _cut = _history_cutoff(cur, r)
        _merged_hist = _filter_cleared_history(
            merge_history(cur.get("history"), r.get("history")), _cut)
        if _same_record(cur, r) or _same_record(
                {k: v for k, v in cur.items()
                 if k not in ("history", "history_cleared_at")},
                {k: v for k, v in r.items()
                 if k not in ("history", "history_cleared_at")}):
            # 内容相同只差 history：把两边变更记录并起来留存
            # （已清理的历史明细按 history_cleared_at 过滤，不带回）
            if _merged_hist != (cur.get("history") or []) or \
                    (_cut and cur.get("history_cleared_at") != _cut):
                _keep = dict(cur)
                _keep["history"] = _merged_hist
                if _cut:
                    _keep["history_cleared_at"] = _cut
                winners.append(_keep)
                local[u] = _keep
            stats["ignored"] += 1
            continue
        if _ver_key(r) > _ver_key(cur):
            winner, loser = r, cur
            # 同步合并 history：两边变更记录取并集，胜者相对败者的字段
            # 变更若没记过（旧版本设备改的）补记一条
            winner["history"] = _filter_cleared_history(merge_history(
                _merged_hist,
                _hist_diff(loser, winner,
                           at=winner.get("updated_at") or now_str())), _cut)
            if _cut:
                winner["history_cleared_at"] = _cut
            winners.append(r)
            local[u] = r
            stats["deleted" if r.get("deleted") else "updated"] += 1
        else:
            winner, loser = cur, r
            if _merged_hist != (cur.get("history") or []) or \
                    (_cut and cur.get("history_cleared_at") != _cut):
                _keep = dict(cur)
                _keep["history"] = _merged_hist
                if _cut:
                    _keep["history_cleared_at"] = _cut
                winners.append(_keep)
                local[u] = _keep
            stats["ignored"] += 1
        # 冲突判定：两边内容不同、修改时间接近，说明可能同时改过同一笔
        try:
            t1 = _dt.fromisoformat(str(winner.get("updated_at") or winner["ts"]).replace(" ", "T"))
            t2 = _dt.fromisoformat(str(loser.get("updated_at") or loser["ts"]).replace(" ", "T"))
            close = abs((t1 - t2).total_seconds()) <= 86400
        except ValueError:
            close = False
        if force_conflicts:
            close = True  # 冲突副本：两边都改过，败者一律进冲突列表可恢复
        if close and not any(
                c.get("uuid") == u
                and (c.get("loser") or {}).get("updated_at") == loser.get("updated_at")
                and (c.get("loser") or {}).get("note") == loser.get("note")
                for c in conflicts):
            stats["conflicts"] += 1
            conflicts.append({
                "uuid": u, "at": now_str(), "source": source,
                "winner": {k: winner.get(k) for k in
                           ("ts", "type", "amount", "account", "note", "deleted",
                            "updated_at", "device_id")},
                "loser": loser})
    if winners:
        os.makedirs(os.path.dirname(DATA_FILE), exist_ok=True)
        with _lock:
            with open(DATA_FILE, "a", encoding="utf-8") as f:
                for r in winners:
                    f.write(json.dumps(r, ensure_ascii=False) + "\n")
                f.flush()
                os.fsync(f.fileno())
        load_records(force=True)
    if stats["conflicts"]:
        _sync_cfg()["conflicts"] = conflicts[-100:]
        save_config()
    return stats


def export_package_bytes():
    """导出同步包：meta 行 + 每 uuid 最新版本（含墓碑），gzip jsonl。"""
    import gzip as _gz
    by = _latest_by_uuid()
    meta = {"kind": "sync-meta", "space_id": CURRENT_SPACE_ID,
            "sync_id": _sync_cfg().get("sync_id", ""),
            "space_name": CURRENT_SPACE_NAME, "device_id": device_id(),
            "exported_at": now_str(), "count": len(by)}
    lines = [json.dumps(meta, ensure_ascii=False)]
    lines += [json.dumps(r, ensure_ascii=False) for r in by.values()]
    return _gz.compress(("\n".join(lines) + "\n").encode("utf-8"))


def _valid_record(r):
    """外部记录的必需字段白名单：uuid/ts/type/amount 缺一不可，其余字段宽松兼容历史数据。"""
    return (isinstance(r, dict) and bool(r.get("uuid")) and bool(r.get("ts"))
            and "type" in r and "amount" in r)


def parse_package(data):
    """解析同步包（gz 或明文 jsonl），返回 (meta, records)。
    限制解压后大小与行数，坏行按 load_records 的策略跳过，避免损坏/恶意包打挂服务。"""
    import gzip as _gz
    if data[:2] == b"\x1f\x8b":
        try:
            data = _gz.decompress(data)
        except (OSError, EOFError, ValueError) as ex:
            raise ValueError("同步包解压失败：" + str(ex))
    if len(data) > MAX_PACKAGE:
        raise ValueError(f"同步包解压后过大（{len(data)} 字节，上限 {MAX_PACKAGE}）")
    meta, recs = {}, []
    for ln, line in enumerate(data.decode("utf-8", errors="replace").splitlines(), 1):
        if ln > MAX_PACKAGE_LINES:
            raise ValueError("同步包行数超过上限")
        line = line.strip()
        if not line:
            continue
        try:
            r = json.loads(line)
        except ValueError:
            continue
        if not isinstance(r, dict):
            continue
        if r.get("kind") == "sync-meta":
            meta = r
        elif _valid_record(r):
            recs.append(r)
    return meta, recs


def _package_name():
    return (f"sync-{CURRENT_SPACE_ID}-{device_id()}-"
            + datetime.now().strftime("%Y%m%d%H%M%S") + ".jsonl.gz")


def _packages_to_prune(names, keep=1):
    """远端同步包里每台设备只留最新 keep 个，返回可删的旧包名。
    同步包本身是全量快照（每 uuid 最新一版，含墓碑），任何一台设备的最新包
    都带着它已知的全部记录，所以旧包删掉不丢数据；留旧包只会让远端越来越
    大、新设备首次同步要挨个下载合并。只认 sync-<空间>-<设备>-<14位时间>.jsonl.gz
    这种本应用生成的文件名，别的文件一律不碰。"""
    groups = {}
    for fn in names:
        if not (fn.startswith("sync-") and fn.endswith(".jsonl.gz")):
            continue
        body = fn[:-len(".jsonl.gz")]
        head, _, stamp = body.rpartition("-")
        if len(stamp) != 14 or not stamp.isdigit():
            continue
        groups.setdefault(head, []).append(fn)
    out = []
    for files in groups.values():
        files.sort(reverse=True)
        out.extend(files[keep:])
    return out


def _webdav_req(method, url, user, password, data=None):
    import urllib.request as _rq, base64 as _b64
    req = _rq.Request(url, data=data, method=method)
    if user:
        token = _b64.b64encode(f"{user}:{password}".encode()).decode()
        req.add_header("Authorization", "Basic " + token)
    if method == "PROPFIND":
        req.add_header("Depth", "1")
    try:
        with _rq.urlopen(req, timeout=30) as resp:
            return resp.status, resp.read()
    except Exception as e:
        code = getattr(e, "code", None)
        if code in (404, 405, 409) and method in ("PROPFIND", "MKCOL"):
            return code, b""
        raise ValueError(f"WebDAV {method} 失败：{e}（检查地址/账号/应用密码）")


_sync_guard = threading.RLock()


def toggle_sync(enabled):
    """开启/关闭当前空间线上同步。开启时生成空间同步ID；关闭回纯本地，数据不丢。"""
    cfg = _sync_cfg()
    if enabled:
        if not cfg.get("sync_id"):
            import uuid as _u
            cfg["sync_id"] = "space-" + _u.uuid4().hex[:12]
        cfg["enabled"] = True
        save_config()
        if (cfg.get("webdav_url") or "").strip():
            return ("已开启线上同步，首次全量上传：" + sync_now()
                + "。之后改动会自动上传，冲突自动按记录合并、冲突可恢复")
        return ("已开启线上同步（同步ID " + cfg["sync_id"]
                + "），填好 WebDAV 地址/账号/密码保存后自动开始同步。"
                  "冲突自动按记录合并、冲突可恢复")
    cfg["enabled"] = False
    save_config()
    return "已关闭线上同步，回到纯本地，数据保留不丢"


def sync_now(push=True):
    """同步当前空间：先拉远端其他设备的包合并，push=True 时再推送本机包。
    通道：WebDAV（sync.webdav_url），按记账空间隔离。
    本地文件夹同步不经过这里——那是用户自己的同步工具在搬整个工作目录。"""
    with _sync_guard:
        cfg = _sync_cfg()
        if not cfg.get("enabled"):
            raise ValueError("这个记账空间还没参与同步，先在同步页勾选它")
        dav = (cfg.get("webdav_url") or "").strip().rstrip("/")
        if not dav:
            raise ValueError("还没配置 WebDAV：填地址、账号和密码后保存")
        seen = set(cfg.get("seen_packages", []))
        total = {"added": 0, "updated": 0, "deleted": 0, "ignored": 0, "conflicts": 0}
        pulled = 0
        my_prefix = f"sync-{CURRENT_SPACE_ID}-{device_id()}-"
        _remote_key = cfg.get("sync_id") or CURRENT_SPACE_ID
        user = cfg.get("webdav_user", "")
        password = cfg.get("webdav_pass", "")
        base = dav + "/bookkeeping-sync/" + _remote_key
        _webdav_req("MKCOL", dav + "/bookkeeping-sync", user, password)
        _webdav_req("MKCOL", base, user, password)
        code, body = _webdav_req("PROPFIND", base + "/", user, password)
        hrefs = re.findall(r"<[^>]*href[^>]*>([^<]+)</[^>]*href>", body.decode("utf-8", "ignore"))
        from urllib.parse import unquote as _uq
        found = {}
        for href in hrefs:
            fn = href.rstrip("/").rsplit("/", 1)[-1]
            if not fn.endswith(".jsonl.gz"):
                continue
            key = _uq(fn)
            url = href if href.startswith("http") else dav.split("/")[0] + "//" + dav.split("/")[2] + href
            found[key] = url
            if key in seen or key.startswith(my_prefix):
                continue
            code, data = _webdav_req("GET", url, user, password)
            meta, recs = parse_package(data)
            if meta.get("space_id") not in (None, CURRENT_SPACE_ID):
                continue
            st = merge_records(recs, source=fn)
            for k in total:
                total[k] += st[k]
            seen.add(key)
            pulled += 1
        if push:
            name = _package_name()
            _webdav_req("PUT", base + "/" + name, user, password,
                        data=export_package_bytes())
            seen.add(name)
            # 清理旧包：每台设备只留最新一个
            for old in _packages_to_prune(list(found) + [name]):
                if old == name or old not in found or old not in seen:
                    continue
                try:
                    _webdav_req("DELETE", found[old], user, password)
                except Exception:
                    pass
        cfg["seen_packages"] = sorted(seen)[-500:]
        cfg["last_sync"] = now_str()
        cfg["last_result"] = (f"拉取 {pulled} 个包：新增 {total['added']}、"
                              f"更新 {total['updated']}、删除 {total['deleted']}、"
                              f"冲突 {total['conflicts']}；"
                              + ("已推送本机包" if push else "只拉取，未推送"))
        save_config()
        if "_auto_sync" in globals():
            # 刚同步过，告诉自动同步线程别再白推一次
            _auto_sync["sig"] = _data_sig()
            _auto_sync["dirty_at"] = 0.0
        return cfg["last_result"]


def sync_all():
    """同步所有勾选“参与同步”的空间。"""
    prev = CURRENT_SPACE_ID
    out = []
    try:
        for sp in spaces_registry()["spaces"]:
            try:
                load_space(sp["id"])
            except Exception as ex:
                out.append(sp["name"] + " 加载失败：" + str(ex))
                continue
            if not _sync_cfg().get("enabled"):
                continue
            try:
                out.append(sp["name"] + "：" + sync_now())
            except Exception as ex:
                out.append(sp["name"] + " 失败：" + str(ex))
    finally:
        try:
            load_space(prev)
        except Exception:
            pass
    return "；".join(out) or "没有空间勾选参与同步"


# ===== WebDAV 自动同步 =====
# 只处理当前空间，后台线程不切换空间全局状态（切了会让正在看的页面读到别的空间）。
# 规则：记录文件有改动、静置 5 秒后自动推一次；空闲时每 5 分钟只拉取一次别的
# 设备的变更。没配 WebDAV 时什么都不做，也就不会产生任何流量。
_auto_sync = {"sig": None, "dirty_at": 0.0, "last_pull": 0.0, "last_error": ""}


def _data_sig():
    try:
        return _state_sig(os.stat(DATA_FILE))
    except OSError:
        return None


def auto_sync_tick():
    cfg = _sync_cfg()
    if not (cfg.get("enabled") and (cfg.get("webdav_url") or "").strip()):
        return
    now = time.time()
    sig = _data_sig()
    if sig != _auto_sync["sig"]:
        # 有新改动：等 5 秒不再改动再推，避免连续记账时反复上传
        _auto_sync["sig"] = sig
        _auto_sync["dirty_at"] = now
        return
    if _auto_sync["dirty_at"] and now - _auto_sync["dirty_at"] >= 5:
        _auto_sync["dirty_at"] = 0.0
        _auto_sync_run(True)
        return
    if now - _auto_sync["last_pull"] >= 300:
        _auto_sync_run(False)


def _auto_sync_run(push):
    if not _sync_guard.acquire(blocking=False):
        return  # 正在同步（比如用户点了按钮），这次跳过
    try:
        _auto_sync["last_pull"] = time.time()
        sync_now(push=push)
        _auto_sync["last_error"] = ""
        try:
            _c = _sync_cfg()
            if _c.get("last_sync_error"):
                _c["last_sync_error"] = ""
                save_config()
        except Exception:
            pass
    except Exception as ex:
        _auto_sync["last_error"] = str(ex)
        try:
            _c = _sync_cfg()
            if _c.get("last_sync_error") != str(ex):
                _c["last_sync_error"] = str(ex)
                save_config()
        except Exception:
            pass
    finally:
        # 拉取合并也会改记录文件，标记成已同步，避免紧接着白推一次
        _auto_sync["sig"] = _data_sig()
        _auto_sync["dirty_at"] = 0.0
        _sync_guard.release()


def auto_sync_loop():
    _auto_sync["sig"] = _data_sig()
    while True:
        try:
            with _state_lock:
                auto_sync_tick()
        except Exception as ex:
            print(f"自动同步轮次失败：{ex}", file=sys.stderr)
        time.sleep(5)




# ===== 冲突处理：冲突副本文件识别（合并统一走 merge_records）=====
# 两边同时记账又断线时，同步软件会生成冲突副本。识别常见命名：
# 确定类（自动合并）：常见同步盘 *.sync-conflict-*、Resilio *.sync-conflict、
#   Dropbox/Nextcloud *(conflicted copy*)/（冲突副本*）、坚果云等含「冲突」。
# 不确定类（只提示，开关开或手动检查才合并）：OneDrive 带设备名副本、
#   Google Drive/iCloud/百度/阿里/坚果云的 (1)/ 2/副本 类副本、Resilio .sync/Archive。
# 只处理数据目录下 records 开头、内容可解析为记录的副本。合并规则：按 uuid 比
# (updated_at, device_id) 新者胜、墓碑生效，败者进冲突列表可恢复；合并前备份
# 主文件，冲突副本移入 conflict-backups/ 归档不直删。config 冲突只提示不合并。
_conflict_lock = threading.Lock()
_last_conflict_check = [0.0]


def _classify_conflict_name(fn, rec_base):
    """按文件名识别冲突副本来源，返回 (来源软件, 是否确定) 或 None。"""
    b = re.escape(rec_base)
    pats = [
        (rf"^{b}\.sync-conflict-.+\.jsonl$", "同步盘", True),
        (rf"^{b}\.sync-conflict(\.jsonl)?$", "Resilio Sync", True),
        (rf"^{b}\s*[\(（]conflicted copy.*[\)）]\.jsonl$",
         "Dropbox/Nextcloud", True),
        (rf"^{b}\s*[\(（]冲突副本.*[\)）]\.jsonl$",
         "Dropbox/Nextcloud/坚果云", True),
        (rf"^{b}.*冲突.*\.jsonl$", "坚果云/含冲突字样", True),
        (rf"^{b}-(?-i:[A-Z][A-Z0-9-]{{2,}})\.jsonl$", "OneDrive（设备名副本）", False),
        (rf"^{b}\s*\(\d+\)\.jsonl$", "Google Drive/百度/阿里/坚果云副本", False),
        (rf"^{b}\s+\d+\.jsonl$", "iCloud/Google Drive副本", False),
        (rf"^{b}.*副本.*\.jsonl$", "百度/阿里/坚果云副本", False),
        (rf"^{b}.*\bcopy\b.*\.jsonl$", "副本（copy）", False),
    ]
    for pat, source, certain in pats:
        if re.match(pat, fn, re.IGNORECASE):
            return source, certain
    return None


def _validate_records_file(path):
    """内容校验：返回 (合法行数, 坏行数, 最新修改时间)。"""
    ok = bad = 0
    latest = ""
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    r = json.loads(line)
                except ValueError:
                    bad += 1
                    continue
                if isinstance(r, dict) and r.get("uuid") and r.get("ts"):
                    ok += 1
                    latest = max(latest, str(r.get("updated_at") or r.get("ts") or ""))
                else:
                    bad += 1
    except OSError:
        return 0, 1, ""
    return ok, bad, latest



def _conflict_item(path, name, source, certain, ok, bad, latest):
    try:
        st = os.stat(path)
        size, mtime = st.st_size, int(st.st_mtime)
    except OSError:
        size, mtime = 0, 0
    item = {"path": path, "name": name, "source": source,
            "certain": certain, "valid": ok > 0 and bad <= ok,
            "count": ok, "bad": bad, "size": size, "mtime": mtime,
            "latest": latest}
    return item


def _find_conflict_file(name):
    recs_f, _ = _conflict_files()
    for item in recs_f:
        if item["name"] == name:
            return item
    raise ValueError("冲突文件不存在或已处理：" + str(name))


def _archive_conflict_file(item, prefix=""):
    import shutil as _sh
    d = os.path.dirname(DATA_FILE) or "."
    bak_dir = os.path.join(d, "conflict-backups")
    os.makedirs(bak_dir, exist_ok=True)
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    archived = os.path.join(bak_dir, prefix + os.path.basename(item["path"]))
    if os.path.exists(archived):
        archived = os.path.join(bak_dir, prefix + stamp + "-"
                                + os.path.basename(item["path"]))
    _sh.move(item["path"], archived)
    return archived


def _backup_main_file():
    import shutil as _sh
    d = os.path.dirname(DATA_FILE) or "."
    bak_dir = os.path.join(d, "conflict-backups")
    os.makedirs(bak_dir, exist_ok=True)
    if not os.path.exists(DATA_FILE):
        return ""
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    backup = os.path.join(bak_dir, f"backup-{stamp}-"
                          + os.path.basename(DATA_FILE))
    _sh.copyfile(DATA_FILE, backup)
    return backup


def _merge_one_conflict(item, backup=""):
    """合并单个冲突副本（统一 merge_records），副本归档，写处理记录。"""
    cfg = _sync_cfg()
    by = {}
    with open(item["path"], encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if isinstance(r, dict) and r.get("uuid"):
                by[r["uuid"]] = r
    st = merge_records(list(by.values()),
                       source=f"{item['source']}冲突文件 " + item["name"],
                       force_conflicts=True)
    archived = _archive_conflict_file(item)
    result = (f"已合并{item['source']}冲突文件 {item['name']}：新增 {st['added']}、"
              f"更新 {st['updated']}、删除 {st['deleted']}、"
              f"冲突 {st['conflicts']}（败者进冲突列表可恢复）；"
              f"主文件已备份、冲突副本已归档到 conflict-backups/")
    history = cfg.setdefault("conflict_history", [])
    history.append({"at": now_str(), "file": item["name"],
                    "source": item["source"], "stats": st,
                    "backup": os.path.basename(backup) if backup else "",
                    "archived": os.path.basename(archived),
                    "result": result})
    cfg["conflict_history"] = history[-20:]
    cfg["last_conflict_result"] = result
    cfg["last_conflict_at"] = now_str()
    save_config()
    load_records(force=True)
    return result


def conflict_file_action(name, act):
    """逐个处理冲突副本：merge 合并 /
    delete 移入 conflict-backups 回收（可恢复，不真删）。"""
    item = _find_conflict_file(name)
    cfg = _sync_cfg()
    if act == "delete":
        archived = _archive_conflict_file(item, prefix="deleted-")
        history = cfg.setdefault("conflict_history", [])
        result = (f"已删除冲突文件 {name}（移入 conflict-backups/"
                  f"{os.path.basename(archived)}，可恢复，未合并）")
        history.append({"at": now_str(), "file": name,
                        "source": item["source"], "result": result,
                        "archived": os.path.basename(archived)})
        cfg["conflict_history"] = history[-20:]
        cfg["last_conflict_result"] = result
        cfg["last_conflict_at"] = now_str()
        save_config()
        return result
    if act == "merge":
        if not item["valid"]:
            raise ValueError("该文件内容不是合法记录，不能合并，可舍弃或不操作留着")
        return _merge_one_conflict(item, backup=_backup_main_file())
    raise ValueError("未知冲突文件操作：" + str(act))

def conflict_batch_action(names, op):
    """批量处理所选冲突副本：merge 合并 / delete 舍弃归档。不操作即保留。"""
    names = [n for n in dict.fromkeys(names) if n]
    if not names:
        raise ValueError("请先勾选冲突文件")
    if op == "merge":
        backup = _backup_main_file()
        done, skipped = [], []
        for name in names:
            try:
                item = _find_conflict_file(name)
            except ValueError:
                skipped.append(name + "（不存在）")
                continue
            if not item["valid"]:
                skipped.append(name + "（内容不合法）")
                continue
            _merge_one_conflict(item, backup=backup)
            done.append(name)
        msg = f"已批量合并 {len(done)} 个冲突文件"
        if skipped:
            msg += "；跳过：" + "、".join(skipped)
        return msg
    if op == "delete":
        done = []
        for name in names:
            try:
                conflict_file_action(name, op)
                done.append(name)
            except ValueError:
                pass
        verb = "舍弃（归档可恢复）"
        return f"已批量{verb} {len(done)} 个冲突文件"
    raise ValueError("未知批量操作：" + str(op))


def _conflict_files():
    """扫描数据目录冲突副本。返回 (记录副本列表, config冲突文件列表)；
    记录副本为 dict: path/name/source/certain/valid/count。"""
    d = os.path.dirname(DATA_FILE) or "."
    rec_base = os.path.splitext(os.path.basename(DATA_FILE))[0]
    cfg_base = os.path.splitext(os.path.basename(CONFIG_PATH))[0]
    recs_f, cfgs_f = [], []
    try:
        names = sorted(os.listdir(d))
    except OSError:
        names = []
    for fn in names:
        path = os.path.join(d, fn)
        if not os.path.isfile(path) or path == DATA_FILE:
            continue
        cls = _classify_conflict_name(fn, rec_base)
        if cls:
            ok, bad, latest = _validate_records_file(path)
            recs_f.append(_conflict_item(path, fn, cls[0], cls[1], ok, bad, latest))
        elif (fn.startswith(cfg_base) and fn != os.path.basename(CONFIG_PATH)
              and any(k in fn for k in
                      ("sync-conflict", "conflicted", "冲突"))):
            cfgs_f.append(path)
    # Resilio Sync 归档目录 .sync/Archive 里的记录副本（不确定类，只提示）
    arch = os.path.join(d, ".sync", "Archive")
    try:
        for fn in sorted(os.listdir(arch)):
            if fn.startswith(rec_base) and fn.endswith(".jsonl"):
                path = os.path.join(arch, fn)
                ok, bad, latest = _validate_records_file(path)
                recs_f.append(_conflict_item(path, ".sync/Archive/" + fn,
                                             "Resilio Sync归档", False,
                                             ok, bad, latest))
    except OSError:
        pass
    # 处理完移走的副本不在数据目录，列表自然不再显示；不操作的留着
    return recs_f, cfgs_f


def check_sync_conflicts(manual=False):
    """检测并合并同步软件冲突副本。返回结果说明，无冲突返回 None。
    自动模式：确定类自动合并，不确定类需 auto_uncertain 开关（默认关）只提示；
    manual=True 手动检查：确定+不确定都合并（内容合法的）。"""
    import shutil as _sh, time as _time
    cfg = _sync_cfg()
    if not manual and cfg.get("auto_conflict", True) is False:
        return None
    if not _conflict_lock.acquire(blocking=False):
        return None
    try:
        _last_conflict_check[0] = _time.time()
        rec_files, cfg_files = _conflict_files()
        msgs = []
        if cfg_files:
            msgs.append("发现 config 冲突副本（只提示、未自动合并，请人工核对）："
                        + "、".join(os.path.basename(x) for x in cfg_files))
        todo, pending = [], []
        for item in rec_files:
            if not item["valid"]:
                pending.append(item["name"] + f"（{item['source']}，"
                               "内容不是合法记录，未合并）")
            elif item["certain"] or manual or cfg.get("auto_uncertain"):
                todo.append(item)
            else:
                pending.append(item["name"] + f"（{item['source']}，"
                               "不确定副本，未自动合并；同步页手动检查可合并，"
                               "或开「不确定副本自动合并」）")
        if pending:
            msgs.append("待确认副本：" + "；".join(pending))
        if not todo:
            if manual and not msgs:
                return "没有发现冲突副本"
            return "；".join(msgs) if msgs else None
        backup = _backup_main_file()
        for item in todo:
            msgs.append(_merge_one_conflict(item, backup=backup))
        cfg["last_conflict_result"] = "；".join(msgs)
        cfg["last_conflict_at"] = now_str()
        save_config()
        load_records(force=True)
        return cfg["last_conflict_result"]
    finally:
        _conflict_lock.release()


def maybe_auto_check_conflicts():
    """打开明细/同步页时自动检测（30 秒内不重复扫目录）。"""
    import time as _time
    if _time.time() - _last_conflict_check[0] < 30:
        return None
    try:
        return check_sync_conflicts()
    except Exception:
        return None  # 自动处理失败不挡页面，同步页手动检查会报具体错误


def money(x):
    """金额展示统一走 Decimal 量化到分，避免 float 二进制误差在 0.005 边界抖动。"""
    try:
        v = dec(x).quantize(CENT, rounding=ROUND_HALF_UP)
        return f"{ZERO if abs(v) < EPS else v:.2f}"
    except (TypeError, ValueError, ArithmeticError):
        return "0.00"


def esc(s):
    return html.escape("" if s is None else str(s), quote=True)


def parse_tags(s):
    """标签输入：按空格/逗号（中英文、顿号）切分，去重保序。"""
    parts = re.split(r"[\s,，、]+", (s or "").strip())
    out = []
    for p in parts:
        if p and p not in out:
            out.append(p)
    return out


def months_of(recs):
    return sorted({r["ts"][:7] for r in recs if r.get("ts") and len(r["ts"]) >= 7}, reverse=True)


def parse_dt(s):
    """表单的 datetime-local（YYYY-MM-DDTHH:MM）或 YYYY-MM-DD HH:MM:SS -> 后者。"""
    s = (s or "").strip().replace("T", " ")
    if len(s) == 16:
        s += ":00"
    return s


def billing_cycle(account, ym):
    """账单月 ym（YYYY-MM）的周期：上月账单日+1 天 -> 本月账单日。
    账单日取 config.json 里的 statement_day，未配置的按自然月。"""
    y, m = int(ym[:4]), int(ym[5:7])
    d = STMT_DAY.get(account)
    if not d:
        start = date(y, m, 1)
        end = (date(y + 1, 1, 1) if m == 12 else date(y, m + 1, 1)) - timedelta(days=1)
        return start, end
    end = date(y, m, min(d, calendar.monthrange(y, m)[1]))
    # 周期起点 = 上月账单日 + 1 天
    pm_y, pm_m = (y - 1, 12) if m == 1 else (y, m - 1)
    pm_d = STMT_DAY.get(account, d)
    pm_end = date(pm_y, pm_m, min(pm_d, calendar.monthrange(pm_y, pm_m)[1]))
    start = pm_end + timedelta(days=1)
    return start, end


def acct_delta(r, name):
    """一笔记录对某账户余额的增减（口径同账户页）：支出减（退款加回）、收入加、
    转账/借出/收款/还款 account->account2；借入 account 是债权人
    （backfill-db 的专用现金3 相反）；利息已拆独立支出行，不扣 interest 字段。"""
    amt = dec(r["amount"])
    a, a2, t = r.get("account") or "", r.get("account2") or "", effective_type(r)
    if t == "支出":
        return (amt if is_refund(r) else -amt) if a == name else ZERO
    if t == "收入":
        return amt if a == name else ZERO
    if t in ("转账", "借出", "收款", "还款"):
        return (-amt if a == name else ZERO) + (amt if a2 == name else ZERO)
    if t == "借入":
        if r.get("source") == "backfill-db" and a == "专用现金3":
            return (amt if a == name else ZERO) + (-amt if a2 == name else ZERO)
        return (amt if a2 == name else ZERO) + (-amt if a == name else ZERO)
    return ZERO



def sort_accounts(names, recs):
    """账户排序：非零余额（含负数）优先于零余额；同为非零/同为零按最近交易倒序；
    再同按余额绝对值倒序，最后按名字。"""
    bal, last = {}, {}
    for r in recs:
        for a in {r.get("account") or "", r.get("account2") or ""}:
            if not a:
                continue
            bal[a] = bal.get(a, ZERO) + acct_delta(r, a)
            if r.get("ts", "") > last.get(a, ""):
                last[a] = r["ts"]
    # ts 字符串倒序：用负序技巧——先按名字升序，再依次稳定排序
    out = sorted(names)
    out.sort(key=lambda a: -abs(bal.get(a, ZERO)))
    out.sort(key=lambda a: last.get(a, ""), reverse=True)
    out.sort(key=lambda a: 0 if abs(bal.get(a, ZERO)) >= EPS else 1)
    # 手动拖拽顺序（设置→账户拖动，2026-12-24）优先：排过的按手动序在前
    _ord = [a for a in CONFIG.get("account_order", []) if a in out]
    if _ord:
        out = _ord + [a for a in out if a not in _ord]
    return out

# ---------------- xlsx 导出（标准库 zipfile 手写最小 Open XML） ----------------

def write_xlsx(rows, headers):
    """rows: list of list（字符串/数字），返回 .xlsx 的 bytes。"""
    def col_letter(i):
        s = ""
        i += 1
        while i:
            i, r = divmod(i - 1, 26)
            s = chr(65 + r) + s
        return s

    sheet_rows = []
    for ri, row in enumerate(rows, start=1):
        cells = []
        for ci, v in enumerate(row):
            ref = f"{col_letter(ci)}{ri}"
            if isinstance(v, (int, float)):
                cells.append(f'<c r="{ref}" s="1"><v>{v}</v></c>')
            else:
                cells.append(f'<c r="{ref}" t="inlineStr"><is><t>{html.escape(str(v))}</t></is></c>')
        sheet_rows.append("<row>" + "".join(cells) + "</row>")
    sheet = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
        '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
        "<sheetData>" + "".join(sheet_rows) + "</sheetData></worksheet>"
    )
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
                   '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
                   '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
                   '<Default Extension="xml" ContentType="application/xml"/>'
                   '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
                   '<Override PartName="/xl/worksheets/sheet1.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
                   '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
                   "</Types>")
        z.writestr("_rels/.rels",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
                   '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
                   "</Relationships>")
        z.writestr("xl/workbook.xml",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
                   '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
                   'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
                   "<sheets><sheet name=\"明细\" sheetId=\"1\" r:id=\"rId1\"/></sheets></workbook>")
        z.writestr("xl/_rels/workbook.xml.rels",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
                   '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet1.xml"/>'
                   '<Relationship Id="rId2" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
                   "</Relationships>")
        z.writestr("xl/worksheets/sheet1.xml", sheet)
        z.writestr("xl/styles.xml",
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
                   '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
                   '<numFmts><numFmt numFmtId="164" formatCode="#,##0.00"/></numFmts>'
                   '<fonts><font><sz val="11"/><name val="Calibri"/></font>'
                   '<font><b/></font></fonts>'
                   '<fills><fill><patternFill patternType="none"/></fill></fills>'
                   '<borders><border/></borders><cellStyleXfs><xf numFmtId="0" fontId="0"/></cellStyleXfs>'
                   '<cellXfs><xf numFmtId="0" fontId="0"/><xf numFmtId="164" fontId="0" applyNumberFormat="1"/></cellXfs>'
                   '<cellStyles><cellStyle name="Normal" xfId="0" builtinId="0"/></cellStyles></styleSheet>')
    return buf.getvalue()


# ===== 通用实体管理：账户/账本/类别/商家/成员/标签的增删改、迁移、回收站 =====
# 规则：有数据的实体不能直接删除，必须先选迁移目标把记录迁走，再进回收站；
# 改名/迁移批量改记录前自动备份 records 文件，笔数与金额合计不变。
ACCOUNT_GROUPS = ["现金", "存款账户", "信用卡", "投资账户", "储值卡", "固定资产", "应收应付"]
ENTITY_KINDS = {"account": "账户", "ledger": "账本", "category": "类别",
                "merchant": "商家", "member": "成员", "tag": "标签"}
ENTITY_SECTION = {"account": "accounts", "ledger": "ledgers", "category": "cats",
                  "merchant": "merchants", "member": "members", "tag": "tags"}
CAT_KINDS = {"expense1": "支出大类", "expense2": "支出小类",
             "income1": "收入大类", "income2": "收入小类",
             "transfer1": "转账大类", "transfer2": "转账小类",
             "income": "收入类别", "transfer": "转账类别"}
_CUSTOM_KEY = {"account": "custom_accounts", "merchant": "merchants",
               "member": "members", "tag": "tags"}


def _cfg_list(key):
    v = CONFIG.setdefault(key, [])
    if not isinstance(v, list):
        v = CONFIG[key] = list(v)
    return v


def encode_entity(kind, name, cat_kind="", parent=""):
    return json.dumps([kind, cat_kind, parent, name], ensure_ascii=False)


def parse_entity(s):
    try:
        v = json.loads(s or "")
        if isinstance(v, list) and len(v) == 4:
            return {"kind": v[0], "cat_kind": v[1], "parent": v[2], "name": v[3]}
    except (ValueError, TypeError):
        pass
    return {"kind": "", "cat_kind": "", "parent": "", "name": s or ""}


def cat_search_href(e):
    """类别管理笔数链接：进搜索页按该类别精确筛选（与 entity_count 同口径）。"""
    return "/search?cat=" + quote(encode_entity(
        e["kind"], e["name"], e["cat_kind"], e["parent"]))


def entity_search_href(e):
    """各管理编辑页「查看明细」：进搜索页按该实体精确筛选（与 entity_count 同口径）。"""
    if e["kind"] == "category":
        return cat_search_href(e)
    return "/search?ent=" + quote(encode_entity(
        e["kind"], e["name"], e["cat_kind"], e["parent"]))


def entity_label(e):
    if e["kind"] == "member" and not e["name"]:
        return "成员：未填写"
    if e["kind"] == "category" and e["cat_kind"] == "income" and not e["name"]:
        return "收入：未分类"
    if e["kind"] == "category":
        if e["cat_kind"].endswith("2"):
            _t = {"expense2": "支出", "income2": "收入", "transfer2": "转账"}.get(e["cat_kind"], "")
            return f"{_t}：{e['parent']}/{e['name']}"
        return f"{CAT_KINDS.get(e['cat_kind'], '类别')}：{e['name']}"
    return f"{ENTITY_KINDS.get(e['kind'], '')}：{e['name']}"


def _is_fixed_loan_sub(e):
    """借入/借出/还款/收款的默认同名小类：固定，不可改名删除，
    只能在其大类下新增其他小类（如车贷/垫付）。"""
    return (e.get("kind") == "category" and e.get("cat_kind") == "transfer2"
            and e.get("parent") in LOAN_TYPES and e.get("name") == e.get("parent"))


def _cat_entities(recs):
    """类别实体列表（config 类别表 + 记录里出现但不在表里的）。"""
    cfg = CONFIG.get("categories", {})
    out, seen = [], set()

    def add(cat_kind, parent, name):
        k = (cat_kind, parent, name)
        if name and k not in seen:
            seen.add(k)
            out.append({"kind": "category", "cat_kind": cat_kind,
                        "parent": parent, "name": name})
    for big, subs in (cfg.get("expense") or {}).items():
        add("expense1", "", big)
        for s in subs or []:
            add("expense2", big, s)
    for kind in ("income", "transfer"):
        for grp, subs in cat_dict(kind, cfg.get(kind)).items():
            add(kind + "1", "", grp)
            for s in subs or []:
                add(kind + "2", grp, s)
    for r in recs:
        t = r.get("type")
        if t == "支出":
            if r.get("cat1"):
                add("expense1", "", r["cat1"])
            if r.get("cat2"):
                add("expense2", r.get("cat1") or "", r["cat2"])
        elif t == "收入":
            grp = income_group(r.get("cat2"), r.get("cat1") or "")
            add("income1", "", grp)
            if r.get("cat2"):
                add("income2", grp, r["cat2"])
        elif t == "转账":
            grp = r.get("cat1") if (r.get("cat1") or "") in TRANSFER_GROUPS else "转账"
            add("transfer1", "", grp)
            if r.get("cat2"):
                add("transfer2", grp, r["cat2"])
    return out


def orphan_cats(recs):
    """不在类别表里的记录类别：[(kind, 大类, 小类, 笔数, 金额)]。
    删类别/恢复默认/清除自加只改配置，记录类别还在，就会落到这里。"""
    cfg = CONFIG.get("categories", {}) or {}
    tables = {}
    for kind in ("expense", "income", "transfer"):
        d = cfg.get(kind) if kind == "expense" else cat_dict(kind, cfg.get(kind))
        tables[kind] = {g: set(subs or []) for g, subs in (d or {}).items()}
    agg = {}
    for r in recs:
        t = r.get("type")
        if t == "支出":
            kind, big, sub = "expense", r.get("cat1") or "", r.get("cat2") or ""
        elif t == "收入":
            kind, sub = "income", r.get("cat2") or ""
            big = income_group(sub, r.get("cat1") or "")
        elif t == "转账":
            kind, sub = "transfer", r.get("cat2") or ""
            big = r.get("cat1") if (r.get("cat1") or "") in TRANSFER_GROUPS else "转账"
        else:
            continue
        if sub in tables[kind].get(big, set()):
            continue
        a = agg.setdefault((kind, big, sub), [0, 0.0])
        a[0] += 1
        a[1] += float(r.get("amount") or 0)
    return sorted(((k, b, s, n, amt) for (k, b, s), (n, amt) in agg.items()),
                  key=lambda x: (x[0], x[1], -x[3]))


def all_entities(recs, kind):
    """某类实体的全部实体（记录 + config 自加名单），返回 entity dict 列表。"""
    if kind == "category":
        return _cat_entities(recs)
    if kind == "account":
        names = settings_accounts(recs)
    elif kind == "ledger":
        names = list(LEDGERS) + [l for l in sorted({r["ledger"] for r in recs})
                                 if l not in LEDGERS]
    elif kind == "merchant":
        names = sorted({r["merchant"] for r in recs if r.get("merchant")}
                       | set(_cfg_list("merchants")))
    elif kind == "member":
        names = sorted({r["member"] for r in recs if r.get("member")}
                       | set(_cfg_list("members"))
                       | ({DEFAULT_MEMBER} if DEFAULT_MEMBER else set()))
    elif kind == "tag":
        names = sorted({t for r in recs for t in (r.get("tags") or [])}
                       | set(_cfg_list("tags")))
    else:
        names = []
    return [{"kind": kind, "cat_kind": "", "parent": "", "name": n} for n in names]


def _rec_matches(r, e):
    kind, name = e["kind"], e["name"]
    if kind == "account":
        return r.get("account") == name or r.get("account2") == name
    if kind == "ledger":
        return r.get("ledger") == name
    if kind == "merchant":
        return (r.get("merchant") or "") == name
    if kind == "member":
        return (r.get("member") or "") == name
    if kind == "tag":
        return name in (r.get("tags") or [])
    if kind == "category":
        ck = e["cat_kind"]
        if ck == "expense1":
            return r.get("type") == "支出" and (r.get("cat1") or "") == name
        if ck == "expense2":
            return (r.get("type") == "支出" and (r.get("cat2") or "") == name
                    and (r.get("cat1") or "") == e["parent"])
        if ck == "income1":
            return r.get("type") == "收入" and income_group(r.get("cat2"), r.get("cat1") or "") == name
        if ck == "income2":
            return (r.get("type") == "收入" and (r.get("cat2") or "") == name
                    and income_group(r.get("cat2"), r.get("cat1") or "") == e["parent"])
        if ck == "income":
            return r.get("type") == "收入" and (r.get("cat2") or "") == name
        if ck == "transfer1":
            grp = r.get("cat1") if (r.get("cat1") or "") in TRANSFER_GROUPS else "转账"
            return r.get("type") == "转账" and grp == name
        if ck == "transfer2":
            grp = r.get("cat1") if (r.get("cat1") or "") in TRANSFER_GROUPS else "转账"
            return (r.get("type") == "转账" and (r.get("cat2") or "") == name
                    and grp == e["parent"])
        if ck == "transfer":
            if e.get("parent") == "借贷":
                return r.get("type") == "转账" and (r.get("cat1") or "") == name
            return r.get("type") == "转账" and (r.get("cat2") or "") == name
    return False


def entity_count(recs, e):
    return sum(1 for r in recs if _rec_matches(r, e))


def _transform_rec(r, src, dst):
    """把一条记录从 src 实体迁到 dst；不涉及返回 None。"""
    if not _rec_matches(r, src):
        return None
    nr = dict(r)
    kind, name, dname = src["kind"], src["name"], dst["name"]
    if kind == "account":
        if nr.get("account") == name:
            nr["account"] = dname
        if nr.get("account2") == name:
            nr["account2"] = dname
    elif kind == "ledger":
        nr["ledger"] = dname
    elif kind == "merchant":
        nr["merchant"] = dname
    elif kind == "member":
        nr["member"] = dname
    elif kind == "tag":
        tags = []
        for t in (nr.get("tags") or []):
            t = dname if t == name else t
            if t and t not in tags:
                tags.append(t)
        nr["tags"] = tags
    elif kind == "category":
        ck = src["cat_kind"]
        if ck == "expense1":
            nr["cat1"] = dname
        elif ck == "expense2":
            nr["cat1"] = dst["parent"]
            nr["cat2"] = dname
        elif ck in ("income1", "transfer1"):
            nr["cat1"] = dname
        elif ck in ("income2", "transfer2"):
            nr["cat1"] = dst["parent"]
            nr["cat2"] = dname
        elif ck == "transfer" and src.get("parent") == "借贷":
            nr["cat1"] = dname
        elif ck in ("income", "transfer"):
            nr["cat2"] = dname
    nr["updated_at"] = now_str()
    _attach_history(nr, r)
    return nr


def backup_data(tag):
    """批量改记录前备份 records + config（同目录带时间戳）。"""
    import shutil
    ts = datetime.now().strftime("%Y%m%d-%H%M%S-%f")
    for path in (DATA_FILE, CONFIG_PATH):
        if os.path.isfile(path):
            shutil.copy2(path, f"{path}.bak-{ts}-{tag}")
    return ts


def _batch_apply(recs, src, dst):
    """批量迁移/改名：备份后追加新版本，校验笔数与金额合计不变。返回改动笔数。"""
    changed = [nr for r in recs if (nr := _transform_rec(r, src, dst))]
    if not changed:
        return 0
    before_n = len(recs)
    before_amt = fnum(sum(dec(r["amount"]) for r in recs))
    if fnum(sum(dec(r["amount"]) for r in changed)) != \
        fnum(sum(dec(r["amount"]) for r in recs if _rec_matches(r, src))):
        raise ValueError("迁移金额校验失败，未写入任何数据")
    backup_data("migrate")
    with _lock:
        os.makedirs(os.path.dirname(DATA_FILE), exist_ok=True)
        with open(DATA_FILE, "a", encoding="utf-8") as f:
            for nr in changed:
                f.write(json.dumps(nr, ensure_ascii=False) + "\n")
            f.flush()
            os.fsync(f.fileno())
        after = load_records(force=True)
    if len(after) != before_n or \
            fnum(sum(dec(r["amount"]) for r in after)) != before_amt:
        raise ValueError("迁移后校验失败（笔数/金额变化），已保留备份，请检查")
    return len(changed)


def _entity_exists(recs, e):
    return any(x["name"] == e["name"] and x["cat_kind"] == e["cat_kind"]
               and x["parent"] == e["parent"] for x in all_entities(recs, e["kind"]))


def migrate_entity(recs, src, dst):
    """数据迁移：把 src 下的记录批量迁到 dst（不删除 src）。返回笔数。"""
    if src["kind"] != dst["kind"] or not src["name"] or not dst["name"]:
        raise ValueError("请选择要迁移的源和目标")
    if src["kind"] == "category" and src["cat_kind"] != dst["cat_kind"]:
        raise ValueError("类别只能迁移到同类类别")
    if (src["name"], src["cat_kind"], src["parent"]) == \
            (dst["name"], dst["cat_kind"], dst["parent"]):
        raise ValueError("源和目标不能相同")
    if not _entity_exists(recs, dst):
        raise ValueError(f"目标不存在：{entity_label(dst)}")
    n = _batch_apply(recs, src, dst)
    # 支出/收入大类迁移：源小类并入目标大类类别表，保证记一笔里选得到
    if src["kind"] == "category" and src["cat_kind"] in ("expense1", "income1"):
        _k = "expense" if src["cat_kind"] == "expense1" else "income"
        exp = CONFIG.setdefault("categories", {}).setdefault(_k, {})
        if _k == "income":
            exp = cat_dict("income", exp)
            CONFIG["categories"]["income"] = exp
        subs = exp.setdefault(dst["name"], [])
        for s in exp.get(src["name"], []):
            if s not in subs:
                subs.append(s)
        save_config()
    return n


def _rename_in_config(src, new):
    kind, name = src["kind"], src["name"]
    if kind == "account":
        for key in ("custom_accounts", "hidden_accounts", "ignore_balance",
                    "deleted_accounts"):
            lst = _cfg_list(key)
            CONFIG[key] = [new if x == name else x for x in lst]
        for key in ("account_groups", "statement_day", "due_day", "due_day_mode", "annual_fee_rule",
                    "credit_limit", "annual_fee", "expiry"):
            d = CONFIG.setdefault(key, {})
            if name in d:
                d[new] = d.pop(name)
        ACCT_GROUP_MAP.clear()
        ACCT_GROUP_MAP.update(CONFIG.get("account_groups", {}))
        DELETED_ACCOUNTS.clear()
        DELETED_ACCOUNTS.update(CONFIG.get("deleted_accounts", []))
        STMT_DAY.clear()
        STMT_DAY.update({k: int(v) for k, v in
                         CONFIG.get("statement_day", {}).items()})
    elif kind == "ledger":
        for i, x in enumerate(LEDGERS):
            if x == name:
                LEDGERS[i] = new
        CONFIG["ledgers"] = list(LEDGERS)
        CONFIG["hidden_ledgers"] = [new if x == name else x
                                     for x in _cfg_list("hidden_ledgers")]
    elif kind in _CUSTOM_KEY:
        key = _CUSTOM_KEY[kind]
        CONFIG[key] = [new if x == name else x for x in _cfg_list(key)]
        if kind == "member" and CONFIG.get("default_member") == name:
            CONFIG["default_member"] = new
            globals()["DEFAULT_MEMBER"] = new
    elif kind == "category":
        cats = CONFIG.setdefault("categories", {})
        ck = src["cat_kind"]
        if ck in ("expense1", "income1"):
            _k = "expense" if ck == "expense1" else "income"
            exp = cats.get(_k) or {}
            if _k == "income":
                exp = cat_dict("income", exp)
            cats[_k] = {(new if k == name else k): v for k, v in exp.items()}
        elif ck == "expense2":
            subs = (cats.get("expense") or {}).get(src["parent"]) or []
            if name in subs:
                subs[subs.index(name)] = new
        elif ck in ("income2", "transfer2", "income", "transfer"):
            kind = ck.rstrip("2")
            d = cat_dict(kind, cats.get(kind))
            subs = d.get(src["parent"]) or []
            if name in subs:
                subs[subs.index(name)] = new
            cats[kind] = d
    save_config()


def rename_entity(recs, src, new):
    new = (new or "").strip()
    if not new:
        raise ValueError("新名字不能为空")
    if new == src["name"]:
        raise ValueError("新名字和原来一样")
    if _is_fixed_loan_sub(src):
        raise ValueError("借贷默认同名小类是固定的，不能改名；只能在其大类下新增其他小类（如车贷/垫付）")
    if src["kind"] == "category" and (src.get("parent") == "借贷"
            or src.get("cat_kind") == "transfer1"):
        raise ValueError("转账大类是固定的，不能改名；只能改其下小类")
    dst = dict(src, name=new)
    if _entity_exists(recs, dst):
        raise ValueError(f"已经有同名的了：{new}（想合并请用数据迁移）")
    n = _batch_apply(recs, src, dst)
    _rename_in_config(src, new)
    return n


def add_entity(recs, kind, name, group="", cat_kind="", parent=""):
    name = (name or "").strip()
    if not name:
        raise ValueError("名字不能为空")
    e = {"kind": kind, "cat_kind": cat_kind, "parent": parent, "name": name}
    if _entity_exists(recs, e):
        raise ValueError(f"已经有了：{name}")
    if kind == "account":
        if group not in ACCOUNT_GROUPS:
            group = "应收应付"
        _cfg_list("custom_accounts").append(name)
        CONFIG.setdefault("account_groups", {})[name] = group
        ACCT_GROUP_MAP[name] = group
        if name in DELETED_ACCOUNTS:  # 回收站里同名账户重新启用
            DELETED_ACCOUNTS.discard(name)
            CONFIG["deleted_accounts"] = sorted(DELETED_ACCOUNTS)
    elif kind == "ledger":
        LEDGERS.append(name)
        CONFIG["ledgers"] = list(LEDGERS)
        CONFIG["hidden_ledgers"] = [x for x in _cfg_list("hidden_ledgers") if x != name]
    elif kind in _CUSTOM_KEY:
        _cfg_list(_CUSTOM_KEY[kind]).append(name)
    elif kind == "category":
        cats = CONFIG.setdefault("categories", {})
        if cat_kind == "expense1":
            cats.setdefault("expense", {}).setdefault(name, [])
        elif cat_kind == "expense2":
            if not parent:
                raise ValueError("支出小类要选所属大类")
            cats.setdefault("expense", {}).setdefault(parent, []).append(name)
        elif cat_kind == "income1":
            d = cat_dict("income", cats.get("income"))
            d.setdefault(name, [])
            cats["income"] = d
        elif cat_kind == "transfer1":
            raise ValueError("转账大类是固定的，不能新增；只能在其下加小类")
        elif cat_kind in ("income2", "transfer2", "income", "transfer"):
            kind = cat_kind.rstrip("2")
            d = cat_dict(kind, cats.get(kind))
            if parent not in d:
                raise ValueError("小类要选所属大类")
            if name not in d[parent]:
                d[parent].append(name)
            cats[kind] = d
        else:
            raise ValueError("请选择类别类型")
    else:
        raise ValueError("未知类型")
    save_config()
    return e


def _trash_add(kind, name, data):
    import uuid as _u
    entry = {"id": str(_u.uuid4()), "kind": kind, "name": name,
             "deleted_at": now_str(), "data": data}
    _cfg_list("trash").append(entry)
    return entry


def delete_entity(recs, src, target=None):
    """删除实体：有数据必须先迁移到 target；删除后进回收站。返回迁移笔数。"""
    kind, name = src["kind"], src["name"]
    if _is_fixed_loan_sub(src):
        raise ValueError("借贷默认同名小类是固定的，不能删除；只能在其大类下新增其他小类（如车贷/垫付）")
    if kind == "category" and src.get("cat_kind") == "transfer1":
        raise ValueError("转账大类是固定的，不能删除；只能删其下小类")
    if kind == "ledger" and len(LEDGERS) <= 1 and name in LEDGERS:
        raise ValueError("至少保留一个账本")
    n = entity_count(recs, src)
    moved = 0
    if n:
        if target is None:
            raise ValueError(f"「{name}」下有 {n} 笔记录，不能直接删除，"
                             "请先选择迁移目标")
        if not target.get("name"):
            # 例外：成员/标签/商家可留空（历史记录该字段清空）；账户/账本/类别必须迁移
            if kind not in ("merchant", "member", "tag"):
                raise ValueError(f"「{name}」下有 {n} 笔记录，{ENTITY_KINDS[kind]}"
                                 "不能留空，请选择迁移目标")
            moved = _batch_apply(recs, src, dict(src, name=""))
        else:
            moved = migrate_entity(recs, src, target)
        recs = load_records(force=True)
        if entity_count(recs, src):
            raise ValueError("迁移后仍有记录，未删除")
    data = {"cat_kind": src["cat_kind"], "parent": src["parent"]}
    if kind == "account":
        data.update(group=acct_group(name),
                    hidden=name in hidden_accounts(),
                    ignore=name in set(CONFIG.get("ignore_balance", [])),
                    **acct_meta(name))
        for key in ("custom_accounts", "hidden_accounts", "ignore_balance"):
            CONFIG[key] = [x for x in _cfg_list(key) if x != name]
        CONFIG.setdefault("account_groups", {}).pop(name, None)
        ACCT_GROUP_MAP.pop(name, None)
        for _k in ("statement_day", "due_day", "due_day_mode", "credit_limit", "annual_fee", "annual_fee_rule", "expiry"):
            CONFIG.setdefault(_k, {}).pop(name, None)
        STMT_DAY.pop(name, None)
        DELETED_ACCOUNTS.add(name)
        CONFIG["deleted_accounts"] = sorted(DELETED_ACCOUNTS)
    elif kind == "ledger":
        data["hidden"] = name in hidden_ledgers()
        if name in LEDGERS:
            LEDGERS.remove(name)
        CONFIG["ledgers"] = list(LEDGERS)
        CONFIG["hidden_ledgers"] = [x for x in _cfg_list("hidden_ledgers") if x != name]
    elif kind in _CUSTOM_KEY:
        key = _CUSTOM_KEY[kind]
        CONFIG[key] = [x for x in _cfg_list(key) if x != name]
        if kind == "member" and CONFIG.get("default_member") == name:
            CONFIG["default_member"] = (target or {}).get("name") or DEFAULT_MEMBERS[0]
            globals()["DEFAULT_MEMBER"] = CONFIG["default_member"]
    elif kind == "category":
        cats = CONFIG.setdefault("categories", {})
        ck = src["cat_kind"]
        if ck in ("expense1", "income1"):
            _k = "expense" if ck == "expense1" else "income"
            _d = cats.get(_k) or {}
            if _k == "income":
                _d = cat_dict("income", _d)
                cats["income"] = _d
            data["subs"] = _d.pop(name, [])
        elif ck == "expense2":
            subs = (cats.get("expense") or {}).get(src["parent"]) or []
            if name in subs:
                subs.remove(name)
        elif ck in ("income2", "transfer2", "income", "transfer"):
            kind = ck.rstrip("2")
            d = cat_dict(kind, cats.get(kind))
            subs = d.get(src["parent"]) or []
            if name in subs:
                subs.remove(name)
            cats[kind] = d
    _trash_add(kind, name, data)
    save_config()
    return moved


def trash_entries():
    return list(CONFIG.get("trash", []))


def restore_trash(entry_id):
    entries = _cfg_list("trash")
    entry = next((x for x in entries if x.get("id") == entry_id), None)
    if not entry:
        raise ValueError("回收站里找不到这一项")
    kind, name, data = entry["kind"], entry["name"], entry.get("data") or {}
    if kind == "account":
        DELETED_ACCOUNTS.discard(name)
        CONFIG["deleted_accounts"] = sorted(DELETED_ACCOUNTS)
        if name not in _cfg_list("custom_accounts"):
            _cfg_list("custom_accounts").append(name)
        grp = data.get("group") or "应收应付"
        CONFIG.setdefault("account_groups", {})[name] = grp
        ACCT_GROUP_MAP[name] = grp
        if data.get("hidden") and name not in _cfg_list("hidden_accounts"):
            _cfg_list("hidden_accounts").append(name)
        if data.get("ignore") and name not in _cfg_list("ignore_balance"):
            _cfg_list("ignore_balance").append(name)
        for _k in ("statement_day", "due_day", "due_day_mode", "credit_limit", "annual_fee", "annual_fee_rule", "expiry"):
            if data.get(_k) is not None:
                CONFIG.setdefault(_k, {})[name] = data[_k]
        if data.get("statement_day"):
            STMT_DAY[name] = int(data["statement_day"])
    elif kind == "ledger":
        if name not in LEDGERS:
            LEDGERS.append(name)
        CONFIG["ledgers"] = list(LEDGERS)
        if data.get("hidden") and name not in _cfg_list("hidden_ledgers") \
                and len(visible_ledgers()) > 1:
            _cfg_list("hidden_ledgers").append(name)
    elif kind in _CUSTOM_KEY:
        if name not in _cfg_list(_CUSTOM_KEY[kind]):
            _cfg_list(_CUSTOM_KEY[kind]).append(name)
    elif kind == "category":
        cats = CONFIG.setdefault("categories", {})
        ck = data.get("cat_kind")
        if ck in ("expense1", "income1"):
            _k = "expense" if ck == "expense1" else "income"
            if _k == "income":
                cats["income"] = cat_dict("income", cats.get("income"))
            exp = cats.setdefault(_k, {})
            subs = exp.setdefault(name, [])
            for s in data.get("subs") or []:
                if s not in subs:
                    subs.append(s)
        elif ck == "expense2":
            subs = cats.setdefault("expense", {}).setdefault(data.get("parent", ""), [])
            if name not in subs:
                subs.append(name)
        elif ck in ("income2", "transfer2", "income", "transfer"):
            kind = ck.rstrip("2")
            d = cat_dict(kind, cats.get(kind))
            parent = data.get("parent") if data.get("parent") in d else \
                (next(iter(d), "其他收入" if kind == "income" else "转账"))
            if name not in d[parent]:
                d[parent].append(name)
            cats[kind] = d
    CONFIG["trash"] = [x for x in entries if x.get("id") != entry_id]
    save_config()
    return entry


def purge_trash(entry_id):
    entries = _cfg_list("trash")
    if not any(x.get("id") == entry_id for x in entries):
        raise ValueError("回收站里找不到这一项")
    CONFIG["trash"] = [x for x in entries if x.get("id") != entry_id]
    save_config()


_deleted_cache = {"mtime": None, "size": None, "records": []}


def load_deleted_records():
    """回收站里的明细：每个 uuid 最后一行是 deleted 的记录。"""
    try:
        st = os.stat(DATA_FILE)
    except FileNotFoundError:
        return []
    if _deleted_cache["mtime"] == st.st_mtime_ns and \
            _deleted_cache["size"] == st.st_size:
        return _deleted_cache["records"]
    by_uuid = {}
    with open(DATA_FILE, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line:
                r = json.loads(line)
                by_uuid[r["uuid"]] = r
    recs = [r for r in by_uuid.values() if r.get("deleted")]
    recs.sort(key=lambda r: r.get("updated_at") or r["ts"], reverse=True)
    _deleted_cache.update(mtime=st.st_mtime_ns, size=st.st_size, records=recs)
    return recs


def restore_record(uid):
    r = next((x for x in load_deleted_records() if x["uuid"] == uid), None)
    if not r:
        raise ValueError("回收站里找不到这笔记录")
    nr = dict(r)
    nr["deleted"] = False
    nr["updated_at"] = now_str()
    append_record(nr)
    # 利息关联对称恢复：一起删的主/利息，恢复一个带回另一个；
    # 只删利息保留主的，恢复利息后主记录利息镜像补回
    for x in load_deleted_records():
        if x.get("interest_of") == uid or x["uuid"] == nr.get("interest_of"):
            append_record(dict(x, deleted=False, updated_at=now_str()))
    if nr.get("interest_of"):
        sync_main_for_interest(nr, load_records())
    # 与删除时对称：恢复报销收入，关联的待报销原支出变回已报销
    for x in reimburse_linked(load_records(), nr, status=1):
        ex = dict(x)
        ex["reimburse"] = 2
        ex["updated_at"] = now_str()
        append_record(ex)
    return nr


def purge_record(uid):
    """彻底删除一笔回收站记录：备份后从文件里移除该 uuid 的全部行。"""
    if not any(x["uuid"] == uid for x in load_deleted_records()):
        raise ValueError("回收站里找不到这笔记录")
    backup_data("purge")
    with _lock:
        with open(DATA_FILE, encoding="utf-8") as f:
            lines = f.readlines()
        kept = []
        for line in lines:
            s = line.strip()
            if s and json.loads(s).get("uuid") == uid:
                continue
            kept.append(line if line.endswith("\n") else line + "\n")
        tmp = DATA_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.writelines(kept)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, DATA_FILE)
        load_records(force=True)


def _hist_id(e, occ=0):
    import hashlib as _hl
    return _hl.sha1((_hist_key(e) + f"#{occ}").encode("utf-8")).hexdigest()[:16]


def history_entries(r):
    """一条记录的变更条目 [(hist_id, entry)]，按时间正序；同内容条目用序号区分。"""
    out, seen = [], {}
    for e in merge_history(r.get("history")):
        k = _hist_key(e)
        occ = seen.get(k, 0)
        seen[k] = occ + 1
        out.append((_hist_id(e, occ), e))
    return out


def _entity_for_field(field, value, rec):
    """字段旧值对应的实体 (kind, cat_kind, parent, name)，非实体字段返回 None。"""
    if value in (None, "", []):
        return None
    if field in ("account", "account2"):
        return ("account", "", "", value)
    if field in ("member", "merchant", "ledger"):
        return (field, "", "", value)
    if field in ("cat1", "cat2"):
        t = rec.get("type")
        kind = {"支出": "expense", "收入": "income", "转账": "transfer"}.get(t)
        if not kind:
            return None
        if field == "cat1":
            return ("category", kind + "1", "", value)
        return ("category", kind + "2", rec.get("cat1") or "", value)
    return None


def _entity_missing(ent, recs):
    """实体是否已不存在（被删除/改名后旧值指向空处）。
    账户在已删除名单里算不存在；类别以类别表+现存记录为准。"""
    kind, cat_kind, parent, name = ent
    if kind == "account" and name in DELETED_ACCOUNTS:
        return True
    if kind == "ledger":
        # 与迁移/账本下拉同口径：记录里实际有的账本算存在，
        # 否则手机 config 只有日常账本时，恢复账本旧值会被误判缺失而跳过、内容不变
        return name not in all_ledger_names(recs)
    for x in all_entities(recs, kind):
        if x["name"] != name:
            continue
        if kind == "category" and (x["cat_kind"] != cat_kind
                                   or (cat_kind.endswith("2")
                                       and x["parent"] != parent)):
            continue
        return False
    return True


def _hist_target(entry, mode="old"):
    """撤销/恢复的目标值：undo/old=修改前旧值，to_new=该条修改后的值，
    to_create 的合成条目 old 已是刚创建时的值。"""
    return entry.get("new") if mode == "to_new" else entry.get("old")


def plan_history_restore(items, mode="old"):
    """items: ["uuid|hist_id", ...]。返回 (计划, 缺失实体列表)。
    计划: [(record, entry)]；缺失: [(kind,cat_kind,parent,name)] 去重。
    mode: old/undo 撤销到旧值（批量/最新条）；to_new 恢复到该条的新值（旧条）；
    to_create 恢复到刚创建时的值（展开为各字段合成条目）。
    恢复目标实体已不存在时不直接恢复，先让用户创建或选现有目标。"""
    recs = load_records()
    by_uuid = dict(_state.get("by_uuid", {}))
    plan, missing = [], []
    for it in items or []:
        uid, _, hid = str(it).partition("|")
        r = by_uuid.get(uid)
        if not r:
            continue
        entry = next((e for i, e in history_entries(r) if i == hid), None)
        if not entry:
            continue
        if entry.get("event") == "create":
            if mode != "to_create":
                continue
            # 刚创建时的值：各字段最早一次变更的旧值，未变更字段保持当前
            _initial = {}
            for _hid2, _e2 in history_entries(r):
                _f2 = _e2.get("field")
                if _e2.get("event") == "create" or _f2 in _initial:
                    continue
                _initial[_f2] = _e2.get("old")
            _synth = [{"at": entry.get("at"), "field": _f2,
                       "old": _v2, "new": r.get(_f2)}
                      for _f2, _v2 in _initial.items()
                      if r.get(_f2) != _v2]
            if not _synth:
                continue
            for entry in _synth:
                plan.append((r, entry))
                probe = dict(r)
                for _r, _e in plan:
                    if _r["uuid"] == uid and _e.get("field") in ("type", "cat1"):
                        probe[_e["field"]] = _hist_target(_e, mode)
                vals = (_hist_target(entry, mode)
                        if entry.get("field") == "tags"
                        else [_hist_target(entry, mode)])
                for v in (vals or []):
                    ent = _entity_for_field(
                        "tag" if entry.get("field") == "tags" else entry.get("field"),
                        v, probe)
                    if entry.get("field") == "tags" and v:
                        ent = ("tag", "", "", v)
                    if ent and _entity_missing(ent, recs) and ent not in missing:
                        missing.append(ent)
            continue
        plan.append((r, entry))
        # 以恢复后的类型/大类判断类别实体
        probe = dict(r)
        for _r, _e in plan:
            if _r["uuid"] == uid and _e.get("field") in ("type", "cat1"):
                probe[_e["field"]] = _hist_target(_e, mode)
        _tgt = _hist_target(entry, mode)
        vals = _tgt if entry.get("field") == "tags" else [_tgt]
        for v in (vals or []):
            ent = _entity_for_field(
                "tag" if entry.get("field") == "tags" else entry.get("field"),
                v, probe)
            if entry.get("field") == "tags" and v:
                ent = ("tag", "", "", v)
            if ent and _entity_missing(ent, recs) and ent not in missing:
                missing.append(ent)
    return plan, missing


def apply_history_restore(items, resolutions=None, mode="old"):
    """按计划撤销/恢复。resolutions: {(kind,cat_kind,parent,name): ("create",)
    / ("use", 目标entity dict) / ("skip",)}。
    返回 (恢复条目数, 改动记录数, 跳过条目数)。恢复本身也记入 history，可再撤销。"""
    resolutions = resolutions or {}
    plan, missing = plan_history_restore(items, mode)
    # 先处理缺失实体：创建或记下替代目标
    subst = {}
    for ent in missing:
        res = resolutions.get(ent) or ("skip",)
        kind, cat_kind, parent, name = ent
        if res[0] == "create":
            try:
                if kind == "category" and cat_kind.endswith("2") and parent:
                    # 小类所属大类也不存在时先建大类（转账大类固定除外）
                    pk = cat_kind[:-1] + "1"
                    if pk != "transfer1" and _entity_missing(
                            ("category", pk, "", parent), load_records()):
                        add_entity(load_records(), "category", parent,
                                   cat_kind=pk)
                add_entity(load_records(), kind, name,
                           group=acct_group(name) if kind == "account" else "",
                           cat_kind=cat_kind, parent=parent)
            except ValueError:
                pass  # 已存在等情况忽略，下面再校验
            if _entity_missing(ent, load_records()):
                subst[ent] = None  # 创建失败（如转账大类）则跳过该条
        elif res[0] == "use":
            subst[ent] = res[1]
        else:
            subst[ent] = None
    # 同一记录多条：按时间倒序应用，最终落到最早的旧值
    plan.sort(key=lambda x: str(x[1].get("at") or ""), reverse=True)
    by_rec, applied, skipped = {}, 0, 0
    for r, entry in plan:
        nr = by_rec.setdefault(r["uuid"], dict(r))
        field, old = entry.get("field"), _hist_target(entry, mode)
        probe = dict(nr)
        vals = old if field == "tags" else [old]
        new_vals, ok = [], True
        for v in (vals or []):
            ent = (("tag", "", "", v) if field == "tags" and v
                   else _entity_for_field(field, v, probe))
            if ent and ent in subst:
                if subst[ent] is None:
                    ok = False
                    break
                tgt = subst[ent]
                if field == "cat2" and tgt.get("parent"):
                    nr["cat1"] = tgt["parent"]
                v = tgt["name"]
            new_vals.append(v)
        if not ok:
            skipped += 1
            continue
        nr[field] = new_vals if field == "tags" else (new_vals[0] if new_vals else old)
        applied += 1
    changed = 0
    for uid, nr in by_rec.items():
        orig = _state.get("by_uuid", {}).get(uid) or {}
        if any(orig.get(f) != nr.get(f) for f in HISTORY_FIELDS):
            nr["updated_at"] = now_str()
            append_record(nr)
            changed += 1
    return applied, changed, skipped


EXPORT_HEADERS = ["日期", "账本", "类型", "大类", "小类", "金额", "利息", "账户", "账户2",
                  "商家", "标签", "备注", "使用人", "报销", "退款原支出", "利息关联主记录",
                  "关联本金", "记录ID"]


def record_to_row(r, by_uuid=None):
    _rf = ""
    _iof = ""
    if r.get("interest_of"):
        _o = by_uuid.get(r["interest_of"]) if by_uuid else None
        # 带主记录 ID：导出后人工可按 ID 对清哪笔利息挂哪笔本金
        _iof = (f"{_o['ts'][:10]} {effective_type(_o)} ¥{money(_o['amount'])}"
                f"（{r['interest_of']}）"
                if _o else f"原借贷记录已迁移/删除（{r['interest_of']}）")
    _pof = ""
    if r.get("principal_of"):
        _po = by_uuid.get(r["principal_of"]) if by_uuid else None
        _pof = (f"{_po['ts'][:10]} {effective_type(_po)} ¥{money(_po['amount'])}"
                f"（{r['principal_of']}）"
                if _po else f"原借贷本金已迁移/删除（{r['principal_of']}）")
    if r.get("refund_of") and by_uuid:
        _o = by_uuid.get(r["refund_of"])
        if _o:
            _rf = f"{_o['ts'][:10]} {cat_label(_o)} ¥{money(_o['amount'])}"
    return [r["ts"], r["ledger"], effective_type(r), r.get("cat1", ""), r.get("cat2", ""),
            fnum(r["amount"]),
            fnum(r["interest"]) if r.get("interest") is not None else "",
            r.get("account", ""), r.get("account2") or "", r.get("merchant", ""),
            " ".join(r.get("tags") or ""),
            r.get("note", ""), r.get("member", ""),
            reimburse_label(r), _rf, _iof, _pof, r.get("uuid", "")]


# ---------------- 页面 ----------------

CSS = """
:root { --bg: #f5f6f8; --card: #fff; --ink: #1f2937; --muted: #6b7280; --line: #e8eaed;
        --blue: #2563eb; --blue-dark: #1d4ed8; --primary: #f97316; --primary-dark: #ea580c;
        --grad: linear-gradient(135deg, #ff7a1a, #ff5722);
        --green: #15803d; --red: #b91c1c; --orange: #f97316;
        --amber: #b45309; --shadow-glow: rgba(249,115,22,.35); --tab-active-bg: rgba(249,115,22,.10);
        --radius: 20px; --shadow: 0 1px 2px rgba(16,24,40,.06), 0 2px 8px rgba(16,24,40,.05); }
* { box-sizing: border-box; }
body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "Microsoft YaHei", "PingFang SC", sans-serif;
       margin: 0; padding: 0 16px 104px; color: var(--ink); background: var(--bg); font-size: 16px; line-height: 1.5; }
h1 { font-size: 22px; margin: 20px auto 10px; max-width: 960px; letter-spacing: .02em; }
h2 { font-size: 17px; margin: 22px 0 10px; color: var(--ink); }
h3 { font-size: 15px; margin: 0 0 10px; color: var(--ink); }
/* 顶部栏：标题 + 账本 */
.topbar { display: flex; align-items: baseline; justify-content: space-between; gap: 12px;
      max-width: 960px; margin: 18px auto 4px; }
.topbar .tb-title { font-size: 22px; font-weight: 700; letter-spacing: .02em; }
.topbar .tb-ledger { color: var(--muted); font-size: 14px; white-space: nowrap; }
/* 底部 Tab：账户 / 计划 / 中央 + / 报表 / 我的 */
.tabbar { position: fixed; left: 0; right: 0; bottom: 0; z-index: 40;
      background: var(--card); backdrop-filter: blur(8px);
      border-top: 1px solid var(--line); box-shadow: 0 -2px 12px rgba(16,24,40,.06); }
.tabbar-in { max-width: 640px; margin: 0 auto; display: flex; align-items: flex-end;
      padding: 6px 8px calc(8px + env(safe-area-inset-bottom)); }
.tab { flex: 1; text-align: center; text-decoration: none; color: var(--muted);
      font-size: 12px; padding: 4px 0 2px; }
.tab svg { display: block; width: 26px; height: 26px; margin: 0 auto 2px; }
.tab.cur { color: var(--primary-dark); font-weight: 700; }
.tab-add { flex: 1; text-align: center; text-decoration: none; }
.tab-add .plus { display: inline-flex; align-items: center; justify-content: center;
      width: 56px; height: 56px; margin-top: -22px; border-radius: 50%;
      background: var(--grad); color: #fff; font-size: 32px; font-weight: 400; line-height: 1;
      box-shadow: 0 4px 14px var(--shadow-glow, rgba(255,87,34,.45)); }
.tab-add.cur .plus { box-shadow: 0 4px 18px var(--shadow-glow, rgba(255,87,34,.6)); }
/* 橙色渐变大卡：本月支出、账户净资产 */
.hero { background: var(--grad); color: #fff; border: none; border-radius: var(--radius);
       padding: 20px 22px; margin: 14px 0; box-shadow: 0 4px 16px var(--shadow-glow, rgba(255,87,34,.28)); }
.hero .k { font-size: 14px; color: rgba(255,255,255,.85); }
.hero .big { font-size: 44px; font-weight: 700; line-height: 1.15; font-variant-numeric: tabular-nums; }
.hero .sub { font-size: 14px; color: rgba(255,255,255,.9); margin-top: 6px; }
.hero .sub b { color: #fff; font-variant-numeric: tabular-nums; }
.hero .note { font-size: 13px; color: rgba(255,255,255,.75); margin-top: 6px; }
/* 快捷入口：速记/明细/日历/周期账/全部 */
.quick { display: flex; gap: 10px; margin: 12px 0; }
.quick a { flex: 1; background: var(--card); border: 1px solid var(--line); border-radius: var(--radius);
      padding: 13px 6px; text-align: center; text-decoration: none; color: var(--ink);
      font-size: 14px; font-weight: 600; box-shadow: var(--shadow); }
.quick a:hover { border-color: var(--primary); color: var(--primary-dark); }
/* 账户分组卡：组卡片 + 可折叠 */
.acct-group-card { background: var(--card); border: 1px solid var(--line); border-radius: var(--radius);
       box-shadow: var(--shadow); margin: 14px 0; overflow: hidden; }
.acct-group-head { display: flex; gap: 10px; align-items: center; padding: 15px 16px;
       cursor: pointer; list-style: none; font-weight: 700; font-size: 16px; }
.acct-group-head::-webkit-details-marker { display: none; }
.acct-group-head .cnt { color: var(--muted); font-weight: 400; font-size: 14px; }
.acct-group-head .tot { margin-left: auto; font-variant-numeric: tabular-nums; color: var(--muted); font-weight: 600; font-size: 14px; }
.acct-group-head .chev { color: var(--muted); font-size: 14px; transition: transform .15s; }
details[open] .acct-group-head .chev { transform: rotate(180deg); }
.acct-group-card .acct-row { border: none; border-radius: 0; box-shadow: none; margin: 0;
       border-top: 1px solid #f0f1f3; padding: 13px 16px; }
/* 支出趋势柱状图（纯 CSS） */
.trend { display: flex; align-items: flex-end; gap: 6px; height: 140px;
       background: var(--card); border: 1px solid var(--line); border-radius: var(--radius);
       padding: 16px 14px 10px; box-shadow: var(--shadow); margin: 14px 0; }
.trend .col { flex: 1; display: flex; flex-direction: column; align-items: center;
       justify-content: flex-end; height: 100%; min-width: 0; }
.trend .bar { width: 100%; max-width: 30px; background: var(--primary); border-radius: 6px 6px 0 0; min-height: 2px; }
.trend .lbl { font-size: 11px; color: var(--muted); margin-top: 6px; white-space: nowrap; }
table { border-collapse: separate; border-spacing: 0; width: 100%; background: var(--card);
        font-size: 15px; border: 1px solid var(--line); border-radius: var(--radius); overflow: hidden;
        box-shadow: var(--shadow); }
th, td { border-bottom: 1px solid var(--line); padding: 10px 12px; text-align: left; vertical-align: top; }
tr:last-child th, tr:last-child td { border-bottom: none; }
th { background: var(--bg); color: var(--muted); font-weight: 600; font-size: 13px; }
tbody tr:hover td { background: var(--bg); }
td.num, th.num { text-align: right; white-space: nowrap; font-variant-numeric: tabular-nums; }
tr.exp td.num { color: var(--ink); font-weight: 600; }
tr.inc td.num { color: var(--orange); font-weight: 600; }
.sum { background: var(--card); border: 1px solid var(--line); border-radius: var(--radius);
       padding: 14px 16px; margin: 12px 0; font-size: 16px; box-shadow: var(--shadow); }
.sum b { font-size: 19px; font-variant-numeric: tabular-nums; }
form.inline { display: inline; }
input, select, textarea { font-size: 16px; padding: 11px 12px; margin: 4px 0; width: 100%;
       border: 1px solid var(--line); border-radius: 10px; background: var(--card); color: var(--ink); }
input:focus, select:focus, textarea:focus { outline: none; border-color: var(--primary);
       box-shadow: 0 0 0 3px var(--tab-active-bg); }
input[type="checkbox"] { width:20px; height:20px; padding:0; margin:0; flex:none; vertical-align:middle; accent-color: var(--primary); }
label { display: block; margin-top: 12px; font-weight: 600; font-size: 14px; color: var(--ink); }
button, .btn { background: var(--primary); color: #fff; border: none; padding: 11px 20px;
               font-size: 16px; border-radius: 10px; cursor: pointer; text-decoration: none;
               display: inline-block; font-weight: 600; }
button:hover, .btn:hover { background: var(--primary-dark); }
button.danger { background: var(--red); }
a.small { font-size: 14px; color: var(--blue); text-decoration: none; }
a.small:hover { text-decoration: underline; }
.muted { color: var(--muted); font-size: 14px; }
.row { display: flex; gap: 12px; flex-wrap: wrap; align-items: end; }
.row > div { flex: 1; min-width: 150px; }
/* 记一笔：卡片 + 分组（白卡、圆角、金额大字） */
.card { background: var(--card); border: 1px solid var(--line); border-radius: var(--radius);
        padding: 18px; margin: 14px 0; box-shadow: var(--shadow); }
.card h3 { display: flex; align-items: center; gap: 8px; }
.card h3::before { content: ""; width: 8px; height: 8px; border-radius: 50%; background: var(--primary); display: inline-block; }
.grid2 { display: grid; grid-template-columns: 1fr 1fr; gap: 0 16px; }
.grid2 .full { grid-column: 1 / -1; }
.amount-field input { font-size: 40px; font-weight: 700; padding: 12px 14px; color: var(--ink); }
.amount-field input::placeholder { color: #9ca3af; font-weight: 400; }
.amount-wrap { display: flex; align-items: center; gap: 6px; }
.amount-wrap .yen { font-size: 34px; font-weight: 700; color: var(--primary); }
.amount-wrap input { flex: 1; }
.type-row { display: flex; gap: 8px; flex-wrap: wrap; margin-top: 6px; }
.type-row label { margin: 0; font-weight: 500; }
.check-row { display: flex; align-items: center; gap: 8px; margin-top: 14px; font-weight: 500; }
.check-row input { width: auto; margin: 0; }
.form-actions { position: static; z-index:auto; background: var(--card); border: 1px solid var(--line);
       border-radius: var(--radius); padding: 12px 16px; box-shadow: var(--shadow); margin: 16px 0 24px; }
.form-actions button { width: 100%; padding: 13px; font-size: 17px; }
.hist-more summary{cursor:pointer;color:var(--primary);padding:10px 0;font-size:14px}
.detail-actions-spacer{display:none}
/* 详情底部按钮：横向胶囊等分不换行（编辑原无 btn-sm 大内边距挤压其余按钮致竖椭圆） */
.detail-actions{display:flex;gap:6px;padding:10px}
.detail-actions .btn{flex:1 1 0;min-width:0;padding:8px 2px;min-height:40px;font-size:14px;
  white-space:nowrap;display:inline-flex;align-items:center;justify-content:center;line-height:1.2;text-align:center}
@media (max-width:599px) and (orientation:portrait){
  .detail-actions{position:fixed;left:12px;right:12px;bottom:calc(72px + env(safe-area-inset-bottom));z-index:50;margin:0}
  .detail-actions-spacer{display:block;height:64px}
}
/* 统计：摘要卡 + 条形（月卡：月份 + 流入/流出 + 余额） */
.month-card { background: var(--card); border: 1px solid var(--line); border-radius: var(--radius);
       padding: 16px 18px; box-shadow: var(--shadow); margin: 14px 0;
       display: flex; gap: 16px; align-items: center; flex-wrap: wrap; }
.month-card .m { font-size: 20px; font-weight: 700; line-height: 1.2; }
.month-card .m small { display: block; font-size: 13px; color: var(--muted); font-weight: 400; }
.month-card .flow { flex: 1; min-width: 160px; color: var(--muted); font-size: 14px; }
.month-card .flow b { color: var(--ink); font-variant-numeric: tabular-nums; }
.month-card .bal { text-align: right; }
.month-card .bal .v { font-size: 24px; font-weight: 700; font-variant-numeric: tabular-nums; }
.month-card .bal .k { font-size: 13px; color: var(--muted); }
.stat-cards { display: grid; grid-template-columns: repeat(3, 1fr); gap: 12px; margin: 14px 0; }
.stat-card { background: var(--card); border: 1px solid var(--line); border-radius: var(--radius);
       padding: 14px 16px; box-shadow: var(--shadow); }
.stat-card .k { font-size: 13px; color: var(--muted); }
.stat-card .v { font-size: 22px; font-weight: 700; margin-top: 4px; font-variant-numeric: tabular-nums; }
.stat-card .v.exp { color: var(--ink); } .stat-card .v.inc { color: var(--orange); }
.bar-wrap { height: 8px; background: var(--line); border-radius: 999px; overflow: hidden; margin-top: 6px; }
.bar { height: 100%; background: var(--primary); border-radius: 999px; }
.bar.exp { background: #fb923c; } .bar.inc { background: #4ade80; }
.cat-dot { display: inline-block; width: 10px; height: 10px; border-radius: 50%; margin-right: 7px; vertical-align: 1px; }
.cat-row td:first-child { font-weight: 500; }
.cat-group { border: 1px solid var(--line); border-radius: 12px; margin: 6px 0; overflow: hidden; }
.cat-group-summary { display: flex; justify-content: space-between; align-items: center;
  padding: 10px 14px; cursor: pointer; list-style: none; background: var(--card,#fff); }
.cat-group-summary::-webkit-details-marker { display: none; }
.cat-group-summary::after { content: '›'; font-size: 16px; color: var(--muted); margin-left: 8px;
  transition: transform .15s; }
.cat-group[open] .cat-group-summary::after { transform: rotate(90deg); }
.cat-group-summary > span:first-child { display: flex; align-items: center; font-weight: 600; }
.cat-group-amt { text-align: right; font-weight: 600; }
.cat-group-pc { margin-left: 8px; font-size: 12px; font-weight: 400; }
.cat-group .cat-sub td { font-weight: 400; font-size: 14px; }
.pill { display: inline-block; background: var(--tab-active-bg); color: var(--primary-dark); border-radius: 999px;
        padding: 2px 9px; font-size: 13px; font-weight: 600; }
.tag-pill { display: inline-block; background: rgba(120,130,145,.16); color: var(--muted); border-radius: 999px;
        padding: 1px 8px; font-size: 12px; font-weight: 500; margin-right: 4px; }
/* 分类 chips：横排多行点选 */
.chips { display: flex; gap: 8px; flex-wrap: wrap; margin: 8px 0 2px; }
.chip { padding: 7px 13px; border: 1px solid var(--line); border-radius: 999px; background: var(--card);
        font-size: 14px; cursor: pointer; color: var(--ink); }
.chip:hover { border-color: var(--primary); color: var(--primary-dark); }
.chip.on { background: var(--primary); border-color: var(--primary); color: #fff; font-weight: 600; }
/* 新增附件：不常显，点附件胶囊才露出圆形添加按钮 */
.attach-add-wrap{display:flex;align-items:center;gap:14px;padding:6px 2px}
.attach-add-btn{width:56px;height:56px;flex:none;border-radius:50%;margin:0;cursor:pointer;
  border:1.5px dashed var(--primary);background:var(--card);color:var(--primary);
  display:flex;align-items:center;justify-content:center;font-size:30px;font-weight:400;line-height:1}
.attach-add-btn:active{background:var(--tab-active-bg)}
.attach-sel-list{color:var(--muted);font-size:13.5px;word-break:break-all}
.acct-group { margin-top: 10px; }
.acct-group-name { font-size: 13px; color: var(--muted); font-weight: 600; margin: 2px 0; }
.cat-top-grid { display: grid; gap: 6px; margin-top: 10px; }
.cat-grp-tab { min-height: 36px; height: 36px; padding: 7px 2px; border: 1px solid var(--line); border-radius: 999px; background: var(--card, #fff); font-size: 13.5px; line-height: 1.2; color: var(--ink); cursor: pointer; text-align: center; white-space: nowrap; overflow: hidden; display: flex; align-items: center; justify-content: center; }
.cat-grp-tab.on { background: var(--primary); border-color: var(--primary); color: #fff; font-weight: 600; }
.cat-sub-title { color: var(--muted); font-size: 13px; margin: 10px 0 2px; border-top: 1px solid var(--line); padding-top: 8px; }
.cat-sub-box { min-height: 44px; align-content: flex-start; }
.cat-sub-box .chip { min-height: 36px; height: 36px; padding: 7px 13px; font-size: 13.5px; line-height: 1.2; align-self: flex-start; }
/* 可搜索下拉（商家、账户）：输入过滤，点选填入，也能自由输入新值 */
.combo { position: relative; }
.combo-list { position: absolute; left: 0; right: 0; top: 100%; z-index: 30; background: var(--card); color: var(--ink);
       border: 1px solid var(--line); border-radius: 10px; box-shadow: var(--shadow);
       max-height: 248px; overflow-y: auto; display: none; margin-top: 4px; }
.combo-item { padding: 11px 12px; font-size: 15px; cursor: pointer; border-bottom: 1px solid var(--line); }
.combo-item:last-child { border-bottom: none; }
.combo-item:hover, .combo-item.sel { background: var(--tab-active-bg); }
.combo-item .cnt { float: right; color: var(--muted); font-size: 12px; padding-top: 2px; }
/* 账户页：分组卡片列表 */
.acct-row { display: flex; gap: 12px; align-items: center; background: var(--card);
       border: 1px solid var(--line); border-radius: var(--radius); padding: 13px 15px;
       margin: 9px 0; box-shadow: var(--shadow); text-decoration: none; color: var(--ink); }
/* 悬停只变底色：分组卡里行只有上边框，改边框色会变成一条主题色横线（2026-12-23 用户截图） */
.acct-row:hover { background: rgba(120,130,145,.08); }
.acct-row .dot { width: 38px; height: 38px; border-radius: 50%; flex: none; display: flex;
       align-items: center; justify-content: center; color: #fff; font-size: 15px; font-weight: 700; }
.acct-row .mid { flex: 1; min-width: 0; }
.acct-row .nm { font-weight: 600; font-size: 15px; }
.acct-row .sub { color: var(--muted); font-size: 13px; margin-top: 2px; }
.acct-row .amt { text-align: right; flex: none; font-variant-numeric: tabular-nums; }
.acct-row .amt .v { font-size: 16px; font-weight: 700; }
.acct-row.hidden-acct { opacity: .62; }
.pill-grey { display: inline-block; background: rgba(120,130,145,.16); color: var(--muted); border-radius: 999px;
        padding: 2px 9px; font-size: 12px; font-weight: 600; }
/* 设置页：账户隐藏开关行 */
.set-row { display: flex; gap: 12px; align-items: center; background: var(--card);
       border: 1px solid var(--line); border-radius: var(--radius); padding: 12px 15px;
       margin: 9px 0; box-shadow: var(--shadow); }
.set-row .nm { flex: 1; min-width: 0; font-weight: 600; font-size: 15px; }
.set-row .sub { color: var(--muted); font-size: 13px; font-weight: 400; }
.set-row input[type="checkbox"] { width: 22px; height: 22px; margin: 0; flex: none; accent-color: var(--primary); }
/* 明细卡片列表：手机上代替表格的流水行 */
.rec-cards { display: none; }
.rec-card { display: flex; gap: 12px; background: var(--card); border: 1px solid var(--line);
       border-radius: var(--radius); padding: 12px 14px; margin: 10px 0; box-shadow: var(--shadow); }
.rec-card .dot { width: 40px; height: 40px; border-radius: 50%; flex: none; display: flex;
       align-items: center; justify-content: center; color: #fff; font-size: 16px; font-weight: 700; }
.rec-card .mid { flex: 1; min-width: 0; }
.rec-card .cat { font-weight: 600; font-size: 15px; }
.rec-card .sub { color: var(--muted); font-size: 13px; margin-top: 2px; word-break: break-all; }
.rec-card .amt { text-align: right; flex: none; }
.rec-card .amt .v { font-size: 17px; font-weight: 700; font-variant-numeric: tabular-nums; }
.rec-card .amt .v.exp { color: var(--ink); }
.rec-card .amt .v.inc { color: var(--orange); }
.rec-card .amt .d { color: var(--muted); font-size: 12px; margin-top: 2px; white-space: nowrap; }
.rec-card .ops { font-size: 13px; margin-top: 4px; }
.rec-card .ops a { margin-right: 10px; }
@media (max-width: 640px) {
  body { padding: 0 12px 96px; font-size: 15px; }
  .topbar .tb-title { font-size: 20px; }
  .topbar .tb-ledger { font-size: 13px; }
  .hero .big { font-size: 38px; }
  .grid2 { grid-template-columns: 1fr; }
  .stat-cards { grid-template-columns: 1fr; }
  .hide-m { display: none; }
  .month-card .bal { text-align: left; }
  .rec-table { display: none; }
  .rec-cards { display: block; }
}

/* 原生感：大触控区、无点击高亮、折叠标题像列表行 */
* { -webkit-tap-highlight-color: transparent; }
input, select, button { min-height: 48px; font-size: 16px; border-radius: 12px; }
.chip { padding: 10px 16px; font-size: 15px; }
details.card summary, details summary { padding: 6px 2px; font-size: 16px; font-weight: 600; cursor: pointer; list-style: none; }
details.card summary::-webkit-details-marker { display: none; }
.card { border-radius: 16px; }

.cat-grid { display:grid; grid-template-columns:repeat(4,1fr); gap:14px 8px; margin:10px 0; }
.cat-cell { background:none; border:none; text-align:center; cursor:pointer; padding:4px 0; }
.cat-cell .ic { width:52px; height:52px; margin:0 auto 6px; border-radius:50%; background:rgba(120,130,145,.16); color:var(--muted);
  display:flex; align-items:center; justify-content:center; font-size:20px; font-weight:700; }
.cat-cell.on .ic { background:#2e9e8b; color:#fff; }
.cat-cell .lb { font-size:14px; color:var(--ink); }

.card{padding:12px 14px;margin:10px 0}
label{margin-top:8px}
input,select{min-height:42px;padding:8px 10px}
.amount-field input{font-size:32px;padding:6px 10px}

/* 紧凑记一笔 */
.card h3{display:none}
.grid2{gap:0 10px}
label{font-size:13px;color:var(--muted)}
.chip{padding:7px 12px;font-size:14px}

.type-tabs{display:flex;justify-content:space-around;padding:4px 0 8px}
.type-tab{background:none;border:none;font-size:16px;padding:6px 4px;color:var(--muted);cursor:pointer}
.type-tab.on{color:var(--ink);font-weight:700;border-bottom:3px solid var(--primary)}

.combo-list{position:fixed;left:0;right:0;bottom:0;top:auto;max-height:55vh;border-radius:16px 16px 0 0;z-index:99;padding:8px 12px calc(12px + env(safe-area-inset-bottom));box-shadow:0 -4px 24px rgba(0,0,0,.18)}
.combo-item{padding:14px 10px;font-size:16px}
.cat-cell{border:1.5px solid var(--line);background:var(--card);color:var(--ink);border-radius:999px}
.cat-cell.on{background:var(--primary);color:#fff;border-color:var(--primary)}
#catPickBtn{background:var(--primary);color:#fff;border-color:var(--primary)}
.sheet{position:fixed;inset:0;background:rgba(0,0,0,.4);z-index:50}.sheet-box{position:absolute;left:0;right:0;bottom:0;background:var(--card);color:var(--ink);border-radius:16px 16px 0 0;max-height:70vh;overflow:auto;padding:12px}.sheet-head{display:flex;align-items:center;gap:8px;min-height:40px;margin-bottom:6px}.sheet-head b{font-size:15px;white-space:nowrap}.sheet-head input{flex:1;height:34px;min-height:0;padding:5px 10px;font-size:14px}.sheet-head .btn{padding:5px 12px;min-height:32px;font-size:13px;line-height:1.3;white-space:nowrap}
/* 日期弹层：一屏放下，确定/取消底部常驻，任何高度都看得见 */
.ts-box{max-height:94dvh;display:flex;flex-direction:column;overflow:hidden;padding:10px 14px 0}
.ts-box .sheet-head{min-height:30px;margin-bottom:2px}
.ts-scroll{overflow-y:auto;min-height:0;padding:0 2px}
.ts-foot{position:sticky;bottom:0;display:flex;gap:10px;margin:8px -14px 0;padding:10px 14px calc(10px + env(safe-area-inset-bottom));background:var(--card);border-top:1px solid var(--line)}
.ts-foot .btn{min-height:44px;font-size:15px}
#tsSheet .chip{min-height:32px;padding:5px 12px;font-size:13.5px}
.ts-day{height:34px!important;font-size:14.5px!important}
/* 时分滚轮：两列上下滑、吸附居中、选中行主题色高亮、上下渐隐 */
.ts-wheels{display:flex;align-items:center;justify-content:center;gap:4px;margin:4px 0 2px}
.ts-wheel-wrap{position:relative;width:88px}
.ts-wheel{height:96px;overflow-y:auto;scroll-snap-type:y mandatory;scrollbar-width:none;-webkit-overflow-scrolling:touch;overscroll-behavior:contain;cursor:grab;-webkit-mask-image:linear-gradient(transparent,#000 32%,#000 68%,transparent);mask-image:linear-gradient(transparent,#000 32%,#000 68%,transparent)}
.ts-wheel::-webkit-scrollbar{display:none}
.ts-wheel:active{cursor:grabbing}
.ts-wheel-list{padding:32px 0}
.ts-wheel-item{height:32px;line-height:32px;text-align:center;font-size:16.5px;color:var(--muted);scroll-snap-align:center;cursor:pointer;user-select:none;-webkit-user-select:none}
.ts-wheel-item.on{color:var(--primary);font-weight:700;font-size:19px}
.ts-wheel-band{position:absolute;left:2px;right:2px;top:32px;height:32px;border-top:1px solid var(--line);border-bottom:1px solid var(--line);background:var(--tab-active-bg,rgba(128,128,128,.08));border-radius:8px;pointer-events:none}
@media (max-height:700px){
  .ts-day{height:29px!important;font-size:13.5px!important}
  .ts-wheel{height:84px}
  .ts-wheel-list{padding:28px 0}
  .ts-wheel-item{height:28px;line-height:28px;font-size:15px}
  .ts-wheel-item.on{font-size:17px}
  .ts-wheel-band{top:28px;height:28px}
  #tsSheet .chip{min-height:28px;padding:3px 10px;font-size:13px}
  .ts-foot .btn{min-height:40px}
  .ts-box .sheet-head{min-height:26px}
}
#merchantChips .chip,#tagsChips .chip{border:1.5px solid var(--line);background:var(--card);color:var(--ink);border-radius:999px}#merchantChips .chip.on,#tagsChips .chip.on{background:var(--primary);color:#fff}
.field-tab[data-f="→"]{border:none;background:none}

/* ===== 主题配色（设置页切换，localStorage 记住） ===== */
html[data-theme="green"]{--primary:#16a34a;--primary-dark:#15803d;--orange:#16a34a;
  --grad:linear-gradient(135deg,#22c55e,#0d9488);--bg:#f2f7f3;--shadow-glow:rgba(22,163,74,.45);--tab-active-bg:rgba(22,163,74,.1)}
html[data-theme="soft-green"]{--primary:#55765c;--primary-dark:#43654a;--orange:#55765c;
  --grad:linear-gradient(135deg,#55765c,#4a694f);--bg:#f2f7f3;--shadow-glow:rgba(85,118,92,.25);--tab-active-bg:rgba(85,118,92,.1)}
html[data-theme="blue"]{--primary:#2563eb;--primary-dark:#1d4ed8;--orange:#2563eb;
  --grad:linear-gradient(135deg,#3b82f6,#1e40af);--bg:#f2f5fb;--shadow-glow:rgba(37,99,235,.45);--tab-active-bg:rgba(37,99,235,.1)}
html[data-theme="soft-blue"]{--primary:#52749b;--primary-dark:#3e6085;--orange:#52749b;
  --grad:linear-gradient(135deg,#52749b,#45688f);--bg:#f2f6fa;--shadow-glow:rgba(82,116,155,.25);--tab-active-bg:rgba(82,116,155,.1)}
html[data-theme="soft-red"]{--primary:#a45760;--primary-dark:#87434b;--orange:#a45760;
  --grad:linear-gradient(135deg,#a45760,#91464f);--bg:#fbf3f4;--shadow-glow:rgba(164,87,96,.25);--tab-active-bg:rgba(164,87,96,.1)}
html[data-theme="purple"]{--primary:#7c3aed;--primary-dark:#6d28d9;--orange:#7c3aed;
  --grad:linear-gradient(135deg,#a855f7,#6d28d9);--bg:#f6f3fc;--shadow-glow:rgba(124,58,237,.45);--tab-active-bg:rgba(124,58,237,.1)}
html[data-theme="morandi"]{--primary:#8b9a8f;--primary-dark:#6e7d73;--orange:#a68b7a;
  --grad:linear-gradient(135deg,#b8c5bc,#8b9a8f);--bg:#f5f2ef;--card:#faf8f6;--ink:#4a4a4a;
  --muted:#8a8a8a;--line:#e5e0db;--shadow:0 1px 3px rgba(120,110,100,.08),0 2px 8px rgba(120,110,100,.06);
  --shadow-glow:rgba(139,154,143,.35);--tab-active-bg:rgba(139,154,143,.12)}
/* 明暗独立于主题色：深色只换黑白底，不改主题色（选什么颜色深色下还是什么颜色） */
html[data-mode="dark"]{--bg:#111418;--card:#1c2128;--ink:#e5e7eb;
  --muted:#9ca3af;--line:#2b323c;--shadow:0 1px 2px rgba(0,0,0,.4),0 2px 8px rgba(0,0,0,.35)}
html[data-mode="dark"] input,html[data-mode="dark"] select,html[data-mode="dark"] textarea,
html[data-mode="dark"] .chip,html[data-mode="dark"] .cat-cell,html[data-mode="dark"] .sheet-box,
html[data-mode="dark"] .combo-list,html[data-mode="dark"] .tabbar{background:var(--card);color:var(--ink)}
html[data-mode="dark"] .chip.on,html[data-mode="dark"] .cat-cell.on{background:var(--primary);color:#fff}
html[data-mode="dark"] th{background:#232a33}
html[data-mode="dark"] .acct-group-card .acct-row,html[data-mode="dark"] th,html[data-mode="dark"] td{border-color:var(--line)}
/* ===== 胶囊比例与间距（记一笔一屏不空不挤） ===== */
body{padding:0 14px 104px}
.card{padding:16px;margin:12px 0;border-radius:18px}
.chips{gap:9px;margin:10px 0 4px}
.chip,.cat-cell{min-height:40px;padding:8px 15px;font-size:14.5px;line-height:1.3;border-radius:999px;
  display:inline-flex;align-items:center;justify-content:center}
#fieldTabs{gap:8px;margin:12px 2px 2px}
.note-inline{margin:2px 2px 10px}
.note-inline input{border-color:transparent;background:rgba(120,130,145,.08);padding:10px 14px;font-size:15px}
.note-inline input:focus{background:var(--card);border-color:var(--primary)}
.field-tab{font-size:13.5px!important;padding:7px 13px!important;min-height:36px}
.field-tab.on{background:var(--primary);border-color:var(--primary);color:#fff;font-weight:600}
.field-tab[data-f="→"]{border:none;background:none;min-height:36px;padding:7px 2px!important;color:var(--muted);font-weight:700}
.type-tabs{background:rgba(120,130,145,.13);border-radius:999px;padding:4px;gap:4px}
.type-tab{flex:1;border-radius:999px;padding:8px 4px;font-size:15.5px;border-bottom:none!important;min-height:40px}
.type-tab.on{background:var(--card);color:var(--primary-dark);font-weight:700;box-shadow:0 1px 5px rgba(16,24,40,.14)}
#catPickBtn{min-height:46px;padding:9px 18px;font-size:15px;font-weight:700}
.amount-field input{font-size:34px}
.abadge{display:inline-flex;align-items:center;justify-content:center;width:21px;height:21px;flex:none;
  border-radius:50%;color:#fff;font-size:11.5px;font-weight:700;margin-right:7px;line-height:1}
.chip.on .abadge{box-shadow:0 0 0 1.5px rgba(255,255,255,.85)}
#ysChips .chip,#normalChips .chip{white-space:nowrap;flex:none}
.set-row .abadge{width:32px;height:32px;font-size:15px;margin-right:2px}
/* ===== 设置页菜单 ===== */
.set-menu{padding:6px 16px}
.set-menu a{display:flex;align-items:center;gap:12px;padding:14px 2px;text-decoration:none;color:var(--ink);
  border-bottom:1px solid var(--line);font-size:16px}
.set-menu a:last-child{border-bottom:none}
.set-menu .ic{width:34px;height:34px;border-radius:10px;flex:none;display:flex;align-items:center;
  justify-content:center;color:#fff;font-size:15px;font-weight:700}
.set-menu .sub{display:block;color:var(--muted);font-size:12.5px;margin-top:1px}
.set-menu .chev{margin-left:auto;color:var(--muted);font-size:18px}
.theme-row{display:flex;gap:10px;flex-wrap:wrap}
.theme-btn{border:2px solid var(--line);background:var(--card);color:var(--ink);border-radius:14px;
  padding:10px 12px;font-size:14px;display:flex;flex-direction:column;align-items:center;gap:7px;min-width:72px}
.theme-btn .sw{width:38px;height:38px;border-radius:50%}
.theme-btn.on{border-color:var(--primary);font-weight:700}
.set-sec h3{display:flex!important;font-size:16px;margin-bottom:8px}
.set-sec textarea{font-size:14.5px;line-height:1.6}
.src-badge{display:inline-block;border-radius:999px;padding:1px 8px;font-size:11.5px;font-weight:700;margin-left:6px;vertical-align:1px}
.src-badge.builtin{background:#e0f2fe;color:#0369a1}
.src-badge.custom{background:#fef3c7;color:#92400e}
html[data-mode="dark"] .src-badge.builtin{background:#0c2d42;color:#7dd3fc}
html[data-mode="dark"] .src-badge.custom{background:#3a2a08;color:#fcd34d}

/* ===== 全站统一视觉 ===== */
@media (min-width:700px){body{padding-left:calc((100% - 920px)/2);padding-right:calc((100% - 920px)/2)}}
.topbar{margin:16px auto 10px;align-items:center}
.topbar .tb-title{font-size:21px}
.topbar .tb-left{display:flex;align-items:center;gap:10px;min-width:0}
.topbar .tb-ledger{background:var(--card);border:1px solid var(--line);border-radius:999px;padding:4px 12px}
.topbar .tb-ledger:empty{display:none}
.topbar .tb-right{flex:none;margin-left:auto}
.topbar .tb-right:has(.topbar-pill-form){flex:0 1 440px;display:flex;gap:6px;justify-content:flex-end}
.topbar .tb-right .topbar-pill-form{flex:1 1 0;min-width:0;margin:0}
.topbar .tb-right .topbar-pill-form select.ledger-pill{width:100%;max-width:none;min-width:0;text-overflow:ellipsis}
.month-pick-title .month-sheet{left:0;transform:none}
.month-pick-title summary{font-size:17px;font-weight:700;color:var(--primary);cursor:pointer;list-style:none;white-space:nowrap}
@media (max-width:599px){
.topbar{flex-wrap:nowrap;gap:8px}
.topbar .tb-left{flex:none;gap:6px}
.topbar .tb-title{font-size:19px;white-space:nowrap}
.month-pick-title summary{font-size:15px}
.topbar .tb-right{flex:1 1 auto;min-width:0;margin-left:auto;display:flex;gap:6px;justify-content:flex-end}
.topbar .tb-right form{flex:1 1 0;min-width:0}
.topbar .tb-right select.ledger-pill{width:100%;max-width:none;min-width:0;font-size:13px;padding:4px 20px 4px 9px;white-space:nowrap;text-overflow:ellipsis}
}
.topbar .tb-right form{margin:0}
/* 顶部胶囊统一高度：月份/空间/账本同高（账本下拉原被 select[name=ledger] 的 38px 撑高） */
.topbar .tb-right select.ledger-pill{height:36px;min-height:36px;padding-top:0;padding-bottom:0;line-height:34px}
.topbar .month-pick-title>summary{height:36px;min-height:36px;padding-top:0;padding-bottom:0}
.topbar .tb-ledger{height:36px;display:flex;align-items:center}
select.ledger-pill{width:auto;max-width:42vw;min-height:34px;padding:4px 26px 4px 12px;border-radius:999px;
  font-size:13.5px;background:var(--card);border:1px solid var(--line);color:var(--ink)}
.hero{border-radius:20px;padding:20px;margin:12px 0}
.quick a{border-radius:16px;padding:12px 4px}
button,.btn{border-radius:999px;padding:11px 22px;min-height:46px}
.btn-ghost{background:var(--card);color:var(--primary-dark);border:1.5px solid var(--primary)}
.btn-ghost:hover{background:var(--card);opacity:.85}
.btn-sm{padding:7px 8px;min-height:36px;font-size:14px;white-space:nowrap;display:inline-flex;align-items:center;justify-content:center;line-height:1.2}
/* 查看明细：大屏在编辑卡标题行右，手机移页面标题（账户管理）行右，避免标题折两行 */
.detail-btn-mobile{display:none!important}
@media (max-width:599px){.detail-btn-wide{display:none!important}.detail-btn-mobile{display:inline-flex!important}}
.top-actions{display:flex;gap:8px;margin-bottom:12px}
.export-actions .btn{display:flex;align-items:center;justify-content:center;text-align:center;padding:10px 6px;min-height:52px;font-size:15px;line-height:1.35}
.top-actions .btn{flex:1}
.btn-danger{background:var(--card);color:var(--red);border:1.5px solid var(--red)}
.btn-danger:hover{background:var(--card);opacity:.85}
input,select,textarea{border-radius:12px;background:var(--card);border-color:var(--line)}
select[name="ledger"]{width:auto;min-height:38px;padding:6px 10px;border-radius:999px;font-size:14px}
label{margin-top:12px}
.rec-card{padding:13px 15px;margin:9px 0;border-radius:16px;align-items:center}
.rec-card .ops a{margin-right:14px}
.acct-row{border-radius:16px;padding:13px 15px}
.set-row{border-radius:14px;padding:11px 14px;margin:8px 0}
.month-card,.stat-card,.sum{border-radius:18px}
table{border-radius:16px}
.empty{background:var(--card);border:1px dashed var(--line);border-radius:18px;padding:34px 16px;
  text-align:center;color:var(--muted);margin:14px 0;font-size:15px}
.form-actions{border-radius:18px}
.tabbar{box-shadow:0 -4px 18px rgba(16,24,40,.08)}
.sheet-box{border-radius:20px 20px 0 0;padding:14px 14px calc(16px + env(safe-area-inset-bottom))}
.combo-item{padding:13px 10px;border-bottom:1px solid var(--line)}
h2{font-size:16px;margin:18px 0 8px}

/* ===== 响应式：手机单列 / 平板加宽双列 / 宽屏限宽居中 ===== */
.sheet-box{max-width:640px;margin:0 auto}
.combo-list{max-width:640px;margin-left:auto;margin-right:auto}
@media (max-width:599px){
  body{padding:0 12px 96px;font-size:15px}
  .card{padding:14px;margin:10px 0}
  .hero .big{font-size:36px}
  .chip,.cat-cell{padding:8px 13px;font-size:14px;min-height:38px}
  .field-tab{font-size:13px!important;padding:7px 11px!important}
  .amount-field input{font-size:30px}
  .quick a{font-size:13px;padding:11px 2px}
}
@media (min-width:600px){
  body{padding-left:24px;padding-right:24px;font-size:16px}
  .stat-cards{grid-template-columns:repeat(3,1fr)}
  .grid2{grid-template-columns:1fr 1fr}
  .rec-cards{display:grid;grid-template-columns:1fr 1fr;gap:0 12px}
  .rec-table{display:table}
  .chip,.cat-cell{padding:9px 16px}
  .sheet-box{border-radius:20px 20px 0 0}
}
.hero-side{display:none}
@media (min-width:900px){
  body{padding-left:max(24px,calc((100% - 1200px)/2));padding-right:max(24px,calc((100% - 1200px)/2))}
  .rec-cards{display:none}
  .rec-table{font-size:14.5px}
  .rec-table th{white-space:nowrap;font-size:12.5px}
  .rec-table td{white-space:nowrap;padding-top:11px;padding-bottom:11px}
  .rec-table td.c-note{white-space:normal;min-width:180px}
  .rec-table th.c-date,.rec-table td.c-date,
  .rec-table th.c-type,.rec-table td.c-type,
  .rec-table th.c-cat,.rec-table td.c-cat,
  .rec-table th.c-amt,.rec-table td.c-amt,
  .rec-table th.c-acct,.rec-table td.c-acct,
  .rec-table th.c-member,.rec-table td.c-member{width:1%}
  .rec-table th.c-ops,.rec-table td.c-ops{width:44px}
  .hero-grid{display:flex;align-items:center;gap:28px}
  .hero-main{flex:1;min-width:0}
  .hero-side{display:flex;gap:12px;flex:none}
  .hero-side>div{background:rgba(255,255,255,.14);border-radius:14px;padding:12px 16px;min-width:118px}
  .hero-side span{display:block;font-size:12.5px;color:rgba(255,255,255,.82)}
  .hero-side b{display:block;margin-top:3px;font-size:19px;font-variant-numeric:tabular-nums}
  .hero-grid .sub{display:none}
  .set-menu{display:grid;grid-template-columns:1fr 1fr;column-gap:28px}
  .theme-row{gap:14px}
  .hero .big{font-size:46px}
}

/* ===== 报表图表 ===== */
/* 统计页支出分类/收入构成两卡上下排列、各自占满一行（并排太挤，图例名被挤成竖排） */
.chart-grid{display:grid;grid-template-columns:1fr;gap:0}
.chart-card{background:var(--card);border:1px solid var(--line);border-radius:18px;
  padding:16px;margin:12px 0;box-shadow:var(--shadow)}
.chart-card h3{display:flex!important;font-size:15.5px}
.legend{display:flex;gap:16px;font-size:13px;color:var(--muted);margin:4px 0 8px}
.legend i{display:inline-block;width:11px;height:11px;border-radius:3px;margin-right:5px}
.legend .line-i{width:18px;height:3px;border-radius:2px;vertical-align:middle}
.net-grid{display:grid;grid-template-columns:1fr 1fr 1fr;gap:8px;margin-top:10px;text-align:center}
.net-grid .k{display:block;font-size:12px;color:var(--muted)}
.net-grid .v{display:block;font-size:17px;font-weight:700;font-variant-numeric:tabular-nums;margin:2px 0;white-space:nowrap}
.net-grid .d{display:block;font-size:11.5px;color:var(--muted)}
@media (max-width:420px){.net-grid .v{font-size:14.5px}}
.trend-head{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
.cum-chip{flex:none;margin-left:auto;background:var(--bg);border:1px solid var(--line);border-radius:999px;
  color:var(--muted);font-size:13px;font-weight:650;padding:5px 14px;min-height:36px;cursor:pointer;
  display:flex;align-items:center;box-shadow:none}
.cum-chip:hover,.cum-chip:active,.cum-chip:focus{background:var(--bg);box-shadow:none}
.cum-chip.on{background:var(--primary);border-color:var(--primary);color:#fff}
.cum-chip.on:hover,.cum-chip.on:active,.cum-chip.on:focus{background:var(--primary);box-shadow:none}
.trend-head h3{flex:1;margin:0}
.trend-switch{display:flex;flex:none;background:var(--bg);border:1px solid var(--line);border-radius:999px;padding:3px}
.trend-switch a{text-decoration:none;color:var(--muted);font-size:13px;font-weight:650;border-radius:999px;
  padding:5px 14px;min-height:30px;display:flex;align-items:center}
.trend-switch a.on{background:var(--primary);color:#fff}
.day-cal{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));gap:4px}
.day-cal .wd{text-align:center;color:var(--muted);font-size:12px;font-weight:650;padding:2px 0}
.day-cal .cell{display:flex;flex-direction:column;gap:1px;min-height:52px;min-width:0;padding:4px 2px;border:1px solid var(--line);
  border-radius:9px;text-decoration:none;color:var(--ink);background:var(--bg);font-variant-numeric:tabular-nums;overflow:hidden}
.day-cal .cell .d{font-size:13px;font-weight:700;line-height:1.2}
.day-cal .cell .amt{font-size:10px;letter-spacing:-.3px;line-height:1.25;white-space:nowrap}
.day-cal .cell .inc{color:#d92d20;font-weight:650}
.day-cal .cell .exp{color:var(--ink)}
.day-cal .cell.zero{opacity:.45}
.day-cal .cell.today{border-color:var(--primary);box-shadow:inset 0 0 0 1px var(--primary)}
.day-cal .blank{border:none;background:none}
.day-total{margin-top:10px;padding-top:8px;border-top:1px solid var(--line);font-size:13.5px;
  display:flex;gap:14px;flex-wrap:wrap;font-variant-numeric:tabular-nums}
.day-total .inc{color:#d92d20;font-weight:650}
.donut-wrap{display:flex;gap:18px;align-items:center;flex-wrap:wrap}
.donut{width:150px;height:150px;border-radius:50%;flex:none;position:relative}
.donut::after{content:"";position:absolute;inset:26px;border-radius:50%;background:var(--card)}
.donut-c{position:absolute;inset:0;display:flex;flex-direction:column;align-items:center;
  justify-content:center;z-index:1;font-size:12px;color:var(--muted)}
.donut-c b{font-size:17px;color:var(--ink);font-variant-numeric:tabular-nums}
.donut-legend{flex:1;min-width:0;font-size:14px}
.donut-legend a,.donut-legend .nm{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-width:0}
@media (max-width:599px){.donut{width:118px;height:118px}.donut-wrap{gap:12px;flex-wrap:nowrap}}
.donut-legend div{display:flex;align-items:center;gap:8px;padding:4px 0}
.donut-legend i{width:11px;height:11px;border-radius:3px;flex:none}
.donut-legend .v{margin-left:auto;flex:none;white-space:nowrap;font-variant-numeric:tabular-nums;font-weight:600}
.donut-legend .pc{color:var(--muted);font-size:12.5px;width:52px;flex:none;white-space:nowrap;text-align:right}
.hbar{margin:9px 0}
.hbar .top{display:flex;align-items:center;gap:6px;font-size:14px}
.hbar .top .v{margin-left:auto;flex:none;white-space:nowrap;font-variant-numeric:tabular-nums;font-weight:600}
.hbar .bar-wrap{height:9px}
.month-nav{display:flex;align-items:center;justify-content:space-between;margin:10px 0 2px}
.month-nav a{text-decoration:none;color:var(--primary-dark);font-weight:700;font-size:15px;
  background:var(--card);border:1px solid var(--line);border-radius:999px;padding:7px 16px}
.month-nav b{font-size:16px}
svg text{font-family:inherit}
@media (min-width:600px) and (max-width:899px){
  .rec-table{display:none}
  .hide-m{display:none}
}
/* ===== 设置：正常 App 二级页面 ===== */
body{padding-bottom:calc(104px + env(safe-area-inset-bottom))}
@keyframes pagein{from{opacity:0;transform:translateY(6px)}to{opacity:1;transform:none}}
body>*{animation:pagein .18s ease-out}
.anom-badge{display:inline-block;margin-left:6px;padding:1px 7px;border-radius:999px;
  background:#fef3c7;color:#92400e;font-size:11.5px;font-weight:700;white-space:nowrap}
html[data-mode="dark"] .anom-badge{background:#3a2a08;color:#fcd34d}
.anom-line{margin:2px 0 8px;font-size:13px;color:#92400e}
html[data-mode="dark"] .anom-line{color:#fcd34d}
.anom-line a{color:inherit;font-weight:700}
.fly-chip{position:fixed;z-index:130;pointer-events:none;background:var(--primary);
  color:#fff;font-weight:750;font-size:14px;padding:6px 12px;border-radius:999px;
  box-shadow:0 8px 22px rgba(0,0,0,.3);font-variant-numeric:tabular-nums}
.rec-card.just-saved{animation:just-saved 1.2s ease}
@keyframes just-saved{0%{box-shadow:0 0 0 2px var(--primary)}100%{box-shadow:none}}
@media (prefers-reduced-motion:reduce){body>*{animation:none}*{transition:none!important}}
/* 宽屏：底部 Tab 改成左侧竖排导航；手机和平板仍用底部栏 */
@media (min-width:1200px){
  body{padding-left:max(118px,calc((100% - 1240px)/2 + 100px));
       padding-right:max(24px,calc((100% - 1240px)/2));padding-bottom:36px}
  .tabbar{left:max(24px,calc((100% - 1240px)/2));right:auto;top:50%;bottom:auto;
    transform:translateY(-50%);width:78px;border:1px solid var(--line);border-radius:18px;
    overflow:hidden;box-shadow:var(--shadow)}
  .tabbar-in{max-width:none;flex-direction:column;align-items:stretch;gap:4px;padding:8px 6px}
  .tab{flex:none;padding:10px 2px;border-radius:12px}
  .tab svg{width:24px;height:24px}
  .tab.cur{background:var(--tab-active-bg, rgba(255,87,34,.10))}
  .tab.cur::after{display:none}
  .tab-add{flex:none;padding:2px 0}
  .tab-add .plus{width:42px;height:42px;margin:2px auto;font-size:26px}
}
a,button,.chip,.cat-cell,.app-row,.tab{transition:background .12s,color .12s,transform .08s,opacity .12s}
a:active,button:active,.chip:active,.cat-cell:active{transform:scale(.98)}
.app-row:active,.quick a:active,.acct-row:active,.rec-card:active{background:rgba(120,130,145,.10)}
.tab:active{opacity:.65}
.tab.cur{position:relative}
.tab.cur::after{content:"";position:absolute;left:50%;bottom:-2px;transform:translateX(-50%);
  width:18px;height:3px;border-radius:99px;background:var(--primary)}
.grp-title{font-size:13px;color:var(--muted);font-weight:600;margin:20px 4px 7px;letter-spacing:.04em}
.grp-note{font-size:12.5px;color:var(--muted);margin:7px 4px 0;line-height:1.55}
.list-card{background:var(--card);border:1px solid var(--line);border-radius:16px;overflow:hidden;
  box-shadow:var(--shadow);margin:0 0 4px}
.app-row{display:flex;align-items:center;gap:12px;min-height:56px;padding:10px 14px;
  text-decoration:none;color:var(--ink);border-bottom:1px solid var(--line);font-size:15.5px;background:var(--card)}
.app-row:last-child{border-bottom:none}
.app-row .ic{width:34px;height:34px;border-radius:9px;flex:none;display:flex;align-items:center;
  justify-content:center;color:#fff;font-size:15px;font-weight:700}
.app-row .mid{flex:1;min-width:0}
.app-row .nm{font-weight:550;line-height:1.35;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.app-row .sub{color:var(--muted);font-size:12.5px;margin-top:1px;line-height:1.4;
  overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.app-row .val{color:var(--muted);font-size:14px;flex:none;font-variant-numeric:tabular-nums}
.app-row .chev{color:#b6bcc6;font-size:19px;flex:none;line-height:1}
.app-row .cnt{color:var(--muted);font-size:13px;flex:none;font-variant-numeric:tabular-nums}
.cnt-link{color:var(--primary)!important;text-decoration:underline;text-underline-offset:3px;cursor:pointer;padding:6px 2px;margin:-6px -2px}
.subbar{display:flex;align-items:center;gap:6px;margin:2px 0 6px}
.back-btn{display:inline-flex;align-items:center;gap:2px;text-decoration:none;color:var(--primary-dark);
  font-size:15.5px;font-weight:600;padding:8px 10px 8px 2px;min-height:40px}
.saved-bar{background:#dcfce7;color:#166534;border:1px solid #bbf7d0;border-radius:12px;
  padding:11px 14px;margin:10px 0;font-size:14.5px;font-weight:600}
html[data-mode="dark"] .saved-bar{background:#12351f;color:#86efac;border-color:#1d4d2e}
/* 保存提示卡（借鉴 Sonner 带操作按钮的 toast，2026-12-24）：底部浮出，8 秒自动消失 */
.toast{position:fixed;left:50%;transform:translateX(-50%);bottom:calc(84px + env(safe-area-inset-bottom));
  z-index:90;display:flex;align-items:center;gap:10px;width:min(94vw,520px);box-sizing:border-box;
  background:#1c2430;color:#f3f6fa;border-radius:16px;padding:12px 14px;
  box-shadow:0 10px 30px rgba(0,0,0,.28);font-size:14.5px;animation:toast-in .25s ease}
@keyframes toast-in{from{opacity:0;transform:translate(-50%,10px)}to{opacity:1;transform:translate(-50%,0)}}
.toast .t-msg{flex:1;min-width:0;line-height:1.4}
.toast .t-msg b{font-variant-numeric:tabular-nums}
.toast a,.toast button{flex:none;border:none;cursor:pointer;text-decoration:none;font:inherit;font-size:14px;
  font-weight:650;border-radius:10px;padding:7px 12px;min-height:0;line-height:1.3;
  display:inline-flex;align-items:center;background:rgba(255,255,255,.14);color:#fff}
.toast .t-main{background:var(--primary)}
.toast form{margin:0;flex:none}
@media (min-width:1200px){.toast{bottom:28px}}
/* 界面抛光第一批（借鉴 transitions-dev / make-interfaces-feel-better /
   mobile-design-system，2026-12-28 用户批准，只借思路原生实现）：
   统一过渡节奏、弹窗抽屉滑入、胶囊按压回弹、保存对勾、删除淡出、
   错误抖动定位；深色模式补边框与阴影。纯表现层，不动数据。 */
:root{--ease-out:cubic-bezier(.22,.9,.3,1)}
.sheet{animation:sheet-fade .22s var(--ease-out)}
.sheet-box{animation:sheet-up .3s var(--ease-out)}
@keyframes sheet-fade{from{opacity:0}to{opacity:1}}
@keyframes sheet-up{from{transform:translateY(36px);opacity:.4}to{transform:none;opacity:1}}
.qk-mask.on{animation:sheet-fade .18s var(--ease-out)}
.qk-mask.on .qk{animation:qk-in .22s var(--ease-out)}
@keyframes qk-in{from{transform:translate(-50%,-10px) scale(.98);opacity:0}
  to{transform:translate(-50%,0) scale(1);opacity:1}}
.chip,.cat-cell,.field-tab,.tool-pill,.sel-toggle,.trend-switch a,.year-row a,
.month-grid a,.rank-tabs button,.cum-chip{transition:transform .12s var(--ease-out),
  background-color .18s ease,color .18s ease,box-shadow .18s ease}
.chip:active,.cat-cell:active,.field-tab:active,.tool-pill:active,
.sel-toggle:active,.trend-switch a:active,.year-row a:active,
.month-grid a:active,.rank-tabs button:active,.cum-chip:active{transform:scale(.93)}
.btn,button{transition:transform .12s var(--ease-out),opacity .18s ease,
  background-color .18s ease}
.btn:active,button:active{transform:scale(.97)}
.numkb-grid button:active{transform:none}
.toast{animation:toast-in .32s var(--ease-out)}
.toast .t-check{flex:none;width:24px;height:24px;border-radius:50%;
  background:#22c55e;color:#fff;display:flex;align-items:center;justify-content:center;
  font-size:14px;font-weight:800;animation:t-pop .45s var(--ease-out)}
@keyframes t-pop{0%{transform:scale(.3);opacity:0}60%{transform:scale(1.25)}
  100%{transform:scale(1);opacity:1}}
.toast.leaving,.rec-card.leaving,tr.leaving{opacity:0;transform:translateX(24px);
  transition:opacity .2s ease,transform .2s ease}
.shake{animation:shake .35s ease}
@keyframes shake{0%,100%{transform:none}25%{transform:translateX(-5px)}
  55%{transform:translateX(5px)}80%{transform:translateX(-3px)}}
#kbHint{font-weight:650}
button.saving{opacity:.75;pointer-events:none}
html[data-mode="dark"] .toast{background:#232b36;border:1px solid rgba(255,255,255,.14);
  box-shadow:0 12px 34px rgba(0,0,0,.55)}
html[data-mode="dark"] .sheet{background:rgba(0,0,0,.6)}
html[data-mode="dark"] .sheet-box{box-shadow:0 -8px 30px rgba(0,0,0,.5)}
html[data-mode="dark"] .qk{box-shadow:0 24px 60px rgba(0,0,0,.65)}
@media (prefers-reduced-motion:reduce){
  .sheet,.sheet-box,.qk-mask.on,.qk-mask.on .qk,.toast,.toast .t-check,.shake{animation:none}
  .chip,.cat-cell,.field-tab,.btn,button{transition:none}}
/* 快速搜索面板（借鉴 cmdk，2026-12-24）：桌面 Ctrl/⌘+K 唤起 */
.qk-mask{position:fixed;inset:0;z-index:120;background:rgba(15,20,28,.45);display:none}
.qk-mask.on{display:block}
.qk{position:fixed;left:50%;top:12vh;transform:translateX(-50%);width:min(92vw,560px);
  background:var(--card);border:1px solid var(--line);border-radius:18px;overflow:hidden;
  box-shadow:0 24px 60px rgba(0,0,0,.3)}
.qk input{width:100%;border:none;outline:none;background:transparent;color:var(--ink);
  font-size:17px;padding:16px 18px;border-bottom:1px solid var(--line)}
.qk .qk-list{max-height:46vh;overflow:auto;padding:6px}
.qk .qk-item{display:flex;align-items:center;gap:10px;padding:10px 12px;border-radius:12px;
  color:var(--ink);text-decoration:none;font-size:15px;cursor:pointer}
.qk .qk-item .sub{color:var(--muted);font-size:12.5px;margin-left:auto}
.qk .qk-item.sel{background:rgba(120,130,145,.16)}
.qk .qk-foot{display:flex;gap:14px;padding:9px 14px;border-top:1px solid var(--line);
  color:var(--muted);font-size:12px}
/* 明细勾选汇总（2026-12-24）：勾选模式下点行勾选，底部浮条汇总 */
.sel-bar{position:fixed;left:50%;transform:translateX(-50%);
  bottom:calc(84px + env(safe-area-inset-bottom));z-index:90;display:none;
  align-items:center;gap:12px;max-width:min(94vw,560px);white-space:nowrap;overflow-x:auto;
  background:#1c2430;color:#f3f6fa;border-radius:16px;padding:12px 16px;
  box-shadow:0 10px 30px rgba(0,0,0,.28);font-size:14.5px}
.sel-bar.on{display:flex}
.sel-bar b{font-variant-numeric:tabular-nums}
.sel-bar button{border:none;cursor:pointer;font-size:14px;font-weight:650;border-radius:10px;
  padding:6px 12px;background:rgba(255,255,255,.14);color:#fff}
@media (min-width:1200px){.sel-bar{bottom:28px}}
body.sel-mode tr[data-sel],body.sel-mode .rec-card[data-sel]{cursor:pointer}
body.sel-mode tr.sel-on td{background:rgba(29,127,242,.14)}
body.sel-mode .rec-card.sel-on{outline:2px solid #1d7ff2;outline-offset:-2px}
.sel-toggle,.tool-pill{border:1px solid var(--line);background:var(--card);color:var(--ink);
  border-radius:999px;padding:4px 13px;font:inherit;font-size:13px;cursor:pointer;text-decoration:none;
  display:inline-flex;align-items:center;min-height:30px}
.list-toolbar{display:flex;align-items:center;gap:8px;margin:10px 0 8px}
.list-toolbar .sp{flex:1}
.range-chip{background:rgba(29,127,242,.14);color:var(--primary-dark);border-color:transparent;
  font-weight:650}
body.sel-mode .sel-toggle{background:var(--primary);color:#fff;border-color:var(--primary)}
/* 悬停气泡（借鉴 floating-ui，2026-12-24） */
.tip{position:fixed;z-index:130;pointer-events:none;background:#1c2430;color:#f3f6fa;
  border-radius:10px;padding:7px 11px;font-size:13px;box-shadow:0 8px 24px rgba(0,0,0,.28);
  opacity:0;transition:opacity .12s;max-width:80vw}
.tip.on{opacity:1}
/* 附件拖放高亮 + 拖拽排序 */
body.drag-file::after{content:"松开挂上附件";position:fixed;inset:14px;z-index:140;
  border:2.5px dashed var(--primary);border-radius:20px;background:rgba(29,127,242,.08);
  display:flex;align-items:center;justify-content:center;font-size:20px;font-weight:700;
  color:var(--primary-dark);pointer-events:none}
[draggable="true"]{cursor:grab}
.drag-over{outline:2px dashed var(--primary);outline-offset:-2px}
.mom-pill{display:inline-block;border-radius:999px;padding:2px 10px;font-size:12.5px;
  font-weight:650;margin-left:8px;vertical-align:2px}
.mom-pill{background:rgba(255,255,255,.24)}
.mom-pill.down{color:#d2f7dd}
.mom-pill.up{color:#ffe0e0}
.range-form{display:flex;gap:8px;align-items:center;flex-wrap:wrap;margin:10px 0}
.range-form[hidden]{display:none}
.range-form input[type="date"]{border:1px solid var(--line);background:var(--card);
  color:var(--ink);border-radius:10px;padding:7px 10px;font-size:14px}
.range-form button{border:none;background:var(--primary);color:#fff;border-radius:10px;
  padding:8px 16px;font-size:14px;font-weight:650;cursor:pointer}
.switch-wrap{display:flex;flex-direction:column;align-items:center;gap:3px;flex:none;width:58px}
.switch-wrap .lb{font-size:11px;color:var(--muted);line-height:1}
input.switch{appearance:none;-webkit-appearance:none;width:46px;height:28px;min-height:28px;flex:none;
  border-radius:999px;background:#d4d8de;border:none;position:relative;cursor:pointer;margin:0;padding:0;
  transition:background .15s}
input.switch::after{content:"";position:absolute;top:3px;left:3px;width:22px;height:22px;border-radius:50%;
  background:#fff;box-shadow:0 1px 4px rgba(0,0,0,.25);transition:left .15s}
input.switch:checked{background:var(--primary)}
input.switch:checked::after{left:21px}
html[data-mode="dark"] input.switch{background:#3a434f}
.search-pill{border-radius:999px!important;padding-left:16px!important;background:var(--card)}
.edit-card{background:var(--card);border:1px solid var(--line);border-radius:16px;padding:14px 16px;
  margin:0 0 12px;box-shadow:var(--shadow)}
.edit-card h3{display:flex!important;font-size:15.5px;margin-bottom:4px}
.edit-card .hint{color:var(--muted);font-size:12.5px;margin:0 0 8px;line-height:1.55}
.edit-card textarea{border-radius:12px;background:var(--bg);font-size:14.5px;line-height:1.65;margin:0}
.savebar{position:sticky;bottom:calc(86px + env(safe-area-inset-bottom));z-index:6;margin-top:14px}
.savebar button{width:100%;padding:14px;font-size:16.5px;border-radius:14px;
  box-shadow:0 6px 18px var(--shadow-glow)}
.danger-zone{margin-top:22px}
.danger-zone .app-row{color:var(--red);font-weight:600;justify-content:center;text-align:center}
.theme-swatch{width:34px;height:34px;border-radius:9px;flex:none}
.theme-check{color:var(--primary-dark);font-size:18px;font-weight:800;flex:none;width:22px;text-align:center}
button.app-row{width:100%;border:none;border-bottom:1px solid var(--line);border-radius:0;
  text-align:left;cursor:pointer;font-family:inherit}
button.app-row:last-child{border-bottom:none}
button.app-row:hover{background:var(--card)}
.set-hero{background:var(--grad);color:#fff;border-radius:18px;padding:18px;margin:10px 0 4px;
  box-shadow:0 4px 16px var(--shadow-glow, rgba(255,87,34,.28))}
.set-hero .big{font-size:21px;font-weight:700}
.set-hero .sub{font-size:13.5px;color:rgba(255,255,255,.88);margin-top:3px}
@media (min-width:900px){.set-groups{display:grid;grid-template-columns:1fr 1fr;column-gap:18px;align-items:start}}


/* ===== 记一笔常驻数字键盘（挖财式：贴页面最底部，导航栏隐藏）+ 编辑变更标记 ===== */
.kb-dock{position:fixed;left:0;right:0;bottom:0;z-index:45;max-width:640px;margin:0 auto;
  background:var(--card);border-top:1px solid var(--line);
  padding:6px 8px calc(6px + env(safe-area-inset-bottom));box-shadow:0 -4px 24px rgba(16,24,40,.16)}
body.has-kb-dock{padding-bottom:calc(var(--kb-dock-h,340px) + 24px + env(safe-area-inset-bottom))}
body.has-kb-dock .tabbar{display:none}
/* 桌面宽屏导航是左侧竖排、不和右下角键盘打架，记一笔也保留，不然没法回主页 */
@media (min-width:1200px){body.has-kb-dock .tabbar{display:block}}
/* 记一笔/编辑左上角关闭：不想记了点 ✕ 回主页（手机底部导航隐藏时唯一的出口） */
.tb-close{display:inline-flex;align-items:center;justify-content:center;width:34px;height:34px;
  border-radius:50%;background:var(--card);border:1px solid var(--line);color:var(--muted);
  text-decoration:none;font-size:15px;flex:none}
.kb-dock .note-inline{margin:0 0 4px}
.kb-dock .note-inline input{padding:7px 12px;font-size:14px}
.kb-dock #fieldTabs{flex-wrap:nowrap;overflow-x:auto;scrollbar-width:none;margin:0 0 6px;padding:1px}
.kb-dock #fieldTabs::-webkit-scrollbar{display:none}
.kb-dock .field-tab{flex:none;min-height:32px!important;padding:5px 12px!important;font-size:13px!important}
#editChangeSummary{display:none;padding:2px 4px 6px;font-size:13px;color:var(--muted)}
#editChangeSummary.show{display:block}
.changed-dot{display:inline-block;width:7px;height:7px;border-radius:50%;background:#d64545;
  margin-left:5px;flex:none;vertical-align:super}
.amount-wrap{position:relative}
.amount-wrap .changed-dot{position:absolute;top:8px;right:8px;margin:0}
.copy-src{background:rgba(120,130,145,.1);border-radius:12px;padding:9px 13px;font-size:13px;
  color:var(--muted);margin:10px 0 2px}
input.kb-err{border-color:#d64545!important;outline:1px solid #d64545}
input.kb-target{border-color:var(--primary)!important;outline:2px solid var(--primary)}
.numkb-head{display:flex;justify-content:space-between;align-items:center;padding:0 4px 4px;
  font-size:12px;color:var(--muted)}
.numkb-head b{color:var(--primary-dark)}
/* 挖财式 5 列 4 行紧凑深色键面；保存键用主题色变量，跟主题配色和深色模式走 */
.numkb-grid{display:grid;grid-template-columns:repeat(5,1fr);grid-template-rows:repeat(4,54px);
  gap:1px;background:#2e3138;border-radius:10px;overflow:hidden}
.numkb-grid button,.numkb-grid a.kb-key{min-height:0;height:100%;font-size:20px;border-radius:0;border:none;
  background:#3a3e46;color:#f2f3f5;cursor:pointer;font-family:inherit;padding:0;
  display:flex;align-items:center;justify-content:center;text-decoration:none}
.numkb-grid button:hover,.numkb-grid a.kb-key:hover{background:#464b55;color:#fff}
.numkb-grid button:active{background:#525863}
.numkb-grid button.op{font-weight:600}
.numkb-grid button.kb-txt{font-size:16px}
.numkb-grid button:disabled{opacity:.4;cursor:default}
.numkb-grid .kb-muldiv{display:flex}
.numkb-grid .kb-muldiv button{flex:1;font-size:17px}
.numkb-grid button.kb-save{grid-row:span 2;background:var(--primary);color:#fff;
  font-size:17px;font-weight:700}
.numkb-grid button.kb-save:hover{background:var(--primary-dark);color:#fff}
.numkb-grid button.kb-save:disabled{opacity:.45}
/* 点备注/商家等打字框：系统键盘升起替代数字键盘区（手机和平板；桌面物理键盘不遮挡不隐藏） */
#sysKbBar{display:none}
@media (max-width:1180px){
  body.sys-kb .numkb-grid,body.sys-kb .numkb-head{display:none}
  body.sys-kb #sysKbBar{display:flex;gap:8px;margin-top:6px}
}
#sysKbBar button{flex:1;min-height:44px;border-radius:10px;border:1px solid var(--line);
  background:var(--card);color:var(--ink);font-size:15px;font-family:inherit;cursor:pointer}
#sysKbBar button:disabled{opacity:.45;cursor:default}
#sysKbBar #sysKbSave{flex:1.4;background:var(--primary);border-color:var(--primary);
  color:#fff;font-weight:700}
#kbHint{color:#d64545;font-size:12.5px;min-height:0}
/* 平板竖屏 760-999：表单列居中最大 720，键盘底部固定、与内容列同宽居中（手机版放大，不悬浮右下）；
   类别胶囊区靠 720 宽自然多排；金额/利息只读走页面键盘（JS wideMq 同步此断点） */
@media (min-width:760px) and (max-width:999px){
  body.has-kb-dock{padding-left:max(24px,calc((100% - 720px)/2));
    padding-right:max(24px,calc((100% - 720px)/2))}
  .kb-dock{left:0;right:0;width:auto;max-width:720px;bottom:0;margin:0 auto;
    border:none;border-top:1px solid var(--line);border-radius:0;
    padding:8px 12px calc(8px + env(safe-area-inset-bottom))}
  .kb-dock #fieldTabs{flex-wrap:wrap;overflow-x:visible}
  .numkb-grid{grid-template-rows:repeat(4,56px)}
}
/* 宽屏 >=1000（含平板横屏，2026-12-27 用户截图：横屏落平板档表单720居中+键盘大宽条太怪）：右下紧凑键盘+物理键盘打字；表单列右内边距预留键盘位，
   表单右缘与键盘左缘对齐、键盘右缘与 1200 内容列右缘对齐，不留大片空白错位 */
@media (min-width:1000px){
  body.has-kb-dock{padding-right:calc(max(24px,(100% - 1200px)/2) + 384px)}
  .kb-dock{left:auto;right:max(24px,calc((100% - 1200px)/2));width:360px;bottom:18px;
    border:1px solid var(--line);border-radius:16px;padding:8px 10px 10px}
  .numkb-grid{grid-template-rows:repeat(4,50px)}
  .numkb-grid button{font-size:18px}
}
/* ===== 胶囊配色（2026-12-23 用户选 A+C）：分类淡彩底按大类分色，
   其他胶囊浅灰底去边框，选中主题色渐变+阴影 ===== */
.chip,.cat-cell{background:rgba(120,130,145,.13);border-color:transparent;color:var(--ink)}
.chip:hover{border-color:transparent;background:rgba(120,130,145,.22);color:var(--ink)}
.chip.on,.cat-cell.on,.field-tab.on{background:linear-gradient(135deg,var(--primary),var(--primary-dark));
  border-color:transparent;color:#fff;font-weight:600;box-shadow:0 3px 10px rgba(16,24,40,.22)}
html[data-mode="dark"] .chip,html[data-mode="dark"] .cat-cell{background:rgba(120,130,145,.22);color:var(--ink)}
html[data-mode="dark"] .chip.on,html[data-mode="dark"] .cat-cell.on,html[data-mode="dark"] .field-tab.on{
  background:linear-gradient(135deg,var(--primary),var(--primary-dark));color:#fff}
.chip.cc0,.cat-cell.cc0{background:#fff1e5;color:#9a4a00}
.chip.cc1,.cat-cell.cc1{background:#e5f0ff;color:#1550a0}
.chip.cc2,.cat-cell.cc2{background:#ffe9f2;color:#a01c58}
.chip.cc3,.cat-cell.cc3{background:#e2f5ef;color:#0b6b52}
.chip.cc4,.cat-cell.cc4{background:#f0e9ff;color:#5b32b8}
.chip.cc5,.cat-cell.cc5{background:#ffe9e9;color:#a11d1d}
.chip.cc6,.cat-cell.cc6{background:#e8ecff;color:#2f3fae}
.chip.cc7,.cat-cell.cc7{background:#fff6d9;color:#8a6400}
html[data-mode="dark"] .chip.cc0,html[data-mode="dark"] .cat-cell.cc0{background:rgba(232,106,23,.20);color:#ffb27a}
html[data-mode="dark"] .chip.cc1,html[data-mode="dark"] .cat-cell.cc1{background:rgba(60,130,246,.20);color:#93c0ff}
html[data-mode="dark"] .chip.cc2,html[data-mode="dark"] .cat-cell.cc2{background:rgba(236,72,153,.20);color:#ffa8cb}
html[data-mode="dark"] .chip.cc3,html[data-mode="dark"] .cat-cell.cc3{background:rgba(20,184,166,.20);color:#6fe3cb}
html[data-mode="dark"] .chip.cc4,html[data-mode="dark"] .cat-cell.cc4{background:rgba(139,92,246,.22);color:#c4a8ff}
html[data-mode="dark"] .chip.cc5,html[data-mode="dark"] .cat-cell.cc5{background:rgba(239,68,68,.20);color:#ffaaaa}
html[data-mode="dark"] .chip.cc6,html[data-mode="dark"] .cat-cell.cc6{background:rgba(99,102,241,.24);color:#aeb6ff}
html[data-mode="dark"] .chip.cc7,html[data-mode="dark"] .cat-cell.cc7{background:rgba(234,179,8,.20);color:#f5d76e}
.chip.cc0.on,.chip.cc1.on,.chip.cc2.on,.chip.cc3.on,.chip.cc4.on,.chip.cc5.on,.chip.cc6.on,.chip.cc7.on,
.cat-cell.cc0.on,.cat-cell.cc1.on,.cat-cell.cc2.on,.cat-cell.cc3.on,.cat-cell.cc4.on,.cat-cell.cc5.on,
.cat-cell.cc6.on,.cat-cell.cc7.on{background:linear-gradient(135deg,var(--primary),var(--primary-dark));color:#fff}
#merchantChips .chip,#tagsChips .chip{background:rgba(120,130,145,.13);border-color:transparent}
#merchantChips .chip.on,#tagsChips .chip.on{background:linear-gradient(135deg,var(--primary),var(--primary-dark));color:#fff}
html[data-mode="dark"] #merchantChips .chip,html[data-mode="dark"] #tagsChips .chip{background:rgba(120,130,145,.22)}
html[data-mode="dark"] #merchantChips .chip.on,html[data-mode="dark"] #tagsChips .chip.on{
  background:linear-gradient(135deg,var(--primary),var(--primary-dark));color:#fff}
/* 类型页签不吃全局 button:hover：手机 WebView 点过/滑过后 hover 会粘住，
   旧页签变整块主题蓝、看起来像两个都选中（2026-12-28 用户截图） */
.type-tab:hover{background:none;color:var(--muted)}
.type-tab.on:hover{background:var(--card);color:var(--primary-dark)}
/* 桌面宽屏：备注+字段胶囊回到主表单列（JS 按断点搬节点），键盘坞只剩数字键盘；
   手机/平板仍吸在键盘上方常驻（挖财式拇指区） */
#noteTabsHome .note-inline{margin:0 0 8px}
#noteTabsHome #fieldTabs{flex-wrap:wrap;margin:0}
/* 桌面小键盘可拖动：抓顶部「正在输入」条拖，位置记本机浏览器，双击条复位右下角 */
@media (min-width:1000px){
  .numkb-head{cursor:move;user-select:none;-webkit-user-select:none;touch-action:none;
    padding:2px 4px 6px}
  .kb-dock.dragging{box-shadow:0 10px 36px rgba(16,24,40,.28)}
}
/* 记一笔一屏固定（2026-12-20 定案）：中间胶囊面板固定大小，胶囊按区域
   能放多少显示多少，放不下隐藏、末尾「全部」打开完整弹窗（JS fitFixedPanel
   按面板实际宽高动态截断）；整页不上下滚动，小屏压缩键高适配 */
.fixed-panel{overflow:hidden;touch-action:pan-y}
/* 中间面板：分类胶囊铺满 + 最近账户一行常驻底部（2026-12-21） */
#fieldCat{display:flex;flex-direction:column}
#fieldCat>h3{flex:none}
#fieldCat>.chips{min-height:0;overflow:hidden;align-content:flex-start}
#recentAcctWrap{flex:none;margin-top:auto;padding-top:6px;border-top:1px solid var(--line)}
#recentAcctWrap h3{margin:0 0 6px;font-size:13px;color:var(--muted);font-weight:600}
.recent-acct-row{display:flex;gap:8px;flex-wrap:nowrap;overflow-x:auto;padding:2px 1px 4px;scrollbar-width:none;-webkit-overflow-scrolling:touch;
  cursor:grab;user-select:none;-webkit-user-select:none}
.recent-acct-row.dragging{cursor:grabbing}
.recent-acct-row .chip{-webkit-user-drag:none}
.recent-acct-row::-webkit-scrollbar{display:none}
.recent-acct-row .chip{flex:none}
.recent-acct-row .chip.on{background:var(--primary);border-color:var(--primary);color:#fff;font-weight:600}
@media (max-width:999px){
  html:has(body.has-kb-dock),body.has-kb-dock{height:100dvh;overflow:hidden}
  /* 中间面板首帧预留高度（顶栏+金额卡约240 + 键盘坞），JS fitFixedPanel
     再校准到像素级；不预留时面板先撑满全屏胶囊、键盘盖在上面，JS 跑完
     面板一缩、键盘下移，显得卡顿跳动 */
  body.has-kb-dock #fieldCat,body.has-kb-dock #fieldAcct,
  body.has-kb-dock #fieldMore,body.has-kb-dock #fieldAttach{
    height:calc(100dvh - var(--kb-dock-h,372px) - 240px);min-height:180px;overflow:hidden}
  #clearDefaultsBtn{position:fixed;right:10px;z-index:46;
    bottom:calc(var(--kb-dock-h,340px) + 8px);background:var(--card)}
}
@media (max-width:999px) and (max-height:720px){
  .numkb-grid{grid-template-rows:repeat(4,46px)}
  .kb-dock .field-tab{min-height:28px!important}
}
@media (max-width:999px) and (max-height:620px){
  .numkb-grid{grid-template-rows:repeat(4,40px)}
  .numkb-grid button{font-size:17px}
}

/* ===== 统计页一行筛选 + 待报销卡片 / 实体管理 ===== */
.stats-filter{display:flex;gap:8px;align-items:center;flex-wrap:nowrap;margin:6px 0 2px}
.stats-filter select{flex:1;min-width:0;width:auto;margin:0;font-size:15px}
.stats-filter select[name="ledger"]{flex:1.1}
.stats-filter button{flex:none;padding:10px 18px;min-height:44px}
.year-row{display:flex;gap:8px;overflow-x:auto;padding:8px 2px 4px;scrollbar-width:none;-webkit-overflow-scrolling:touch}
.year-row::-webkit-scrollbar{display:none}
.year-row a,.year-row button{flex:none;text-decoration:none;color:var(--ink);background:var(--card);border:1.5px solid var(--line);
  border-radius:999px;padding:7px 16px;font-size:14.5px;font-weight:600;min-height:36px;display:flex;align-items:center;cursor:pointer;font-family:inherit}
.year-row a.on,.year-row button.on{background:var(--primary);border-color:var(--primary);color:#fff}
/* 单选胶囊：触摸 :hover 粘住也不能多亮，未选中保持白底、选中保持主题底 */
.year-row a:hover:not(.on),.year-row button:hover:not(.on),.month-grid a:hover:not(.on){background:var(--card);color:var(--ink)}
.year-row a.on:hover,.year-row button.on:hover,.month-grid a.on:hover{background:var(--primary);border-color:var(--primary);color:#fff}
.custom-panel .cp-row a:hover:not(.on){background:var(--bg);color:var(--ink)}
.custom-panel .cp-row a.on:hover{background:var(--primary);color:#fff}
.period-nav{display:flex;align-items:center;justify-content:space-between;gap:8px;margin:8px 0 2px;position:relative}
.hero .cmp{font-size:13.5px;color:rgba(255,255,255,.92);margin-top:8px;padding-top:8px;border-top:1px solid rgba(255,255,255,.25);line-height:1.65;font-variant-numeric:tabular-nums}
.rank-tabs{display:flex;gap:0;background:var(--bg);border:1px solid var(--line);border-radius:999px;padding:3px;width:fit-content;max-width:100%}
.rank-tabs button{border:none;background:none;color:var(--muted);font-size:13px;font-weight:650;border-radius:999px;padding:5px 14px;min-height:30px;cursor:pointer;font-family:inherit;white-space:nowrap}
.rank-tabs button.on{background:var(--primary);color:#fff}
a.rank-row{display:block;text-decoration:none;color:inherit}
.cat-rank-head{cursor:pointer}
.cat-toggle{border:none;background:none;color:inherit;font:inherit;font-weight:600;padding:4px 2px;min-height:36px;display:inline-flex;align-items:center;gap:6px;cursor:pointer;min-width:0;text-align:left}
.cat-toggle:hover,.cat-toggle:active,.cat-toggle:focus{background:none;box-shadow:none}
.cat-toggle .chev{display:inline-block;transition:transform .15s;color:var(--muted);flex:none}
.cat-rank-item.open .cat-toggle .chev{transform:rotate(90deg)}
.cat-detail{flex:none;text-decoration:none;color:var(--primary-dark);border:1px solid var(--line);background:var(--bg);border-radius:999px;padding:4px 11px;min-height:32px;display:inline-flex;align-items:center;font-size:12.5px;font-weight:650;white-space:nowrap}
.cat-subs{margin:0 0 10px 14px;border-left:2px solid var(--line);padding-left:10px}
.cat-sub .hbar{margin:7px 0}
.cat-sub .hbar .top{font-size:13px}
.cat-sub .hbar .bar-wrap{height:4px;margin-top:4px}
.bal-fold>summary{list-style:none;cursor:pointer;font-size:15.5px;font-weight:700;display:flex;align-items:center;gap:8px}
.bal-fold>summary::-webkit-details-marker{display:none}
.bal-fold>summary .chev{margin-left:auto;color:var(--muted);font-weight:600;font-size:13px}
.trend-hint{font-size:12.5px;color:var(--muted);margin-top:6px}
.period-nav>a{text-decoration:none;color:var(--primary-dark);font-weight:700;font-size:14.5px;background:var(--card);
  border:1px solid var(--line);border-radius:999px;padding:7px 14px;min-height:36px;display:flex;align-items:center}
.period-mid{display:flex;align-items:center;gap:6px}
.period-mid>a.period-extra{text-decoration:none;color:var(--primary-dark);font-weight:700;font-size:13.5px;
  background:var(--card);border:1px solid var(--line);border-radius:999px;padding:7px 12px;min-height:36px;
  display:flex;align-items:center;flex:none}
@media (max-width:599px){
.period-nav{gap:5px}
.period-nav>a{padding:7px 10px;font-size:13.5px}
.period-mid{gap:5px}
.period-mid>a.period-extra{padding:7px 9px}
details.month-pick>summary{padding:7px 14px}
}
details.month-pick{position:relative}
details.month-pick>summary{list-style:none;cursor:pointer;font-size:16px;font-weight:750;background:var(--card);
  border:1.5px solid var(--line);border-radius:999px;padding:7px 20px;min-height:36px;display:flex;align-items:center;gap:6px}
details.month-pick>summary::-webkit-details-marker{display:none}
.month-sheet{position:absolute;left:50%;transform:translateX(-50%);top:calc(100% + 8px);z-index:60;width:min(320px,86vw);
  background:var(--card);border:1px solid var(--line);border-radius:18px;box-shadow:0 12px 36px rgba(0,0,0,.18);padding:14px}
.month-sheet .ms-title{font-size:13px;color:var(--muted);margin:0 2px 10px;font-weight:650}
.month-grid{display:grid;grid-template-columns:repeat(4,1fr);gap:8px}
.month-grid a{text-decoration:none;text-align:center;color:var(--ink);border:1.5px solid var(--line);border-radius:999px;
  padding:8px 0;font-size:14px;font-weight:600;min-height:36px;display:flex;align-items:center;justify-content:center}
.month-grid a.on{background:var(--primary);border-color:var(--primary);color:#fff}
.month-grid a.all{grid-column:1/-1}
.cp-backdrop{position:fixed;inset:0;background:rgba(15,23,42,.38);z-index:90}
.cp-backdrop[hidden],.custom-panel[hidden],.custom-panel .cp-dates[hidden]{display:none}
.custom-panel{position:fixed;left:50%;top:16%;transform:translateX(-50%);z-index:91;width:min(420px,92vw);
  background:var(--card);border:1px solid var(--line);border-radius:18px;padding:14px 16px;box-shadow:0 16px 44px rgba(0,0,0,.22)}
.custom-panel .cp-title{font-size:13px;color:var(--muted);font-weight:650;margin:2px 0 8px}
.custom-panel .cp-row{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin-bottom:10px}
.custom-panel .cp-row.range{grid-template-columns:repeat(4,1fr)}
.custom-panel .cp-row a{text-decoration:none;text-align:center;color:var(--ink);background:var(--bg);
  border-radius:12px;padding:9px 0;font-size:14.5px;font-weight:600;min-height:38px;display:flex;align-items:center;justify-content:center}
.custom-panel .cp-row a.on{background:var(--primary);color:#fff}
.custom-panel .cp-dates{display:flex;gap:8px;align-items:center;flex-wrap:wrap}
.custom-panel .cp-dates input{flex:1;min-width:120px;margin:0}
.custom-panel .cp-dates button{flex:none}
.period-mid .period-label{font-weight:750;font-size:14px;background:var(--card);border:1.5px solid var(--line);
  border-radius:999px;padding:7px 14px;min-height:36px;display:flex;align-items:center;white-space:nowrap}
.pend-card{display:flex;align-items:center;gap:12px;background:var(--card);border:1px solid var(--line);
  border-radius:18px;padding:16px;margin:12px 0;box-shadow:var(--shadow);text-decoration:none;color:var(--ink)}
.pend-card .ic{width:40px;height:40px;border-radius:12px;flex:none;display:flex;align-items:center;
  justify-content:center;color:#fff;font-size:16px;font-weight:700;background:#c7000b}
.pend-card .mid{flex:1;min-width:0}
.pend-card .nm{font-weight:650;font-size:15.5px}
.pend-card .sub{color:var(--muted);font-size:13px;margin-top:1px}
.pend-card .amt{font-size:19px;font-weight:750;font-variant-numeric:tabular-nums;flex:none}
.pend-card .chev{color:#b6bcc6;font-size:19px;flex:none}
.edit-link{flex:none;font-size:13.5px;font-weight:650;color:var(--primary-dark);text-decoration:none;
  border:1.5px solid var(--line);border-radius:999px;padding:6px 12px;background:var(--card)}
.add-card{background:var(--card);border:1px solid var(--line);border-radius:16px;padding:14px 16px;
  margin:0 0 12px;box-shadow:var(--shadow)}
.add-card .inline-form{display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.add-card .inline-form input,.add-card .inline-form select{flex:1;min-width:120px;width:auto;margin:0}
.add-card .inline-form button{flex:none}
.warn-note{background:#fff7ed;border:1px solid #fed7aa;color:#9a3412;border-radius:12px;
  padding:10px 13px;font-size:13.5px;line-height:1.55;margin:10px 0}
html[data-mode="dark"] .warn-note{background:#2a1a08;border-color:#5b3a12;color:#fdba74}
.err-bar{background:#fee2e2;color:#991b1b;border:1px solid #fecaca;border-radius:12px;
  padding:11px 14px;margin:10px 0;font-size:14.5px;font-weight:600}
html[data-mode="dark"] .err-bar{background:#3a1212;color:#fca5a5;border-color:#5b1d1d}
details.acct-fold{background:var(--card);border:1px solid var(--line);border-radius:16px;
  overflow:hidden;box-shadow:var(--shadow);margin:0 0 10px}
details.acct-fold>summary{display:flex;align-items:center;gap:8px;padding:14px;font-weight:700;
  font-size:15.5px;cursor:pointer;list-style:none}
details.acct-fold>summary::-webkit-details-marker{display:none}
details.acct-fold>summary .cnt{color:var(--muted);font-weight:400;font-size:13px}
details.acct-fold>summary .chev{margin-left:auto;color:var(--muted);transition:transform .15s}
details.acct-fold[open]>summary .chev{transform:rotate(180deg)}
details.acct-fold .app-row{border-top:1px solid var(--line);border-bottom:none;border-radius:0}
.trash-row .ops{display:flex;gap:8px;flex:none}
.trash-row a.mid{text-decoration:none;color:var(--ink);display:block}
.trash-detail-row{display:flex;justify-content:space-between;gap:16px;padding:10px 0;border-bottom:1px solid var(--line)}
.trash-detail-row .v{color:var(--muted);text-align:right;word-break:break-all}
.trash-row .ops button{padding:8px 14px;min-height:38px;font-size:14px}
.mig-form select{margin:4px 0 10px}
.acct-edit-grid{display:grid;grid-template-columns:1fr 1fr;gap:12px 10px;align-items:start}
.acct-edit-grid>div{min-width:0}
.acct-edit-grid label{display:block;font-size:12.5px;line-height:18px;height:18px;
  color:var(--muted);margin-bottom:4px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.acct-edit-grid input,.acct-edit-grid select{width:100%;height:44px;min-height:44px;
  margin:0;box-sizing:border-box}
.acct-edit-grid .span2{grid-column:1/-1}
.acct-switches{margin:14px 0 4px;border-bottom:1px solid var(--line)}
.switch-row{display:flex;align-items:center;justify-content:space-between;padding:10px 2px;
  border-top:1px solid var(--line);font-size:15px;cursor:pointer}
.btn-outline{background:var(--card);color:var(--primary-dark);border:1.5px solid var(--line)}
.rb-row{gap:10px}
.rb-row input[type="checkbox"]{width:22px;height:22px;flex:none;accent-color:var(--primary);margin:0}
.rb-row .mid{text-decoration:none;color:var(--ink)}
.rb-row .amt{flex:none;text-align:right;font-weight:700;font-variant-numeric:tabular-nums}
.rb-row .amt .st{display:block;font-size:11.5px;color:#c7000b;font-weight:600;margin-top:2px}

/* ===== 按月账单：账户列表优先 ===== */
.bill-nav{gap:8px}
.bill-nav a{flex:none}
.bill-ym{flex:1;display:flex;justify-content:center;margin:0}
.bill-ym select{width:auto;min-width:128px;min-height:40px;border-radius:999px;
  padding:6px 14px;font-size:15.5px;font-weight:700;text-align:center;margin:0}
.bill-row .abadge{width:34px;height:34px;font-size:15px;margin-right:0}
.bill-row .sub{white-space:normal}
.bill-amt{flex:none;text-align:right;font-variant-numeric:tabular-nums}
.bill-amt .main{display:block;font-weight:700;font-size:15px}
.bill-amt .sub{display:block;color:var(--muted);font-size:12.5px;margin-top:1px}
.bill-refund{display:block;color:var(--muted);font-size:12px;font-weight:400}
details.bill-fold{margin-top:12px}
.bill-filter{display:grid;grid-template-columns:1fr 1fr;gap:0 12px;padding:4px 14px 14px}
.bill-filter label{margin-top:10px}
.bill-filter input,.bill-filter select{width:100%;margin:0}
.bill-filter button{margin-top:16px;width:100%}
@media (max-width:420px){.bill-filter{grid-template-columns:1fr}}
.bill-sum{padding:16px}
.bill-period{display:flex;flex-wrap:wrap;align-items:baseline;gap:4px 8px;color:var(--muted);font-size:13px;margin-bottom:12px}
.bill-period .per{font-weight:600;color:var(--ink);font-size:14px}
.bill-period .rng{font-variant-numeric:tabular-nums;white-space:nowrap}
.bill-metrics{display:grid;grid-template-columns:1fr 1fr;gap:10px}
.bill-metrics .m{background:var(--bg);border:1px solid var(--line);border-radius:14px;padding:10px 12px;min-width:0}
.bill-metrics .k{display:block;color:var(--muted);font-size:12.5px;margin-bottom:2px}
.bill-metrics .v{display:block;font-weight:700;font-size:17px;font-variant-numeric:tabular-nums;white-space:nowrap}
.bill-metrics .v.inc{color:var(--orange)}
.bill-metrics .n{display:block;color:var(--muted);font-size:12px;margin-top:2px}
@media (min-width:600px){.bill-metrics{grid-template-columns:repeat(4,1fr)}}
/* 明细卡紧凑版：整卡可点查看，改是右上角小图标（删除只在详情页），不单独占行 */
.rec-card{cursor:pointer;padding:10px 12px;margin:7px 0;gap:10px;align-items:flex-start;border-radius:14px}
.rec-card .dot{width:36px;height:36px;font-size:15px;margin-top:1px}
.rec-card .cat{line-height:1.3}
.rec-card .sub{font-size:12.5px;margin-top:1px;line-height:1.35}
.rec-card .amt .v{font-size:16.5px;line-height:1.25}
.rec-card .amt .d{margin-top:1px}
.ops{display:flex;gap:2px;justify-content:flex-end}
.rec-card .ops{margin:-5px -5px 1px 0}
.ops a.icon-btn{width:32px;height:32px;display:inline-flex;align-items:center;justify-content:center;
  border-radius:8px;color:var(--muted);text-decoration:none;flex:none}
.ops a.icon-btn svg{width:16px;height:16px;display:block}
.ops a.icon-btn.edit,.ops a.icon-btn.copy{color:var(--muted);opacity:.38;transition:opacity .15s,color .15s}
.ops a.icon-btn.edit:hover,.ops a.icon-btn.edit:focus-visible,.ops a.icon-btn.edit:active,.ops a.icon-btn.copy:hover,.ops a.icon-btn.copy:focus-visible,.ops a.icon-btn.copy:active{color:var(--ink);opacity:.9}
.ops a.icon-btn:active{background:rgba(120,130,145,.16)}
.ops a.icon-btn.del{color:var(--red)}
td.ops-cell{white-space:nowrap;text-align:right}
td.ops-cell .ops{justify-content:flex-end}
.rb-row{padding:9px 12px;min-height:52px;gap:8px}
.rb-row .ops{margin:-4px -4px -4px 0;align-self:flex-start}
.rb-tag{display:inline-block;font-weight:800;font-size:12px;line-height:1.5;padding:0 7px;
  border-radius:999px;color:#b45309;background:rgba(245,158,11,.16);vertical-align:1px}
.rb-tag.done{color:var(--primary-dark);background:rgba(120,130,145,.14)}
.rb-row .amt .st{font-weight:800}
.rb-row:target{background:rgba(245,158,11,.14)}
.ops a.icon-btn.rb{color:#b45309}
.rec-table tbody tr,.rec-table tr[data-href]{cursor:pointer}
.rb-row{cursor:pointer}
/* 账户详情月份内明细：扁平不嵌套——月份头无卡框，记录一张列表行间分隔线 */
.acct-month-flat{background:transparent;border:none;box-shadow:none;border-radius:0;margin:18px 0 0;overflow:visible}
.acct-month-flat .acct-group-head{padding:4px 2px 10px}
.acct-recs{background:var(--card);border:1px solid var(--line);border-radius:16px;overflow:hidden;padding:0}
.acct-recs .rec-card{margin:0;border:none;border-top:1px solid var(--line);border-radius:0;box-shadow:none;background:transparent;padding:10px 12px}
.acct-recs .rec-card:first-child{border-top:none}


/* ===== 搜索页：筛选卡片 / 类别提示条 / 分页胶囊 ===== */
.search-filter{background:var(--card);border:1px solid var(--line);border-radius:18px;
  padding:14px 16px;margin:12px 0;box-shadow:var(--shadow)}
.search-filter .row{margin:0}
.search-filter label{font-size:12.5px;color:var(--muted);font-weight:600}
.search-filter input,.search-filter select{border-radius:12px;background:var(--bg)}
.search-actions{display:flex;gap:8px;align-items:flex-end}
.search-actions button{flex:1}
.search-actions a{flex:1;text-align:center;text-decoration:none}
.cat-filter-bar{display:flex;align-items:center;flex-wrap:wrap;gap:8px;
  background:var(--card);border:1px solid var(--line);border-left:4px solid var(--primary);
  border-radius:14px;padding:10px 14px;margin:12px 0;color:var(--muted);font-size:13.5px}
.cat-filter-bar .cat-chip{background:var(--primary);color:#fff;border-radius:999px;
  padding:3px 12px;font-weight:700;font-size:13px}
.cat-filter-bar a{margin-left:auto;color:var(--primary-dark);font-weight:700;text-decoration:none;
  border:1.5px solid var(--line);border-radius:999px;padding:5px 14px;background:var(--card)}
.cat-filter-bar a:hover{border-color:var(--primary);color:var(--primary-dark)}
.search-summary{background:var(--card);border:1px solid var(--line);border-radius:14px;
  padding:10px 14px;margin:12px 0;color:var(--muted);font-size:13.5px}
.cat-filter-bar .search-summary{flex:1 1 100%;border:0;border-top:1px solid var(--line);
  border-radius:0;padding:10px 0 2px;margin:2px 0 0;background:transparent}
.search-summary-grid{display:grid;grid-template-columns:repeat(4,1fr);gap:8px 12px}
.search-summary-grid .k{display:block;font-size:12px;color:var(--muted)}
.search-summary-grid .v{display:block;font-size:16px;font-weight:800;color:var(--ink);
  font-variant-numeric:tabular-nums;white-space:nowrap}
.search-summary-grid .v.inc{color:var(--amt-inc)}
.search-summary-grid .v.exp{color:var(--amt-exp)}
.search-summary-note{margin-top:8px;font-size:12.5px;color:var(--muted);
  font-variant-numeric:tabular-nums}
.search-summary-note b{color:var(--amt-neu);font-weight:700}
@media (max-width:599px){.search-summary-grid{grid-template-columns:repeat(2,1fr)}}
/* 搜索筛选区分设备压缩：手机两列紧凑，平板两列限宽按钮，电脑一排 */
@media (max-width:599px){
  .search-filter{padding:10px 12px;margin:8px 0;border-radius:14px}
  .search-filter .row{gap:6px 8px}
  .search-filter .row>div{flex:1 1 calc(50% - 4px);min-width:0}
  .search-filter label{margin:0 0 2px;font-size:12px;line-height:1.25}
  .search-filter input,.search-filter select{min-height:38px;height:38px;
    padding:6px 9px;margin:0;border-radius:10px}
  .search-filter .search-actions{flex:1 1 100%;gap:8px}
  .search-actions button,.search-actions a{min-height:38px;height:38px;
    padding:7px 14px;font-size:15px;display:flex;align-items:center;justify-content:center}
  .search-summary,.cat-filter-bar{padding:8px 10px;margin:8px 0}
  .cat-filter-bar .search-summary{padding:8px 0 0}
  .search-summary-grid{gap:6px 10px}
  .search-summary-grid .v{font-size:15px}
  .search-summary-note{margin-top:6px}
}
@media (min-width:600px) and (max-width:899px){
  .search-filter{padding:12px 14px;margin:10px 0}
  .search-filter .row{gap:8px 10px}
  .search-filter .row>div{flex:1 1 calc(50% - 5px);min-width:0}
  .search-filter label{margin:0 0 3px}
  .search-filter input,.search-filter select{min-height:42px;height:42px;margin:0}
  .search-filter .search-actions{flex:1 1 100%;justify-content:flex-end}
  .search-actions button,.search-actions a{flex:0 1 160px;max-width:160px;
    min-height:42px;height:42px;padding:8px 18px;
    display:flex;align-items:center;justify-content:center}
}
@media (min-width:900px){
  .search-filter{padding:12px 16px;margin:10px 0}
  .search-filter .row{gap:8px 12px;flex-wrap:nowrap}
  .search-filter .row>div{min-width:0}
  .search-filter .row>div:nth-child(1){flex:2 1 0}
  .search-filter .row>div:nth-child(2),
  .search-filter .row>div:nth-child(3),
  .search-filter .row>div:nth-child(4){flex:1 1 0}
  .search-filter label{margin:0 0 3px}
  .search-filter input,.search-filter select{min-height:40px;height:40px;margin:0}
  .search-filter .search-actions{flex:0 0 auto;align-self:flex-end}
  .search-actions button,.search-actions a{flex:0 0 112px;width:112px;max-width:112px;
    min-height:40px;height:40px;padding:8px 14px;
    display:flex;align-items:center;justify-content:center}
}
.search-pager{display:flex;align-items:center;flex-wrap:wrap;gap:8px;margin:12px 0}
.search-pager a{display:inline-flex;align-items:center;min-height:36px;padding:6px 16px;
  border:1.5px solid var(--line);border-radius:999px;background:var(--card);
  color:var(--primary-dark);font-weight:700;font-size:13.5px;text-decoration:none}
.search-pager a:hover{border-color:var(--primary);background:var(--primary);color:#fff}
.search-pager .pager-now{display:inline-flex;align-items:center;min-height:36px;padding:6px 14px;
  border-radius:999px;background:var(--primary);color:#fff;font-weight:700;font-size:13.5px;
  font-variant-numeric:tabular-nums}
.search-pager .pager-meta{display:inline-flex;align-items:center;min-height:36px;padding:6px 14px;
  border-radius:999px;background:var(--bg);color:var(--muted);font-size:13px;
  font-variant-numeric:tabular-nums}

/* ===== 金额配色（设置→外观配色切换，localStorage bk-amt） =====
   默认 cn：收入红 / 支出黑；classic：支出红 / 收入绿；
   exp-green：支出绿 / 收入红。转账借贷蓝 / 退款青。不随主题主色变。 */
:root{--amt-exp:#1f2937;--amt-inc:#d92d20;--amt-neu:#2563eb;--amt-refund:#0e7490}
html[data-amt="classic"]{--amt-exp:#d92d20;--amt-inc:#12805c;--amt-neu:#2563eb;--amt-refund:#0e7490}
html[data-amt="exp-green"]{--amt-exp:#12805c;--amt-inc:#d92d20;--amt-neu:#2563eb;--amt-refund:#0e7490}
html[data-mode="dark"]{--amt-exp:#e5e7eb;--amt-inc:#ff8a75;--amt-neu:#93c5fd;--amt-refund:#2dd4bf}
html[data-mode="dark"][data-amt="classic"]{--amt-exp:#ff8a75;--amt-inc:#4ade80;--amt-neu:#93c5fd;--amt-refund:#2dd4bf}
html[data-mode="dark"][data-amt="exp-green"]{--amt-exp:#4ade80;--amt-inc:#ff8a75;--amt-neu:#93c5fd;--amt-refund:#2dd4bf}
/* 明细类别标题一起变色（设置开关，localStorage bk-amt-cat，默认关） */
html[data-amt-cat="1"] .amt-cat-title.exp{color:var(--amt-exp)}
html[data-amt-cat="1"] .amt-cat-title.inc{color:var(--amt-inc)}
html[data-amt-cat="1"] .amt-cat-title.neu{color:var(--amt-neu)}
html[data-amt-cat="1"] .amt-cat-title.refund{color:var(--amt-refund)}

/* ===== 信用卡还款看板 ===== */
.card-board{display:flex;flex-direction:column;gap:12px;margin:12px 0}
.cc-card{display:block;background:var(--card);border:1px solid var(--line);border-radius:18px;
  padding:14px 16px;box-shadow:var(--shadow);text-decoration:none;color:var(--ink)}
.cc-head{display:flex;align-items:center;gap:10px}
.cc-head .nm{font-weight:650;font-size:16px;flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.cc-set{flex:none;font-size:12.5px;font-weight:700;color:var(--muted);border:1px solid var(--line);border-radius:999px;padding:3px 10px;text-decoration:none;background:var(--card)}
.cc-card{cursor:pointer}
.cc-status{flex:none;font-size:12.5px;font-weight:800;border-radius:999px;padding:3px 10px}
.cc-status.unpaid{background:#fee2e2;color:#b91c1c}
.cc-status.partial{background:#ffedd5;color:#c2410c}
.cc-status.paid{background:#dcfce7;color:#166534}
.cc-status.none{background:rgba(120,130,145,.14);color:var(--muted)}
html[data-mode="dark"] .cc-status.unpaid{background:#3b1113;color:#fca5a5}
html[data-mode="dark"] .cc-status.partial{background:#3a2208;color:#fdba74}
html[data-mode="dark"] .cc-status.paid{background:#12351f;color:#86efac}
.cc-due{margin:10px 0 2px;font-size:14px;color:var(--muted);line-height:1.55}
.cc-due b{font-size:21px;font-variant-numeric:tabular-nums}
.cc-days{font-weight:800}
.cc-days.hot{color:#dc2626}.cc-days.warm{color:#ea580c}.cc-days.ok{color:var(--muted);font-weight:600}
/* 排序切换按钮（按还款日 / 按年费到期日）：用主题变量，深浅主题自动适配 */
#cardSortBtn{background:var(--card);color:var(--primary-dark);border:1.5px solid var(--line)}
#cardSortBtn:hover{background:var(--card);border-color:var(--primary);opacity:1}
.cc-grid{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin-top:10px;
  border-top:1px solid var(--line);padding-top:10px}
.cc-grid .k{font-size:12px;color:var(--muted)}
.cc-grid .v{font-size:15px;font-weight:700;font-variant-numeric:tabular-nums;margin-top:1px}
.cc-grid .sub{font-size:11.5px;color:var(--muted)}
@media (max-width:560px){.cc-grid{grid-template-columns:repeat(2,1fr)}}
.amt-preview{font-variant-numeric:tabular-nums;font-weight:700;font-size:14px;white-space:nowrap}
.rec-card .amt .v.exp,tr.exp td.num,.stat-card .v.exp,.bill-metrics .v.exp,.amt-exp{color:var(--amt-exp)}
.rec-card .amt .v.inc,tr.inc td.num,.stat-card .v.inc,.bill-metrics .v.inc,.amt-inc{color:var(--amt-inc)}
.rec-card .amt .v.neu,tr.neu td.num,.bill-metrics .v.neu,.amt-neu{color:var(--amt-neu)}
.rec-card .amt .v.refund,tr.refund td.num,.amt-refund{color:var(--amt-refund)}
.bill-amt .main.exp{color:var(--amt-exp)}.bill-amt .main.inc{color:var(--amt-inc)}
.bill-amt .main.neu{color:var(--amt-neu)}
.pend-card .amt,.rb-row .amt{color:var(--amt-exp)}
.bar.exp{background:var(--amt-exp)}.bar.inc{background:var(--amt-inc)}
/* 触摸后 :hover 会粘住：胶囊未选中保持白底深字，选中统一主题底白字，避免深底深字看不见 */
.chip:hover,.cat-cell:hover,.field-tab:hover{background:var(--card);color:var(--ink);border-color:var(--primary)}
.chip.on,.cat-cell.on,.field-tab.on,#tagsChips .chip.on,#reimburseChips .chip.on{background:var(--primary);border-color:var(--primary);color:#fff;font-weight:600}
.chip.on:hover,.cat-cell.on:hover,.field-tab.on:hover,#tagsChips .chip.on:hover,#reimburseChips .chip.on:hover{background:var(--primary);border-color:var(--primary);color:#fff}
.field-tab[data-f="→"]:hover{background:none;border-color:transparent;color:var(--muted)}
.hist-row{display:flex;gap:8px;align-items:flex-start;padding:9px 0;border-bottom:1px solid var(--line);font-size:13.5px}
.hist-row:last-child{border-bottom:none}
.hist-row .hm{flex:1;min-width:0;line-height:1.5;word-break:break-all}
.hist-row .ht{color:var(--muted);font-size:12px}
.hist-row .old{color:var(--muted);text-decoration:line-through}
.hist-restore{flex:none;padding:4px 10px;min-height:30px;font-size:12.5px}
.hist-current{display:inline-block;margin-left:6px;padding:0 7px;border-radius:999px;background:var(--primary-soft,var(--card));color:var(--primary);border:1px solid var(--primary);font-size:11px;line-height:18px;vertical-align:1px}

"""

def tabbar(cur):
    """底部 Tab 栏：账户 / 计划 / 中央 + / 报表 / 我的。"""
    def item(tab, href, label, icon):
        cls = "tab cur" if tab == cur else "tab"
        return f'<a class="{cls}" href="{href}">{icon}<span>{label}</span></a>'
    home = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
            'stroke-linecap="round" stroke-linejoin="round"><path d="M3 11l9-8 9 8"/>'
            '<path d="M5 10v10h5v-6h4v6h5V10"/></svg>')
    wallet = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
              'stroke-linecap="round"><rect x="3" y="6" width="18" height="13" rx="2.5"/>'
              '<path d="M3 10.5h18"/></svg>')
    chart = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
             'stroke-linecap="round"><path d="M5 20v-6"/><path d="M11 20V6"/>'
             '<path d="M17 20v-9"/><path d="M3 20h18"/></svg>')
    person = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
              'stroke-linecap="round"><circle cx="12" cy="8" r="3.6"/>'
              '<path d="M5 20c1-3.6 3.8-5 7-5s6 1.4 7 5"/></svg>')
    add_cls = "tab-add cur" if cur == "add" else "tab-add"
    return ('<nav class="tabbar"><div class="tabbar-in">'
            + item("month", "/month", "明细", home)
            + item("accounts", "/accounts", "账户", wallet)
            + f'<a class="{add_cls}" href="/add"><span class="plus">+</span></a>'
            + item("stats", "/stats", "统计", chart)
            + item("settings", "/settings", "设置", person)
            + "</div></nav>")


KEEP_JS = '<script>(function(){try{\nvar key=location.pathname+location.search;\nvar ds=document.querySelectorAll("details[data-keep]");\nvar saved={};try{saved=JSON.parse(sessionStorage.getItem("bk-open:"+key)||"{}")}catch(e){}\nds.forEach(function(d){var id=d.getAttribute("data-keep");\n  if(id in saved)d.open=!!saved[id];\n  d.addEventListener("toggle",function(){saved[id]=d.open;\n    try{sessionStorage.setItem("bk-open:"+key,JSON.stringify(saved))}catch(e){}});});\ndocument.addEventListener("click",function(e){\n  var t=e.target.closest(".rec-card,.rb-row,tr[data-href],a[href^=\'/record\'],a[href^=\'/edit\']");\n  if(t){try{sessionStorage.setItem("bk-scroll:"+key,JSON.stringify({y:window.scrollY,t:Date.now()}))}catch(e){}}\n  if(location.pathname==="/stats"){var sw=e.target.closest("a[href]");\n    if(sw){try{var u=new URL(sw.href);\n      if(u.pathname===location.pathname)sessionStorage.setItem("bk-scroll:"+u.pathname+u.search,JSON.stringify({y:window.scrollY,t:Date.now(),keep:1}))}catch(e){}}}},true);\ndocument.addEventListener("change",function(e){\n  if(location.pathname!=="/stats")return;\n  var f=e.target.closest&&e.target.closest("form.topbar-pill-form");\n  if(!f||(f.method||"get").toLowerCase()!=="get")return;\n  try{var q=new URLSearchParams(new FormData(f)).toString();\n    sessionStorage.setItem("bk-scroll:"+location.pathname+(q?"?"+q:""),JSON.stringify({y:window.scrollY,t:Date.now(),keep:1}))}catch(err){}},true);\nvar nav=(performance.getEntriesByType&&performance.getEntriesByType("navigation")[0])||{};\nvar back=nav.type==="back_forward"||/\\/(record|edit)(\\?|$)/.test(document.referrer||"");\ntry{var sc=JSON.parse(sessionStorage.getItem("bk-scroll:"+key)||"null");\n  if(sc&&Date.now()-sc.t<1800000&&(back||sc.keep)){sessionStorage.removeItem("bk-scroll:"+key);\n    requestAnimationFrame(function(){window.scrollTo(0,sc.y)});}}catch(e){}\n}catch(e){}})();</script>'


# 界面抛光第一批 JS（2026-12-28）：保存锁定防连点、删除淡出、错误抖动定位
POLISH_JS = """<script>(function(){try{
window.bkShake=function(el){if(!el)return;el.classList.remove("shake");
  void el.offsetWidth;el.classList.add("shake");
  setTimeout(function(){el.classList.remove("shake")},400);};
document.addEventListener("submit",function(e){
  var f=e.target;if(!f||f.tagName!=="FORM")return;
  var act=f.getAttribute("action")||"";
  if(f.id==="addForm"||f.id==="editForm"){
    if(f.dataset.saving){e.preventDefault();return;}
    // 校验未过时表单自己的 submit 处理会 preventDefault；延一拍确认真提交再锁定
    setTimeout(function(){
      if(e.defaultPrevented||f.dataset.saving)return;f.dataset.saving="1";
      f.querySelectorAll('button[type="submit"],.kb-save,.kb-again').forEach(function(b){
        b.disabled=true;b.classList.add("saving");
        if(b.classList.contains("kb-save"))b.textContent="保存中…";});
      ["sysKbSave","sysKbAgain"].forEach(function(id){
        var b=document.getElementById(id);if(b)b.disabled=true;});
    },0);
    return;
  }
  if(act==="/delete"&&!f.dataset.leaving){
    e.preventDefault();f.dataset.leaving="1";
    var host=f.closest(".toast,.rec-card,tr")||f;
    host.classList.add("leaving");
    setTimeout(function(){f.submit();},200);
  }
},true);
// 金额飞入明细（app-craft-pro 思路，2026-12-28）：记完跳回明细时，
// 金额胶囊从提示卡飞到新记录那一行，落点高亮；找不到行就跳过，不挡操作
var _toast=document.getElementById("savedToast");
if(_toast&&!window.matchMedia("(prefers-reduced-motion: reduce)").matches){
  var _view=_toast.querySelector('a[href^="/record?id="]');
  var _amt=_toast.querySelector(".t-msg b");
  if(_view&&_amt){
    var _uid=_view.getAttribute("href").split("id=")[1];
    var _row=document.querySelector('a.rec-card[href*="id='+_uid+'"],.rec-card[data-id="'+_uid+'"]');
    if(!_row){document.querySelectorAll("a.rec-card").forEach(function(c){
      if(c.getAttribute("href")&&c.getAttribute("href").indexOf(_uid)>=0)_row=c;});}
    if(_row){
      var _r1=_amt.getBoundingClientRect(),_r2=_row.getBoundingClientRect();
      if(_r2.top>0&&_r2.top<window.innerHeight){
        var _chip=document.createElement("div");_chip.className="fly-chip";
        _chip.textContent=_amt.textContent;
        _chip.style.left=_r1.left+"px";_chip.style.top=_r1.top+"px";
        document.body.appendChild(_chip);
        _chip.animate([
          {transform:"translate(0,0) scale(1)",opacity:1},
          {transform:"translate("+(_r2.left+14-_r1.left)+"px,"+(_r2.top+10-_r1.top)+"px) scale(.82)",opacity:.9}
        ],{duration:520,easing:"cubic-bezier(.22,.9,.3,1)"}).onfinish=function(){
          _chip.remove();_row.classList.add("just-saved");};
      }else{_row.classList.add("just-saved");}
    }
  }
}
}catch(e){}})();</script>"""


# 弹层返回守卫：弹窗打开时 pushState 加一层，返回键先关弹窗不退出页面；
# 手动关弹窗时同步 history.back，避免返回栈错乱。全站统一观察 .sheet 等弹层。
SHEET_BACK_JS = '<script>(function(){try{\n' \
'var SEL=".sheet,#catSheet,#bkImgViewer,#customPanel,details.month-pick,.fixed-panel";\n' \
'var stack=[],suppress=0;\n' \
'function isOpen(el){if(el.tagName==="DETAILS")return !!el.open;' \
'if(el.classList&&el.classList.contains("fixed-panel"))return el.style.overflowY==="auto";' \
'return !el.hidden&&el.style.display!=="none";}\n' \
'function closeEl(el){el.dataset.bkOvPop="1";' \
'if(el.tagName==="DETAILS"){el.removeAttribute("open");return;}' \
'if(el.classList&&el.classList.contains("fixed-panel")){el.style.overflowY="hidden";' \
'var b=el.querySelector(".fit-all-btn");if(b)b.textContent="全部";return;}' \
'if(el.id==="bkImgViewer"){el.style.display="none";document.body.style.overflow="";' \
'var im=document.getElementById("bkImgBig");if(im)im.removeAttribute("src");return;}' \
'if(el.id==="customPanel"){el.hidden=true;var bk=document.getElementById("cpBackdrop");if(bk)bk.hidden=true;return;}' \
'el.style.display="none";}\n' \
'function scan(el,init){if(!el.matches||!el.matches(SEL))return;' \
'var open=isOpen(el),was=el.dataset.bkOvOpen==="1";' \
'if(open&&!was){el.dataset.bkOvOpen="1";if(init)return;stack.push(el);' \
'try{history.pushState({bkOv:1},"",location.href);}catch(e){}}\n' \
'else if(!open&&was){el.dataset.bkOvOpen="";var i=stack.indexOf(el);if(i>=0)stack.splice(i,1);' \
'if(el.dataset.bkOvPop){delete el.dataset.bkOvPop;return;}' \
'if(i>=0&&history.state&&history.state.bkOv){try{history.replaceState(null,"",location.href);}catch(e){}}}}\n' \
'document.querySelectorAll(SEL).forEach(function(el){scan(el,true);});\n' \
'var mo=new MutationObserver(function(ms){ms.forEach(function(m){scan(m.target,false);});});\n' \
'mo.observe(document.body,{subtree:true,attributes:true,attributeFilter:["style","hidden","open"]});\n' \
'window.addEventListener("popstate",function(e){' \
'if(suppress>0){suppress--;return;}' \
'for(var i=stack.length-1;i>=0;i--){if(isOpen(stack[i])){closeEl(stack[i]);return;}}' \
'if(!(e.state&&e.state.bkOv))history.back();});\n' \
'}catch(e){}})();</script>'


def saved_toast(recs, uid):
    """记完一笔后的提示卡：摘要 + 撤销（进回收站）+ 再记一笔 + 查看，8 秒自动消失。"""
    r = next((x for x in recs if x["uuid"] == uid), None) if uid else None
    if not r:
        return ""
    _cat = "/".join(x for x in (r.get("cat1"), r.get("cat2")) if x)
    _desc = " ".join(x for x in (effective_type(r), _cat, r.get("merchant") or "") if x)
    return ('<div class="toast" id="savedToast"><span class="t-check">✓</span>'
            '<div class="t-msg">已记 '
            f'{esc(_desc)} <b>¥{money(r["amount"])}</b></div>'
            '<form method="post" action="/delete">'
            f'<input type="hidden" name="id" value="{esc(uid)}">'
            '<input type="hidden" name="interest_action" value="both">'
            f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
            '<button type="submit">撤销</button></form>'
            '<a href="/add">再记</a>'
            f'<a class="t-main" href="/record?id={esc(uid)}">查看</a></div>'
            '<script>setTimeout(function(){var t=document.getElementById("savedToast");'
            'if(t){t.classList.add("leaving");setTimeout(function(){t.remove();},220);}},8000);</script>')


# 快速搜索面板 + 金额滚动（借鉴 cmdk / number-flow，2026-12-24，原生实现）
QK_JS = """<div class="qk-mask" id="qkMask"><div class="qk">
<input id="qkInput" placeholder="搜账目、商家、备注…（回车搜索）" autocomplete="off">
<div class="qk-list" id="qkList"></div>
<div class="qk-foot"><span>↑↓ 选择</span><span>↵ 打开</span><span>esc 关闭</span>
<span style="margin-left:auto">Ctrl/⌘ K 随时唤起</span></div></div></div>
<script>(function(){
var mask=document.getElementById("qkMask"),inp=document.getElementById("qkInput"),
    list=document.getElementById("qkList"),sel=0,items=[];
var PAGES=[["记一笔","/add","新建记录"],["明细","/month","本月流水"],
["统计","/stats","分类与趋势"],["账户","/accounts","余额与信用卡"],
["按账单月","/billing","账单周期"],["报销管理","/reimburse","待报销/已报销"],
["搜索","/search","高级筛选"]];
function render(){
  var q=inp.value.trim();items=[];
  if(q)items.push(["搜索「"+q+"」","/search?q="+encodeURIComponent(q),"全部账本"]);
  PAGES.forEach(function(p){if(!q||p[0].indexOf(q)!==-1)items.push(p);});
  if(sel>=items.length)sel=0;
  list.innerHTML=items.map(function(p,i){
    return '<a class="qk-item'+(i===sel?" sel":"")+'" href="'+p[1]+'">'+
      p[0].replace(/</g,"&lt;")+'<span class="sub">'+p[2]+"</span></a>";}).join("");
}
function open(){mask.classList.add("on");inp.value="";sel=0;render();
  setTimeout(function(){inp.focus();},30);}
function close(){mask.classList.remove("on");}
document.addEventListener("keydown",function(e){
  if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==="k"){e.preventDefault();
    mask.classList.contains("on")?close():open();return;}
  if(!mask.classList.contains("on"))return;
  if(e.key==="Escape")close();
  else if(e.key==="ArrowDown"){e.preventDefault();sel=Math.min(sel+1,items.length-1);render();}
  else if(e.key==="ArrowUp"){e.preventDefault();sel=Math.max(sel-1,0);render();}
  else if(e.key==="Enter"&&items[sel]){location.href=items[sel][1];}
});
inp.addEventListener("input",function(){sel=0;render();});
mask.addEventListener("click",function(e){if(e.target===mask)close();});
// 金额滚动：.roll-num 从 data-from 滚到 data-to（记完一笔后本月支出）
document.querySelectorAll(".roll-num").forEach(function(el){
  var from=parseFloat(el.getAttribute("data-from")),to=parseFloat(el.getAttribute("data-to"));
  if(isNaN(from)||isNaN(to)||from===to)return;
  var t0=null;
  function fmt(v){return "¥"+v.toLocaleString("zh-CN",
    {minimumFractionDigits:2,maximumFractionDigits:2});}
  function step(t){if(!t0)t0=t;var p=Math.min((t-t0)/650,1);
    p=1-Math.pow(1-p,3);el.textContent=fmt(from+(to-from)*p);
    if(p<1)requestAnimationFrame(step);}
  requestAnimationFrame(step);
});
// 明细勾选汇总：点「勾选汇总」进勾选模式，点行/卡片勾选，底部浮条出合计
(function(){
  var bar=document.createElement("div");bar.className="sel-bar";document.body.appendChild(bar);
  function fmt(v){return "¥"+v.toLocaleString("zh-CN",
    {minimumFractionDigits:2,maximumFractionDigits:2});}
  function upd(){
    var rows=document.querySelectorAll(".sel-on"),exp=0,inc=0;
    rows.forEach(function(r){exp+=parseFloat(r.dataset.exp||0);
      inc+=parseFloat(r.dataset.inc||0);});
    if(!rows.length){bar.classList.remove("on");return;}
    bar.innerHTML="<span>已选 <b>"+rows.length+"</b> 笔</span>"+
      "<span>支出 <b>"+fmt(exp)+"</b></span><span>收入 <b>"+fmt(inc)+"</b></span>"+
      "<span>净额 <b>"+fmt(inc-exp)+"</b></span>"+
      '<button type="button" id="selClear">清除</button>';
    bar.classList.add("on");
    document.getElementById("selClear").onclick=function(){
      document.querySelectorAll(".sel-on").forEach(function(r){
        r.classList.remove("sel-on");});upd();};
  }
  document.addEventListener("click",function(e){
    if(e.target.closest(".range-toggle")){
      var rf=document.getElementById("rangeForm");
      if(rf){rf.hidden=!rf.hidden;
        if(!rf.hidden){var d=rf.querySelector('input[type="date"]');
          if(d&&!d.value)d.value=new Date().toISOString().slice(0,10);}}
      return;}
    var tg=e.target.closest(".sel-toggle");
    if(tg){document.body.classList.toggle("sel-mode");
      if(!document.body.classList.contains("sel-mode")){
        document.querySelectorAll(".sel-on").forEach(function(r){
          r.classList.remove("sel-on");});upd();}
      return;}
    if(!document.body.classList.contains("sel-mode"))return;
    var row=e.target.closest("tr[data-sel],.rec-card[data-sel]");
    if(row){e.preventDefault();e.stopPropagation();
      row.classList.toggle("sel-on");upd();}
  },true);
})();
// 悬停气泡：data-tip 元素悬停/点按显示，自动避开屏幕边缘
(function(){
  var tip=document.createElement("div");tip.className="tip";document.body.appendChild(tip);
  function show(el){
    tip.textContent=el.getAttribute("data-tip");tip.classList.add("on");
    var r=el.getBoundingClientRect();
    var x=Math.min(Math.max(r.left+r.width/2-tip.offsetWidth/2,8),
                   innerWidth-tip.offsetWidth-8);
    var y=r.top-tip.offsetHeight-8;if(y<8)y=r.bottom+8;
    tip.style.left=x+"px";tip.style.top=y+"px";
  }
  document.addEventListener("mouseover",function(e){
    var el=e.target.closest("[data-tip]");if(el)show(el);});
  document.addEventListener("mouseout",function(e){
    if(e.target.closest("[data-tip]"))tip.classList.remove("on");});
})();
// 附件拖放：桌面把文件拖进记一笔/编辑页，松开挂到附件
(function(){
  var inp=document.querySelector('input[name="attach"]');if(!inp)return;
  var depth=0;
  document.addEventListener("dragenter",function(e){
    if(e.dataTransfer&&[].indexOf.call(e.dataTransfer.types,"Files")!==-1){
      depth++;document.body.classList.add("drag-file");}});
  document.addEventListener("dragleave",function(){
    if(--depth<=0){depth=0;document.body.classList.remove("drag-file");}});
  document.addEventListener("dragover",function(e){e.preventDefault();});
  document.addEventListener("drop",function(e){
    e.preventDefault();depth=0;document.body.classList.remove("drag-file");
    if(!e.dataTransfer||!e.dataTransfer.files.length)return;
    try{inp.files=e.dataTransfer.files;}catch(err){return;}
    inp.dispatchEvent(new Event("change",{bubbles:true}));
    var blk=document.getElementById("fieldAttach");
    if(blk)blk.style.display="";
  });
})();
// 拖拽排序：[data-drag-group] 容器内 [draggable] 互相拖，松手 POST 新顺序
(function(){
  document.querySelectorAll("[data-drag-group]").forEach(function(box){
    var dragEl=null;
    box.querySelectorAll("[draggable]").forEach(function(el){
      el.addEventListener("dragstart",function(e){dragEl=el;
        e.dataTransfer.effectAllowed="move";});
      el.addEventListener("dragover",function(e){e.preventDefault();
        if(dragEl&&dragEl!==el)el.classList.add("drag-over");});
      el.addEventListener("dragleave",function(){el.classList.remove("drag-over");});
      el.addEventListener("drop",function(e){e.preventDefault();
        el.classList.remove("drag-over");
        if(!dragEl||dragEl===el)return;
        var r=el.getBoundingClientRect();
        box.insertBefore(dragEl,(e.clientY-r.top)>r.height/2?el.nextSibling:el);
        var names=[].map.call(box.querySelectorAll("[draggable]"),
          function(x){return x.getAttribute("data-name");});
        var fd=new FormData();
        fd.append("action",box.getAttribute("data-drag-action"));
        fd.append("kind",box.getAttribute("data-drag-kind")||"");
        fd.append("names",JSON.stringify(names));
        fetch(location.pathname,{method:"POST",body:fd}).then(function(){
          location.reload();});
      });
    });
  });
})();
})();</script>"""


def page(title, ledger, body, tab="", ledger_html=None, title_extra=""):
    # exe 模式下显示加载的 app.py 路径，便于排查是否读到外置
    _foot = ""
    if getattr(sys, "frozen", False):
        _foot = (f'<div style="text-align:center;color:#aaa;font-size:11px;padding:16px 0 8px">'
                 f'v{VERSION} · {esc(APP_PY_LOADED)}</div>')
    return ("<!DOCTYPE html><html lang=\"zh-CN\"><head><meta charset=\"utf-8\">"
            "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, interactive-widget=resizes-content\">"
            "<script>try{var _t=localStorage.getItem('bk-theme')||'orange';var _m=localStorage.getItem('bk-mode')||'light';"
            "if(_t==='dark'){_t='orange';_m='dark';localStorage.setItem('bk-theme',_t);localStorage.setItem('bk-mode',_m)}"
            "if(_m!=='light'&&_m!=='dark'&&_m!=='auto')_m='light';"
            "var _mq=window.matchMedia?window.matchMedia('(prefers-color-scheme: dark)'):null;"
            "var _applyMode=function(){try{_m=localStorage.getItem('bk-mode')||_m}catch(e){}"
            "if(_m!=='light'&&_m!=='dark'&&_m!=='auto')_m='light';"
            "var _r=_m==='auto'?((_mq&&_mq.matches)?'dark':'light'):_m;"
            "document.documentElement.dataset.mode=_r;document.documentElement.dataset.modePref=_m;"
            "document.documentElement.style.colorScheme=_r};"
            "document.documentElement.dataset.theme=_t;_applyMode();"
            "if(_mq){if(_mq.addEventListener)_mq.addEventListener('change',_applyMode);"
            "else if(_mq.addListener)_mq.addListener(_applyMode)}"
            "document.documentElement.dataset.amt=localStorage.getItem('bk-amt')||'cn';"
            "document.documentElement.dataset.amtCat=localStorage.getItem('bk-amt-cat')||'0'}"
            "catch(e){document.documentElement.dataset.mode='light';"
            "document.documentElement.dataset.modePref='light';document.documentElement.dataset.amt='cn';"
            "document.documentElement.dataset.amtCat='0'}</script>"
            f"<title>{esc(title)} - 记账</title><style>{CSS}</style></head>"
            # 记一笔首帧就带键盘坞类：一屏锁定/隐藏导航/预留底部空间不等 JS，
            # 免得键盘先顶在上面、JS 跑完再下移露中间（2026-12-28 用户反馈卡顿）
            + ('<body class="has-kb-dock">' if tab == "add" else "<body>")
            + f"<header class=\"topbar\"><div class=\"tb-left\">"
            + ('<a class="tb-close" href="/" title="不记了，回主页">✕</a>' if tab == "add" else "")
            + f"<div class=\"tb-title\">{esc(title)}</div>"
            + (title_extra or "")
            + "</div>"
            + (f'<div class="tb-right">{ledger_html}</div>' if ledger_html
               else f"<div class=\"tb-ledger\">{esc(ledger)}</div>")
            + "</header>"
            f"{body}{_foot}"
            f"{tabbar(tab)}" + KEEP_JS + POLISH_JS + SHEET_BACK_JS + QK_JS + "</body></html>").encode("utf-8")


ALL_LEDGERS = "__all__"  # 账本选择「全部」哨兵值：含隐藏账本（隐藏只是下拉不单独列）


def ledger_label(cur):
    return "全部账本" if cur == ALL_LEDGERS else cur


def ledger_select(recs, cur, allow_all=False, attrs=""):
    hid = hidden_ledgers()
    leds = visible_ledgers() + [l for l in HISTORICAL_LEDGERS
                                 if l not in LEDGERS and l not in hid]
    if cur and cur != ALL_LEDGERS and cur not in leds:
        leds = [cur] + leds  # 正在看隐藏账本时保留选中项，不报错
    opts = (f'<option value="{ALL_LEDGERS}"{" selected" if cur == ALL_LEDGERS else ""}>全部</option>'
            if allow_all else "")
    opts += "".join(
        f'<option value="{esc(l)}"{" selected" if l == cur else ""}>{esc(l)}</option>'
        for l in leds)
    return f'<select name="ledger" class="ledger-pill" aria-label="账本"{attrs}>{opts}</select>'


def ledger_topbar(action, recs, cur, keep=None, allow_all=False):
    """账本选择统一放标题行右上角小胶囊下拉（只保留这一个，不与页面内重复），选了即提交。"""
    hidden = "".join(f'<input type="hidden" name="{esc(k)}" value="{esc(v)}">'
                     for k, v in (keep or {}).items() if v)
    _sopts = "".join(
        f'<option value="{esc(x["id"])}"'
        f'{" selected" if x["id"] == CURRENT_SPACE_ID else ""}>{esc(x["name"])}</option>'
        for x in spaces_registry()["spaces"])
    _space_form = (
        '<form method="post" action="/settings/spaces" class="topbar-pill-form">'
        '<input type="hidden" name="action" value="switch_space">'
        '<input type="hidden" name="back" value="' + esc(action) + '">'
        '<select name="space_id" class="ledger-pill" aria-label="记账空间" '
        'title="切换记账空间" onchange="this.form.submit()">' + _sopts + "</select></form> ")
    return (_space_form
            + f'<form method="get" action="{action}" class="topbar-pill-form">{hidden}'
            + ledger_select(recs, cur, allow_all=allow_all,
                            attrs=' onchange="this.form.submit()"')
            + "</form>")


def month_options(recs, cur):
    ms = months_of(recs)
    if cur and cur not in ms:
        ms = [cur] + ms
    return "".join(f'<option{" selected" if m == cur else ""}>{m}</option>' for m in ms)


def cat_label(r):
    """分类显示：大类/小类；只有一个时不带斜杠；都没有时按类型给个默认名。"""
    c1, c2 = r.get("cat1") or "", r.get("cat2") or ""
    if c1 and c1 == c2:
        return c1
    if c1 and c2:
        return c1 + "/" + c2
    if c1 or c2:
        return c1 or c2
    return "未分类" if r["type"] == "支出" else effective_type(r)


def reimburse_status(r):
    """报销状态：0=不报销，1=待报销，2=已报销；True（旧报销款收款）返回 None 表示状态未分。"""
    v = r.get("reimburse")
    if isinstance(v, bool):
        return None
    if v in (0, 1, 2):
        return v
    return None


def stats_excluded(r):
    """统计口径（同挖财）：待报销/已报销支出和报销款收入不算收支。"""
    if r.get("type") == "支出" and reimburse_status(r) in (1, 2):
        return True
    if r.get("type") == "收入" and (r.get("cat2") or "") == "报销款":
        return True
    return False


def reimburse_label(r):
    """报销状态显示：待报销 / 已报销 / 报销（旧数据，状态未分）；不报销返回空。"""
    if r.get("reimburse") is True:
        return "报销"
    return {1: "待报销", 2: "已报销"}.get(reimburse_status(r), "")


def hist_val(field, v):
    if v in (None, "", []):
        return "空"
    if field in ("amount", "interest"):
        try:
            return "¥" + money(dec(v))
        except Exception:
            return str(v)
    if field == "reimburse":
        return {0: "非报销", 1: "待报销", 2: "已报销", True: "报销"}.get(v, str(v))
    if field == "deleted":
        return "已删除" if v else "未删除"
    if field == "tags":
        return " ".join(v) if isinstance(v, list) else str(v)
    if field == "attachments":
        return f"{len(v)} 个附件" if isinstance(v, list) else str(v)
    if field in ("refund_of", "reimburse_of"):
        return f"{len(v)} 笔关联" if isinstance(v, list) else "已关联"
    if field == "ts":
        return str(v)[:16]
    return str(v)


def hist_text(e):
    if e.get("event") == "create":
        return "创建这笔记录"
    if e.get("event") == "delete":
        return "删除这笔记录（进回收站）"
    if e.get("event") == "restore":
        return "从回收站恢复这笔记录"
    f = e.get("field", "")
    return (f"{HISTORY_LABELS.get(f, f)}："
            f"{hist_val(f, e.get('old'))} → {hist_val(f, e.get('new'))}")


def history_card(r, back):
    """明细详情底部变更记录：倒序显示。
    每字段最新一条是当前值，标「当前」，按钮「撤销此修改」（回修改前）；
    更旧条按钮「恢复到此值」（回该条修改后的值）；创建条「恢复到刚创建」。"""
    entries = history_entries(r)
    if not entries:
        return ('<div class="card"><h3>变更记录</h3>'
                '<p class="muted">旧记录暂无变更记录，从现在起的修改会自动记录。</p></div>')
    _latest = {}
    for _hid, _e in entries:
        if _e.get("event") != "create":
            _latest[_e.get("field")] = _hid
    _initial = {}
    for _hid, _e in entries:
        if _e.get("event") != "create" and _e.get("field") not in _initial:
            _initial[_e.get("field")] = _e.get("old")
    _has_change = any(r.get(_f) != _v for _f, _v in _initial.items())

    def _btn(hid, mode, label):
        return (f'<form method="post" action="/settings/history">'
                f'<input type="hidden" name="action" value="history_restore">'
                f'<input type="hidden" name="hist_mode" value="{mode}">'
                f'<input type="hidden" name="items" value="{esc(r["uuid"])}|{hid}">'
                f'<input type="hidden" name="back" value="{esc(back)}">'
                f'<button type="submit" class="btn-outline hist-restore">{label}</button></form>')

    rows = ""
    _rev = list(reversed(entries))
    for _i, (hid, e) in enumerate(_rev):
        btn, badge = "", ""
        if e.get("event") == "create":
            if _has_change:
                btn = _btn(hid, "to_create", "恢复到刚创建")
            elif not _latest:
                badge = '<span class="hist-current">当前</span>'
        elif _latest.get(e.get("field")) == hid:
            # 该字段最新一条：新值就是当前值，只能撤销这次修改
            if r.get(e.get("field")) == e.get("new"):
                badge = '<span class="hist-current">当前</span>'
            btn = _btn(hid, "undo", "撤销此修改")
        elif r.get(e.get("field")) == e.get("new"):
            badge = '<span class="hist-current">当前</span>'
        else:
            btn = _btn(hid, "to_new", "恢复到此值")
        _row = (f'<div class="hist-row"><div class="hm">'
                 f'<div class="ht">{esc(str(e.get("at") or "")[:16].replace("T", " "))}{badge}</div>'
                 f'{esc(hist_text(e))}</div>{btn}</div>')
        if _i == 5:
            rows += f'<details class="hist-more"><summary>展开更早 {len(_rev) - 5} 条</summary>'
        rows += _row
    if len(_rev) > 5:
        rows += '</details>'
    return f'<div class="card"><h3>变更记录（{len(entries)}）</h3>{rows}</div>'

def reimburse_linked(recs, r, status=2):
    """报销款收入关联的、当前报销状态为 status 的原支出。

    登记报销款时收入记录存 reimburse_of=[原支出 uuid...]；旧报销收入
    没有这个字段，无法可靠匹配，返回空（删除/恢复时不提示）。"""
    ids = r.get("reimburse_of") if r.get("type") == "收入" else None
    if not isinstance(ids, list) or not ids:
        return []
    by_uuid = {x["uuid"]: x for x in recs}
    return [by_uuid[i] for i in ids
            if i in by_uuid and by_uuid[i]["type"] == "支出"
            and reimburse_status(by_uuid[i]) == status]


# ===== 利息关联：0 转账 + 利息成对（挖财式）=====
# 借贷主记录（本金可为 0，如只还利息记还款 0、利息 350）与利息行成对：
# 利息是独立一笔收入/支出，interest_of 指向同时间的借贷主记录；
# 主记录 interest 字段是配对利息的镜像。编辑走借贷页改主记录带利息行，
# 删除成对一起删。列表/搜索/明细合并显示一笔（还款 −350），不显示 0；
# 余额/统计只算利息行本身，不重复扣主记录的 interest。
# 类别被删自动重建；利息行被移到其他类别仍是利息（认 interest_of）。
INTEREST_CATS = {"收入": ("投资收入", "利息"), "支出": ("投资", "利息支出")}


def ensure_interest_category(typ):
    """保证利息类别存在，返回 (cat1, cat2)。小类被移到别的大类就用那个大类；
    小类被删则自动重建到默认大类（大类也没了就一并重建）并落 config。"""
    cat1, cat2 = INTEREST_CATS[typ]
    kind = "income" if typ == "收入" else "expense"
    cats = CONFIG.setdefault("categories", {})
    table = cats.get(kind)
    if not isinstance(table, dict):
        table = cat_dict(kind, table)
        cats[kind] = table
    for big, subs in table.items():
        if cat2 in (subs or []):
            return big, cat2
    table.setdefault(cat1, []).append(cat2)
    save_config()
    return cat1, cat2


def interest_is_expense(main):
    return effective_type(main) in ("还款", "借入")


def interest_cash_account(main):
    """利息实际进出的现金侧账户：还款/借出在 account，收款/借入在 account2。"""
    if effective_type(main) in ("收款", "借入"):
        return main.get("account2") or main.get("account") or ""
    return main.get("account") or ""


def linked_interest(recs, main):
    """挂在主记录上的利息行（interest_of == 主记录 uuid），按时间排。"""
    return sorted((r for r in recs if r.get("interest_of") == main.get("uuid")),
                  key=lambda r: r.get("ts") or "")


def paired_interest(recs, main):
    """与主记录同时间的配对利息行：主记录 interest 镜像对应的那一笔。
    编辑主记录时 recs 里还是旧主记录，用旧时间配对（主记录改了时间也能找到）。"""
    old = next((x for x in recs if x["uuid"] == main.get("uuid")), None)
    pair_ts = (old or main).get("ts")
    return [r for r in linked_interest(recs, main) if r.get("ts") == pair_ts]


def interest_main(recs, r):
    """利息行关联的主记录（已删/已迁移走则为 None）。"""
    mid = r.get("interest_of")
    if not mid:
        return None
    return next((x for x in recs if x["uuid"] == mid), None)


def is_zero_interest_main(r):
    """只还/收利息的主记录：借贷本金 0、利息有值（如还款 0 利息 350）。"""
    return bool(r) and effective_type(r) in LOAN_TYPES and \
        not dec(r.get("amount") or 0) and bool(r.get("interest"))


def loan_counterparty(r):
    """借贷往来对方账户：借入/收款在 account，借出/还款在 account2。"""
    if effective_type(r) in ("借入", "收款"):
        return r.get("account") or ""
    if effective_type(r) in ("借出", "还款"):
        return r.get("account2") or ""
    return ""


def principal_candidates(recs, main):
    """还款/收款可关联的原借入/借出本金（同往来对方、本金>0、时间不晚于本笔）。"""
    want = {"还款": "借入", "收款": "借出"}.get(effective_type(main))
    if not want:
        return []
    cp = loan_counterparty(main)
    if not cp:
        return []
    out = [x for x in recs if effective_type(x) == want
           and loan_counterparty(x) == cp and dec(x.get("amount") or 0) > 0
           and x.get("uuid") != main.get("uuid")
           and (not main.get("ts") or (x.get("ts") or "") <= main["ts"])]
    return sorted(out, key=lambda x: x.get("ts") or "", reverse=True)


def principal_remaining_map(recs):
    """每笔借入/借出本金还剩多少未还：已明确关联的还款/收款先抵对应本金，
    未关联的按时间先后抵最旧本金（FIFO）。只用于选择本金时标未还/默认。"""
    principals = [x for x in recs if effective_type(x) in ("借入", "借出")
                  and dec(x.get("amount") or 0) > 0]
    remain = {x["uuid"]: dec(x.get("amount") or 0) for x in principals}
    by_uuid = {x["uuid"]: x for x in recs}
    pays = sorted((x for x in recs if effective_type(x) in ("还款", "收款")
                   and dec(x.get("amount") or 0) > 0),
                  key=lambda x: x.get("ts") or "")
    for pay in pays:  # 明确关联先抵
        pid = pay.get("principal_of")
        if pid in remain:
            remain[pid] = max(dec(0), remain[pid] - dec(pay.get("amount") or 0))
    for pay in pays:  # 未关联 FIFO 抵最旧
        if pay.get("principal_of") in remain:
            continue
        want = "借入" if effective_type(pay) == "还款" else "借出"
        cp = loan_counterparty(pay)
        left = dec(pay.get("amount") or 0)
        for pr in sorted((x for x in principals if effective_type(x) == want
                          and loan_counterparty(x) == cp
                          and (x.get("ts") or "") <= (pay.get("ts") or "")),
                         key=lambda x: x.get("ts") or ""):
            if left <= 0:
                break
            take = min(left, remain[pr["uuid"]])
            remain[pr["uuid"]] -= take
            left -= take
    return remain


def default_principal(recs, main):
    """默认关联本金：最近一笔未还清的原借入/借出；都还清则最近一笔。"""
    cands = principal_candidates(recs, main)
    if not cands:
        return None
    remain = principal_remaining_map(recs)
    for x in cands:  # 已按时间倒序
        if remain.get(x["uuid"], dec(0)) > dec("0.005"):
            return x
    return cands[0]


def principal_record(recs, r):
    """本笔（还款/收款/0 利息主记录）关联的原借入/借出本金。"""
    pid = (r or {}).get("principal_of")
    if not pid:
        return None
    return next((x for x in recs if x["uuid"] == pid), None)


def linked_principal_records(recs, principal):
    """挂在某笔本金上的还款/收款（含只还利息的 0 主记录），按时间排。"""
    return sorted((x for x in recs
                   if x.get("principal_of") == principal.get("uuid")),
                  key=lambda x: x.get("ts") or "")


def merged_display_rows(rows):
    """列表合并显示：0 本金主记录显示利息金额（还款 −350），
    同列表里的配对利息行不再重复出一行；只有利息行时原样显示。
    只改显示副本，不改数据；汇总仍按原 rows 算。"""
    _zero_ids = {r["uuid"] for r in rows if is_zero_interest_main(r)}
    out = []
    for r in rows:
        if r.get("interest_of") in _zero_ids:
            continue
        if r["uuid"] in _zero_ids:
            out.append(dict(r, amount=abs(r.get("interest") or 0)))
        else:
            out.append(r)
    return out


def _interest_row(main, existing=None):
    """按主记录生成/更新利息行；已有行保留 uuid 与用户移过的类别/备注。"""
    typ = "支出" if interest_is_expense(main) else "收入"
    if (main.get("interest") or 0) < 0:  # 负利息拆成反向一笔（收款负利息=利息支出）
        typ = "收入" if typ == "支出" else "支出"
    if existing and existing.get("type") == typ and existing.get("cat1"):
        cat1, cat2 = existing["cat1"], existing.get("cat2") or ""
    else:
        cat1, cat2 = ensure_interest_category(typ)
    import uuid as _uuid
    row = dict(existing) if existing else {}
    row.update({
        "uuid": (existing or {}).get("uuid") or str(_uuid.uuid4()),
        "ts": main["ts"], "ledger": main["ledger"], "type": typ,
        "cat1": cat1, "cat2": cat2, "amount": abs(main.get("interest") or 0),
        "interest": None, "account": interest_cash_account(main),
        "account2": None, "member": main.get("member") or DEFAULT_MEMBER,
        "interest_of": main["uuid"], "deleted": False,
        "updated_at": now_str(),
    })
    row.setdefault("merchant", "")
    row.setdefault("tags", [])
    row.setdefault("note", f"{effective_type(main)}利息")
    row.setdefault("reimburse", 0)
    row.setdefault("refund_of", None)
    row.setdefault("source", "manual")
    row.setdefault("attachments", [])
    return row


def sync_interest_for_main(main, recs):
    """编辑/新建主记录后同步同时间配对利息行：有利息建/改，清掉利息删配对行。
    挂在本金上的不同时间历史利息（如分期付息）不受编辑本金影响。"""
    linked = paired_interest(recs, main)
    if main.get("interest"):
        if linked:
            for ex in linked:
                row = _interest_row(main, ex)
                if any(row.get(k) != ex.get(k) for k in
                       ("ts", "ledger", "type", "cat1", "cat2", "amount",
                        "account", "member", "interest_of")):
                    append_record(row)
        else:
            append_record(_interest_row(main))
    else:
        for ex in linked:
            append_record(dict(ex, deleted=True, updated_at=now_str()))


def sync_main_for_interest(row, recs):
    """单独编辑利息行后同步主记录 interest 镜像（金额为准）。
    只有与主记录同时间的配对利息才进镜像；分期付息等历史利息
    只挂关联，改它不动本金记录的 interest 字段。"""
    main = interest_main(recs, row)
    if main:
        old_row = next((x for x in recs if x["uuid"] == row["uuid"]), None)
        if row.get("ts") != main.get("ts") and \
                (old_row or {}).get("ts") != main.get("ts"):
            return
        _exp_typ = "支出" if interest_is_expense(main) else "收入"
        _signed = row.get("amount") if row.get("type") == _exp_typ \
            else -(row.get("amount") or 0)
        if main.get("interest") != _signed:
            append_record(dict(main, interest=_signed, updated_at=now_str()))


def is_refund(r):
    """退款记录：type=支出 且 refund_of 指向原支出的 uuid（独立的正数支出记录挂在原支出上）。"""
    return r["type"] == "支出" and bool(r.get("refund_of"))


def refund_map(recs):
    """原支出 uuid -> [退款记录]（按时间排）。"""
    m = {}
    for r in recs:
        if is_refund(r):
            m.setdefault(r["refund_of"], []).append(r)
    for v in m.values():
        v.sort(key=lambda x: x["ts"])
    return m


def exp_amount(r):
    """一笔支出对合计的贡献：普通支出 +amount，退款记录 −amount（退款冲减支出，账单按净额对）。"""
    a = dec(r["amount"])
    return -a if is_refund(r) else a


_ICON_EDIT = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
              'stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'
              '<path d="M17 3a2.8 2.8 0 1 1 4 4L7.5 20.5 2 22l1.5-5.5Z"/></svg>')
_ICON_COPY = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
              'stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'
              '<rect x="9" y="9" width="12" height="12" rx="2"/>'
              '<path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/></svg>')
_ICON_DEL = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
             'stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'
             '<path d="M3 6h18"/><path d="M8 6V4a1 1 0 0 1 1-1h6a1 1 0 0 1 1 1v2"/>'
             '<path d="M19 6l-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6"/>'
             '<path d="M10 11v6"/><path d="M14 11v6"/></svg>')


_ICON_RB = ('<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
            'stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'
            '<path d="M5 3h14v18l-2.3-1.6L14.4 21l-2.4-1.6L9.6 21l-2.3-1.6L5 21Z"/>'
            '<path d="M9 8h6"/><path d="M9 12h6"/></svg>')


def rec_ops(r, show_rb=True):
    """记录卡右上角小图标：复制+改（有报销状态时报销在最左），删除只在详情页底部，避免列表误触。"""
    uuid = r["uuid"]
    rb_btn = ""
    if show_rb and reimburse_label(r):
        href = f"/reimburse#rb-{uuid}" if reimburse_status(r) == 1 else "/reimburse"
        rb_btn = (f'<a class="icon-btn rb" href="{href}" title="报销处理" aria-label="报销" '
                  f'onclick="event.stopPropagation()">{_ICON_RB}</a>')
    return (f'<span class="ops">{rb_btn}'
            f'<a class="icon-btn copy" href="/edit?id={uuid}&copy=1" title="复制" aria-label="复制" '
            f'onclick="event.stopPropagation()">{_ICON_COPY}</a>'
            f'<a class="icon-btn edit" href="/edit?id={uuid}" title="改" aria-label="改" '
            f'onclick="event.stopPropagation()">{_ICON_EDIT}</a></span>')



def amt_cls_sign(r):
    """金额着色类与符号：支出红−、收入绿+、退款青+、转账/借贷蓝（借入/收款+、借出/还款−、转账无符号）。"""
    if is_refund(r):
        return "refund", "+"
    t = effective_type(r)
    if t == "支出":
        return "exp", "−"
    if t == "收入":
        return "inc", "+"
    if t in ("借入", "收款"):
        return "neu", "+"
    if t in ("借出", "还款"):
        return "neu", "−"
    return "neu", ""


def record_row(r, show_ledger=False, refunds=None):
    cls, _sign = amt_cls_sign(r)
    cat = cat_label(r)
    acct = r.get("account", "") + ((" → " + r["account2"]) if r.get("account2") else "")
    note = esc(r.get("note", ""))
    _rl = reimburse_label(r)
    if _rl:
        note += f' <span class="rb-tag{" done" if _rl == "已报销" else ""}">[{_rl}]</span>'
    if r.get("interest") is not None:
        note += f' <span class="muted">(利息 {money(r["interest"])})</span>'
    if r.get("interest_of"):
        note += ' <span class="pill">[利息]</span>'
    for t in (r.get("tags") or []):
        note += f' <span class="tag-pill">{esc(t)}</span>'
    _amt_cell = f"{_sign}{money(r['amount'])}"
    if is_refund(r):
        note += (f' <span class="pill">[退款]</span>'
                 f' <a class="small" href="/edit?id={esc(r["refund_of"])}" onclick="event.stopPropagation()">原支出</a>')
    elif refunds:
        for _rf in refunds.get(r["uuid"], []):
            note += (f' <a class="small" href="/edit?id={esc(_rf["uuid"])}" onclick="event.stopPropagation()">'
                     f'退款 ¥{money(_rf["amount"])}</a>')
    _member = esc(r.get("member", ""))
    led = (f'<td class="c-ledger">{esc(r["ledger"])}{"（已隐藏）" if r["ledger"] in hidden_ledgers() else ""}</td>'
           if show_ledger else "")
    _sel_exp = exp_amount(r) if r["type"] == "支出" else ZERO
    _sel_inc = dec(r["amount"]) if r["type"] == "收入" else ZERO
    return (f'<tr class="{cls}" data-href="/record?id={r["uuid"]}" data-sel="1" '
            f'data-exp="{_sel_exp:.2f}" data-inc="{_sel_inc:.2f}" '
            f'onclick="location.href=this.dataset.href" title="点行查看">'
            f'<td class="c-date">{esc(r["ts"])}</td>{led}<td class="c-type">{esc(effective_type(r))}</td>'
            f'<td class="c-cat amt-cat-title {cls}">{esc(cat)}</td><td class="num c-amt">{_amt_cell}</td>'
            f'<td class="c-acct">{esc(acct)}</td><td class="c-note">{note}</td>'
            f'<td class="hide-m c-member">{_member}</td>'
            f'<td class="c-ops">{rec_ops(r)}</td></tr>')


CAT_PALETTE = ["#f97316", "#14b8a6", "#3b82f6", "#a855f7", "#ec4899", "#eab308", "#22c55e", "#64748b"]


def cat_color(name):
    h = sum(ord(c) for c in name)
    return CAT_PALETTE[h % len(CAT_PALETTE)]


def rec_card(r, show_ledger=False, refunds=None):
    """一条记录的手机卡片：一行一个，分类圆点 + 金额 + 账户备注，手机上代替表格。"""
    cat = cat_label(r)
    dot = (r.get("cat2") or r.get("cat1") or effective_type(r))[:1]
    cls, sign = amt_cls_sign(r)
    acct = r.get("account", "") + ((" → " + r["account2"]) if r.get("account2") else "")
    sub = esc(acct)
    if r.get("merchant"):
        sub += " · " + esc(r["merchant"])
    if show_ledger:
        sub += " · " + esc(r["ledger"]) + ("（已隐藏）" if r["ledger"] in hidden_ledgers() else "")
    if r.get("member"):
        sub += " · " + esc(r["member"])
    note = esc(r.get("note", ""))
    _rl = reimburse_label(r)
    if _rl:
        note += f' <span class="rb-tag{" done" if _rl == "已报销" else ""}">[{_rl}]</span>'
    if r.get("interest") is not None:
        note += f' <span class="muted">(利息 {money(r["interest"])})</span>'
    if r.get("interest_of"):
        note += ' <span class="pill">[利息]</span>'
    if is_refund(r):
        note += (f' <span class="pill">[退款]</span>'
                 f' <a class="small" href="/edit?id={esc(r["refund_of"])}" onclick="event.stopPropagation()">原支出</a>')
    elif refunds:
        for _rf in refunds.get(r["uuid"], []):
            note += (f' <a class="small" href="/edit?id={esc(_rf["uuid"])}" onclick="event.stopPropagation()">'
                     f'退款 ¥{money(_rf["amount"])}</a>')
    tags_html = "".join(f'<span class="tag-pill">{esc(t)}</span>' for t in (r.get("tags") or []))
    _sel_exp = exp_amount(r) if r["type"] == "支出" else ZERO
    _sel_inc = dec(r["amount"]) if r["type"] == "收入" else ZERO
    return (f'<div class="rec-card" role="link" tabindex="0" title="点卡片查看" data-sel="1" '
            f'data-exp="{_sel_exp:.2f}" data-inc="{_sel_inc:.2f}" '
            f'onclick="location.href=\'/record?id={r["uuid"]}\'" '
            f'onkeydown="if(event.key===\'Enter\')location.href=\'/record?id={r["uuid"]}\'">'
            f'<div class="dot" style="background:{cat_color(cat)}">{esc(dot)}</div>'
            f'<div class="mid"><div class="cat amt-cat-title {cls}">{esc(cat)}</div>'
            f'<div class="sub">{sub}</div>'
            + (f'<div class="sub">{note}{tags_html}</div>' if (note or tags_html) else "") +
            f'</div>'
            f'<div class="amt">{rec_ops(r)}<div class="v {cls}">{sign}{money(r["amount"])}</div>'
            f'<div class="d">{esc(r["ts"][:16])}</div></div></div>')


def table(recs, show_ledger=False, toolbar_left="", toolbar_extra="", toolbar_below=""):
    if not recs:
        _bar = ('<div class="list-toolbar">'
                + (f'<span class="muted">{toolbar_left}</span>' if toolbar_left else "")
                + '<span class="sp"></span>' + toolbar_extra + '</div>'
                if toolbar_extra else "")
        return _bar + toolbar_below + '<div class="empty">这段时间还没有记录<br><a class="small" href="/add">记一笔</a></div>'
    rm = refund_map(recs)
    head = ("<tr><th class=\"c-date\">日期</th>" + ("<th class=\"c-ledger\">账本</th>" if show_ledger else "") +
            "<th class=\"c-type\">类型</th><th class=\"c-cat\">分类</th><th class=\"num c-amt\">金额</th>"
            "<th class=\"c-acct\">账户</th><th class=\"c-note\">备注</th>"
            "<th class=\"hide-m c-member\">使用人</th><th class=\"c-ops\"></th></tr>")
    _disp = merged_display_rows(recs)
    # 一行小工具栏：左笔数、右「日期范围/勾选」小胶囊，不单独占行（2026-12-24 用户选 A）
    _bar = ('<div class="list-toolbar">'
            + (f'<span class="muted">{toolbar_left}</span>' if toolbar_left else "")
            + '<span class="sp"></span>' + toolbar_extra
            + '<button type="button" class="sel-toggle">勾选</button></div>')
    return (_bar + toolbar_below
            + '<table class="rec-table">' + head + "".join(record_row(r, show_ledger, rm) for r in _disp) + "</table>"
            '<div class="rec-cards">' + "".join(rec_card(r, show_ledger, rm) for r in _disp) + "</div>")


class _BadRequest(Exception):
    """已向客户端回过 400 的非法请求，外层不再重复响应。"""


def _multipart_boundary(ctype):
    """从 Content-Type 取 boundary，拒绝空/超长/含分隔符的畸形值。"""
    m = re.search(r'boundary=(?:"([^"]+)"|([^;\s]+))', ctype, re.I)
    if not m:
        return None
    b = m.group(1) or m.group(2) or ""
    if not b or len(b) > 200 or any(c in b for c in "\r\n\\"):
        return None
    return b.encode("latin-1", errors="replace")


def _iter_multipart(raw, boundary):
    """按 CRLF--boundary 精确切分，分隔用 CRLF 由分隔符消耗，不误删 part 体尾部内容。
    产出 (name, filename|None, content_type, bytes)。"""
    delim = b"\r\n--" + boundary
    for i, part in enumerate(raw.split(delim)):
        if i == 0:
            prefix = b"--" + boundary + b"\r\n"
            if not part.startswith(prefix):
                continue
            part = part[len(prefix):]
        elif part.startswith(b"\r\n"):
            part = part[2:]
        if part.startswith(b"--"):
            break  # 结束边界
        head, sep, body = part.partition(b"\r\n\r\n")
        if not sep:
            continue
        cd, ct = "", ""
        for _line in head.decode("latin-1", errors="replace").split("\r\n"):
            if _line.lower().startswith("content-disposition:"):
                cd = _line.split(":", 1)[1].strip()
            elif _line.lower().startswith("content-type:"):
                ct = _line.split(":", 1)[1].strip()
        nm = re.search(r'name="([^"]*)"', cd)
        if not nm:
            continue
        fn = re.search(r'filename="([^"]*)"', cd)
        yield nm.group(1), (fn.group(1) if fn else None), ct, body


def _safe_upload_name(fn):
    return (bool(fn) and "\\" not in fn and "/" not in fn
            and ".." not in fn and not fn.startswith("."))


def _serialized(fn):
    """整个请求在 _state_lock 内执行，并统一兜底异常，避免非法输入直接断连。"""
    @functools.wraps(fn)
    def wrapper(self, *a, **kw):
        with _state_lock:
            try:
                return fn(self, *a, **kw)
            except _BadRequest:
                return  # _bad_request 已回过 400
            except (BrokenPipeError, ConnectionResetError):
                return
            except ValueError as ex:
                print(f"{fn.__name__} 非法输入：{ex}", file=sys.stderr)
                try:
                    _b = ("请求参数不合法：" + str(ex)).encode("utf-8")
                    self.send_response(400)
                    self.send_header("Content-Type", "text/plain; charset=utf-8")
                    self.send_header("Content-Length", str(len(_b)))
                    self.send_header("X-Content-Type-Options", "nosniff")
                    self.end_headers()
                    self.wfile.write(_b)
                except Exception:
                    pass
            except Exception as ex:
                print(f"{fn.__name__} 请求处理失败：{ex}", file=sys.stderr)
                try:
                    _b = "服务器处理请求时出错，请返回上一页重试".encode("utf-8")
                    self.send_response(500)
                    self.send_header("Content-Type", "text/plain; charset=utf-8")
                    self.send_header("Content-Length", str(len(_b)))
                    self.send_header("X-Content-Type-Options", "nosniff")
                    self.end_headers()
                    self.wfile.write(_b)
                except Exception:
                    pass
    return wrapper


def _orphan_section(recs, cats_cfg):
    """类别设置页「不在类别表里的类别」一节：列出+加回+迁移。"""
    orphans = orphan_cats(recs)
    head = '<div class="grp-title">不在类别表里的类别</div>'
    if not orphans:
        return head + '<div class="list-card"><div class="app-row">' \
            '<span class="mid"><span class="nm">没有</span>' \
            '<span class="sub" style="display:block">记录的类别都在类别表里</span></span></div></div>'
    labels = {"expense": "支出", "income": "收入", "transfer": "转账"}
    rows = ""
    for kind, big, sub, n, amt in orphans:
        d = cats_cfg.get(kind) if kind == "expense" else cat_dict(kind, cats_cfg.get(kind))
        opts = "".join(
            f'<option value="{esc(g)}|{esc(s)}">{esc(g)} / {esc(s)}</option>'
            for g, subs in (d or {}).items() for s in (subs or []))
        rows += (
            '<div class="list-card" style="padding:10px 14px">'
            f'<div><b>{labels[kind]} · {esc(big)} / {esc(sub) or "(空)"}</b>'
            f'<span class="cnt"> {n} 笔 · ¥{amt:,.2f}</span></div>'
            '<form method="post" action="/settings/cats" style="display:inline">'
            '<input type="hidden" name="action" value="orphan_add_back">'
            f'<input type="hidden" name="kind" value="{kind}">'
            f'<input type="hidden" name="big" value="{esc(big)}">'
            f'<input type="hidden" name="sub" value="{esc(sub)}">'
            '<button type="submit">加回类别表</button></form> '
            '<form method="post" action="/settings/cats" style="display:inline">'
            '<input type="hidden" name="action" value="orphan_migrate">'
            f'<input type="hidden" name="kind" value="{kind}">'
            f'<input type="hidden" name="big" value="{esc(big)}">'
            f'<input type="hidden" name="sub" value="{esc(sub)}">'
            f'<select name="target" aria-label="迁移到">{opts}</select>'
            '<button type="submit">迁移到</button></form></div>')
    return head + rows + '<p class="grp-note">删类别/恢复默认/清除自加只改类别表，' \
        '记录上的类别还在，就会列在这里。加回类别表不动记录；迁移会把这些记录' \
        '批量改到目标类别（迁前自动备份）。</p>'


def search_filter(recs, get):
    """搜索筛选（搜索页与搜索结果导出共用同一口径）。返回 (rows, 参数dict)。"""
    q = get("q", "")
    ledger = get("ledger", "") or ALL_LEDGERS
    rb = get("rb", "")
    refund_only = get("refund", "") == "1"
    no_refund = get("norefund", "") == "1"
    stats_excl = get("statsexcl", "") == "1"
    attach_only = get("attach", "") == "1"
    _cat_raw = get("cat", "")
    _cat_ent = parse_entity(_cat_raw) if _cat_raw else None
    if _cat_ent and _cat_ent.get("kind") != "category":
        _cat_ent = None
        _cat_raw = ""
    _ent_raw = get("ent", "")
    _ent = parse_entity(_ent_raw) if _ent_raw else None
    if _ent and (_ent.get("kind") not in ENTITY_KINDS
                 or (not _ent.get("name") and _ent.get("kind") != "member")):
        _ent = None
        _ent_raw = ""
    _t = get("type", "")
    start = get("start", "")
    end = get("end", "")
    rows = recs
    if ledger != ALL_LEDGERS:
        rows = [r for r in rows if r["ledger"] == ledger]
    if _t:
        if _t == "借贷":
            rows = [r for r in rows if effective_type(r) in LOAN_TYPES]
        else:
            rows = [r for r in rows if effective_type(r) == _t]
    if start:
        rows = [r for r in rows if r.get("ts", "")[:10] >= start]
    if end:
        rows = [r for r in rows if r.get("ts", "")[:10] <= end]
    if _cat_ent:
        rows = [r for r in rows if _rec_matches(r, _cat_ent)]
    if _ent:
        rows = [r for r in rows if _rec_matches(r, _ent)]
    if refund_only:
        rows = [r for r in rows if is_refund(r)]
    if no_refund:
        rows = [r for r in rows if not is_refund(r)]
    if stats_excl:
        # 统计页下钻：同统计口径，剔除待报销/已报销支出与报销款收入
        rows = [r for r in rows if not stats_excluded(r)]
    if attach_only:
        rows = [r for r in rows if r.get("attachments")]
    if rb == "1":
        rows = [r for r in rows if reimburse_status(r) == 1]
    elif rb == "2":
        rows = [r for r in rows if reimburse_status(r) == 2]
    elif rb == "any":
        rows = [r for r in rows if r.get("reimburse")]
    if q:
        try:
            qamt = Decimal(q)  # 不能用 dec()：非数字会被当 0，误匹配零本金记录
        except Exception:
            qamt = None
        ql = q.lower()
        rows = [r for r in rows
                if ql in (effective_type(r) +
                          (" 借贷" if effective_type(r) in LOAN_TYPES else "") +
                          (" 退款" if is_refund(r) else "") +
                          (" 附件" if r.get("attachments") else "") +
                          (" 利息" if r.get("interest") or r.get("interest_of") else "") +
                          (r.get("note") or "") + (r.get("merchant") or "") +
                          " ".join(r.get("tags") or []) +
                          (r.get("cat1") or "") + (r.get("cat2") or "") +
                          (r.get("member") or "") + (r.get("account") or "") +
                          (r.get("account2") or "")).lower()
                or (qamt is not None and (abs(dec(r["amount"]) - qamt) < EPS
                    or (r.get("interest") is not None
                        and abs(dec(r["interest"]) - qamt) < EPS)))]
    rows = sorted(rows, key=lambda r: (r["ts"], r.get("updated_at") or r["ts"]), reverse=True)
    return rows, {"q": q, "ledger": ledger, "rb": rb, "refund_only": refund_only,
                  "no_refund": no_refund, "stats_excl": stats_excl,
                  "attach_only": attach_only, "cat_raw": _cat_raw,
                  "cat_ent": _cat_ent, "ent_raw": _ent_raw, "ent": _ent,
                  "type": _t, "start": start, "end": end}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        try:
            sys.stderr.write(f"{self.log_date_time_string()} {self.address_string()} "
                             f"{fmt % args}\n")
        except Exception:
            pass

    def _send(self, body, ctype="text/html; charset=utf-8", fname=None):
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Length", str(len(body)))
        if fname:
            self.send_header("Content-Disposition",
                             f'attachment; filename="{quote(fname)}"; '
                             f"filename*=UTF-8''{quote(fname)}")
        self.end_headers()
        self.wfile.write(body)

    def _redirect(self, url):
        self.send_response(303)
        self.send_header("Location", url)
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.end_headers()

    def _bad_request(self, msg):
        _b = ("请求不合法：" + msg).encode("utf-8")
        self.send_response(400)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.send_header("Content-Length", str(len(_b)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(_b)
        raise _BadRequest(msg)

    def _read_body(self):
        """按 Content-Length 读请求体，统一做长度上限与异常处理。"""
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except (TypeError, ValueError):
            self._bad_request("Content-Length 不合法")
        if n < 0 or n > MAX_BODY:
            self._bad_request("请求体过大或长度不合法")
        data = self.rfile.read(n)
        if len(data) != n:
            self._bad_request("请求体不完整")
        return data

    def _read_form(self):
        return parse_qs(self._read_body().decode("utf-8", errors="replace"))

    @_serialized
    def do_GET(self):
        maybe_reload_config()
        _p = urlparse(self.path).path
        if (_p == "/month" or _p.startswith("/settings/sync")) \
                and "confirm_delete=" not in self.path \
                and "confirm_batch_delete=" not in self.path:
            maybe_auto_check_conflicts()
        recs = load_records()
        # BaseHTTPRequestHandler 把请求行按 latin-1 解码，URL 里原始中文会变乱码；
        # 先还原成 utf-8 再解析（浏览器发来的百分号编码是纯 ASCII，不受影响）
        try:
            _path = self.path.encode("iso-8859-1").decode("utf-8")
        except (UnicodeError, ValueError):
            _path = self.path
        u = urlparse(_path)
        q = parse_qs(u.query)
        get = lambda k, d="": q.get(k, [d])[0]
        if u.path in ("/", ""):
            self._redirect("/month")
            return
        if u.path == "/month":
            self._month(recs, get)
        elif u.path == "/billing":
            self._billing(recs, get)
        elif u.path == "/stats":
            self._stats(recs, get)
        elif u.path == "/search":
            self._search(recs, get)
        elif u.path == "/reimburse":
            self._reimburse(recs, get)
        elif u.path == "/cards":
            self._cards(recs, get)
        elif u.path == "/accounts":
            self._accounts(recs, get)
        elif u.path == "/account":
            self._account_detail(recs, get)
        elif u.path == "/settings/confirm":
            _pend = pending_confirm(get("cid", ""))
            if not _pend or _pend["done"]:
                # 已执行完（删除后按返回落到这里）或已失效：回来源列表，不重提 POST
                self._redirect((_pend or {}).get("back") or "/settings/trash")
            else:
                _form = _pend["form"]
                if _form.get("action", [""])[0] == "history_restore":
                    self._history_restore_confirm_page(
                        _form, lambda k, d="": _form.get(k, [d])[0],
                        recs, cid=get("cid", ""))
                else:
                    self._confirm_action_page(
                        urlparse(_pend["path"]), _form,
                        lambda k, d="": _form.get(k, [d])[0], recs, cid=get("cid", ""))
        elif u.path == "/settings/spaces/export":
            self._space_export(get)
        elif u.path == "/settings" or u.path.startswith("/settings/"):
            self._settings(recs, get, u.path[len("/settings/"):].strip("/"))
        elif u.path == "/add":
            self._add_form(recs, get)
        elif u.path == "/record":
            self._record_detail(recs, get)
        elif u.path == "/record/migrate":
            self._record_migrate(recs, get)
        elif u.path == "/edit":
            self._edit_form(recs, get)
        elif u.path == "/delete":
            self._delete(recs, get)
        elif u.path == "/export":
            self._export(recs, get)
        elif u.path == "/sync/export":
            self._send(export_package_bytes(), "application/gzip", _package_name())
        elif u.path.startswith("/attach/"):
            _fn = unquote(u.path[len("/attach/"):])
            _p = _attach_path(_fn)
            if _p and os.path.isfile(_p):
                with open(_p, "rb") as _f:
                    _data = _f.read()
                self._send(_data, _attach_mime(_fn))
            else:
                self.send_response(404)
                self.end_headers()
                self.wfile.write(b"not found")
        else:
            self.send_response(404)
            self.end_headers()
            self.wfile.write(b"not found")

    # ---- 明细（自然月） ----
    def _month(self, recs, get):
        ledger = get("ledger", default_ledger())
        ym = get("ym", "")
        is_all = ledger == ALL_LEDGERS
        lrecs = recs if is_all else [r for r in recs if r["ledger"] == ledger]
        if not ym:
            ym = months_of(lrecs)[0] if lrecs else datetime.now().strftime("%Y-%m")
        # 日期范围（2026-12-24）：start/end 同时给定时按区间看，汇总随区间联动
        _rs, _re = get("start", ""), get("end", "")
        _range = bool(re.fullmatch(r"\d{4}-\d{2}-\d{2}", _rs or "")
                      and re.fullmatch(r"\d{4}-\d{2}-\d{2}", _re or ""))
        if _range and _rs > _re:
            _rs, _re = _re, _rs
        rows = ([r for r in lrecs if _rs <= r["ts"][:10] <= _re] if _range
                else [r for r in lrecs if r["ts"].startswith(ym)])
        rows.sort(key=lambda r: (r["ts"], r.get("updated_at") or r["ts"]), reverse=True)
        exp = sum(exp_amount(r) for r in rows if r["type"] == "支出")
        refund = sum(dec(r["amount"]) for r in rows if is_refund(r))
        refund_note = f"（含退款 ¥{money(refund)}）" if refund else ""
        inc = sum(dec(r["amount"]) for r in rows if r["type"] == "收入")
        other_in = sum(dec(r["amount"]) for r in rows if effective_type(r) in ("收款", "借入"))
        other_out = sum(dec(r["amount"]) for r in rows if effective_type(r) in ("借出", "还款"))
        # 「还款」口径：除借贷还款（type=还款）外，转账进入信用卡账户的也算还信用卡
        _cc_accts = {a for a, g in CONFIG.get("account_groups", {}).items() if g == "信用卡"}
        other_out += sum(dec(r["amount"]) for r in rows
                         if effective_type(r) == "转账"
                         and (r.get("account2") or "") in _cc_accts)
        _yy, _mm = int(ym[:4]), int(ym[5:7])
        _years = sorted({int(x[:4]) for x in months_of(lrecs)} | {_yy}, reverse=True)
        _pick = ('<details class="month-pick month-pick-title">'
                 f'<summary>{ym} \u25be</summary>'
                 '<div class="month-sheet">'
                 f'<div class="ms-title">选择月份</div>'
                 '<div class="year-row" style="margin:0 0 10px">'
                 + "".join(f'<a href="/month?ledger={quote(ledger)}&ym={y:04d}-{_mm:02d}"'
                           f'{" class=\"on\"" if y == _yy else ""}>{y}年</a>' for y in _years)
                 + '</div><div class="month-grid">'
                 + "".join(f'<a href="/month?ledger={quote(ledger)}&ym={_yy:04d}-{i:02d}"'
                           f'{" class=\"on\"" if i == _mm else ""}>{i}月</a>' for i in range(1, 13))
                 + '</div></div></details>')
        _sv = next((x for x in recs if x["uuid"] == get("saved", "")), None)
        _roll = ""
        if _sv and _sv["type"] == "支出" and _sv["ts"].startswith(ym) \
                and (is_all or _sv["ledger"] == ledger):
            _from = exp - exp_amount(_sv)
            _roll = f' class="big roll-num" data-from="{_from:.2f}" data-to="{exp:.2f}"'
        # 环比胶囊：本月支出比上月多/少（区间模式不显示）
        _mom = ""
        if not _range:
            _py, _pm = (_yy - 1, 12) if _mm == 1 else (_yy, _mm - 1)
            _pym = f"{_py:04d}-{_pm:02d}"
            _pexp = sum(exp_amount(r) for r in lrecs
                        if r["type"] == "支出" and r["ts"].startswith(_pym))
            if _pexp > 0 and exp != _pexp:
                _diff = exp - _pexp
                _mom = (f'<span class="mom-pill {"up" if _diff > 0 else "down"}">'
                        f'比上月{"多" if _diff > 0 else "少"} ¥{money(abs(_diff))}</span>')
        _hero_k = (f'{_rs} ~ {_re} · {ledger_label(ledger)} 区间支出' if _range
                   else f'{ym} · {ledger_label(ledger)} 本月支出')
        _range_form = (
            f'<form class="range-form" id="rangeForm" method="get" action="/month" hidden>'
            f'<input type="hidden" name="ledger" value="{esc(ledger)}">'
            f'<input type="date" name="start" value="{esc(_rs)}" required>'
            f'<span class="muted">至</span>'
            f'<input type="date" name="end" value="{esc(_re)}" required>'
            f'<button type="submit">查看区间</button></form>')
        _range_btn = (
            (f'<a class="tool-pill range-chip" title="回到本月" '
             f'href="/month?ledger={quote(ledger)}&ym={ym}">{_rs[5:]} ~ {_re[5:]} ✕</a>')
            if _range else "")
        _range_btn += '<button type="button" class="tool-pill range-toggle">日期范围</button>'
        _exp_ledger = "" if is_all else ledger
        _exp_q = (f"page=1&scope=range&start={_rs}&end={_re}&ledger={quote(_exp_ledger)}"
                  if _range else
                  f"page=1&scope=month&ym={ym}&ledger={quote(_exp_ledger)}")
        _range_btn += (f'<a class="tool-pill" title="导出当前{"区间" if _range else "月"} Excel" '
                       f'href="/export?{_exp_q}">导出</a>')
        body = (saved_toast(recs, get("saved", ""))
                + f'<div class="hero hero-grid"><div class="hero-main">'
                f'<div class="k">{_hero_k}{_mom}</div>'
                f'<div{_roll or " class=\"big\""}>¥{money(exp)}</div>'
                f'<div class="sub">{"区间" if _range else "本月"}收入 <b>¥{money(inc)}</b>　结余 <b>¥{money(inc - exp)}</b>{refund_note}</div>'
                f'<div class="note">借入/收款 {money(other_in)}，借出/还款 {money(other_out)}（不计入收/支）</div></div>'
                f'<div class="hero-side">'
                f'<div><span>本月收入</span><b>¥{money(inc)}</b></div>'
                f'<div><span>结余</span><b>¥{money(inc - exp)}</b></div>'
                f'<div><span>退款</span><b>¥{money(refund)}</b></div>'
                f'</div></div>'
                f'<div class="quick"><a href="/billing">按账单月</a><a href="/search">搜索</a>'
                f'<a href="/reimburse">报销管理</a>'
                f'<a href="/stats?ledger={quote(ledger)}&ym={ym}">本月统计</a></div>'
                + table(rows, show_ledger=is_all,
                        toolbar_left=f"{len(merged_display_rows(rows))} 笔",
                        toolbar_extra=_range_btn, toolbar_below=_range_form))
        self._send(page("明细", "", body, tab="month", title_extra=_pick,
                        ledger_html=ledger_topbar("/month", recs, ledger,
                                                  keep={"ym": ym}, allow_all=True)))

    # ---- 按账单月 ----
    def _billing(self, recs, get):
        """账单页：首页先列该账单月有数据的账户，点账户再看明细。
        /billing?ym=YYYY-MM            -> 账户列表（各账户按自己的账单周期）
        /billing?account=X&ym=YYYY-MM  -> 该账户该周期明细（筛选收进折叠区）
        口径沿用 billing_cycle（statement_day，未设按自然月）与退款净额，不改计算。"""
        def shift_ym(ym, n):
            y, m = int(ym[:4]), int(ym[5:7]) + n
            y += (m - 1) // 12
            m = (m - 1) % 12 + 1
            return f"{y:04d}-{m:02d}"

        ym = get("ym", "")
        if not re.fullmatch(r"\d{4}-(0[1-9]|1[0-2])", ym or ""):
            ym = months_of(recs)[0] if recs else datetime.now().strftime("%Y-%m")
        account = get("account", "")
        all_accts = account_names(recs)
        # 账户无效/已删除时回列表页，避免标题、选中账户、数据三者不一致
        if account and (account in DELETED_ACCOUNTS or account not in all_accts):
            account = ""

        def month_nav(extra=""):
            acct_q = f"&account={quote(account)}" if account else ""
            return (f'<div class="month-nav bill-nav">'
                    f'<a href="/billing?ym={shift_ym(ym, -1)}{acct_q}{extra}">‹ 上月</a>'
                    f'<form method="get" action="/billing" class="bill-ym">'
                    + (f'<input type="hidden" name="account" value="{esc(account)}">' if account else "")
                    + f'<select name="ym" onchange="this.form.submit()" aria-label="月份">'
                    f'{month_options(recs, ym)}</select></form>'
                    f'<a href="/billing?ym={shift_ym(ym, 1)}{acct_q}{extra}">下月 ›</a></div>')

        if not account:
            # ---------- 首页：有数据的账户列表 ----------
            hid = hidden_accounts()
            names = [a for a in settings_accounts(recs) if a not in DELETED_ACCOUNTS]
            cycles = {a: billing_cycle(a, ym) for a in names}
            agg = {a: {"n": 0, "exp": ZERO, "refund": ZERO, "inc": ZERO, "tin": ZERO,
                       "tout": ZERO, "in": ZERO, "out": ZERO, "endbal": ZERO}
                   for a in names}
            for r in recs:
                d = r["ts"][:10]
                for a in {r.get("account") or "", r.get("account2") or ""}:
                    if not a or a not in agg:
                        continue
                    start, end = cycles[a]
                    delta = acct_delta(r, a)
                    if d <= end.isoformat():
                        agg[a]["endbal"] += delta
                    if not (start.isoformat() <= d <= end.isoformat()):
                        continue
                    g = agg[a]
                    g["n"] += 1
                    if delta > 0:
                        g["in"] += delta
                    elif delta < 0:
                        g["out"] += -delta
                    if r["type"] == "支出" and r.get("account") == a:
                        g["exp"] += exp_amount(r)
                        if is_refund(r):
                            g["refund"] += dec(r["amount"])
                    elif r["type"] == "收入" and r.get("account") == a:
                        g["inc"] += dec(r["amount"])
                    if r.get("account2") == a:
                        g["tin"] += dec(r["amount"])
                    if r.get("account") == a and effective_type(r) in ("转账", "还款", "借出"):
                        g["tout"] += dec(r["amount"])
            with_data = [a for a in names if agg[a]["n"]]
            without = [a for a in names if not agg[a]["n"]]
            # 按金额（支出/收入/转入转出合计）排，金额相同看笔数
            with_data.sort(key=lambda a: (-(abs(agg[a]["exp"]) + abs(agg[a]["inc"])
                                            + agg[a]["tin"] + agg[a]["tout"]),
                                          -agg[a]["n"], a))

            def acct_row(a):
                g = agg[a]
                start, end = cycles[a]
                sd = STMT_DAY.get(a)
                cyc = (f"{start.month}/{start.day}–{end.month}/{end.day}"
                       + (f" · 账单日{sd}号" if sd else " · 未设账单日，按自然月"))
                bits = [f'{g["n"]} 笔', cyc]
                if g["in"]:
                    bits.append(f'流入 ¥{money(g["in"])}')
                if g["out"]:
                    bits.append(f'流出 ¥{money(g["out"])}')
                if a in hid:
                    bits.append("已隐藏")
                main_cls = "neu"
                if g["exp"] or g["refund"]:
                    main_cls = "exp"
                    main = f'支出 ¥{money(g["exp"])}'
                    if g["refund"]:
                        main += f'<span class="bill-refund">含退款 ¥{money(g["refund"])}</span>'
                elif g["inc"]:
                    main_cls = "inc"
                    main = f'收入 ¥{money(g["inc"])}'
                elif g["tin"] and not g["tout"]:
                    main = f'转入 ¥{money(g["tin"])}'
                elif g["tout"] and not g["tin"]:
                    main = f'转出 ¥{money(g["tout"])}'
                else:
                    main = f'转入 ¥{money(g["tin"])} / 转出 ¥{money(g["tout"])}'
                is_card = acct_group(a) == "信用卡"
                endshown = (-g["endbal"] if is_card else g["endbal"]) + ZERO
                if abs(endshown) < EPS:
                    endshown = ZERO
                endlabel = "欠款" if is_card else "余额"
                return (f'<a class="app-row bill-row" href="/billing?account={quote(a)}&ym={ym}">'
                        f'{acct_badge(a)}<span class="mid"><span class="nm">{esc(a)}</span>'
                        f'<span class="sub">{" · ".join(bits)}</span></span>'
                        f'<span class="bill-amt"><span class="main {main_cls}">{main}</span>'
                        f'<span class="sub">{endlabel} ¥{money(endshown)}</span></span>'
                        f'<span class="chev">›</span></a>')

            if with_data:
                total_n = sum(agg[a]["n"] for a in with_data)
                body = (month_nav()
                        + f'<p class="grp-note">{ym} 账单月 · {len(with_data)} 个账户有数据'
                          f'（共 {total_n} 笔，账户按各自账单日算周期），点账户看明细。</p>'
                        + '<div class="list-card">'
                        + "".join(acct_row(a) for a in with_data) + "</div>")
            else:
                body = (month_nav()
                        + f'<div class="empty">{ym} 账单月没有数据<br>'
                          f'<span class="small">换个月份看看，或去记一笔</span><br>'
                          f'<a class="small" href="/add">记一笔</a></div>')
            if without:
                rows = "".join(
                    f'<a class="app-row bill-row" href="/billing?account={quote(a)}&ym={ym}">'
                    f'{acct_badge(a)}<span class="mid"><span class="nm">{esc(a)}</span>'
                    f'<span class="sub">{cycles[a][0]} ～ {cycles[a][1]}'
                    + (" · 已隐藏" if a in hid else "") + '</span></span>'
                    f'<span class="val">无数据</span><span class="chev">›</span></a>'
                    for a in without)
                body += (f'<details class="acct-fold bill-fold" data-keep="bill-nodata"><summary>无数据账户'
                         f'<span class="cnt">{len(without)} 个</span>'
                         f'<span class="chev">⌄</span></summary>{rows}</details>')
            self._send(page("按月账单", "", body, tab="accounts"))
            return

        # ---------- 明细：单账户单周期 ----------
        mode = get("mode", "billing")  # billing=账单月，month=自然月，custom=自定义
        typ = get("type", "")
        member = get("member", "")
        if mode == "custom":
            y, m = int(ym[:4]), int(ym[5:7])
            month_start = date(y, m, 1)
            month_end = (date(y + 1, 1, 1) if m == 12 else date(y, m + 1, 1)) - timedelta(days=1)
            try:
                start = datetime.strptime(get("start", ""), "%Y-%m-%d").date()
            except ValueError:
                start = month_start
            try:
                end = datetime.strptime(get("end", ""), "%Y-%m-%d").date()
            except ValueError:
                end = month_end
            if end < start:
                start, end = end, start
            period = "自定义"
        elif mode == "month":
            y, m = int(ym[:4]), int(ym[5:7])
            start = date(y, m, 1)
            end = (date(y + 1, 1, 1) if m == 12 else date(y, m + 1, 1)) - timedelta(days=1)
            period = "自然月"
        else:
            mode = "billing"
            start, end = billing_cycle(account, ym)
            period = "账单月"
        rows = [r for r in recs
                if start.isoformat() <= r["ts"][:10] <= end.isoformat()
                and (r.get("account") == account or r.get("account2") == account)]
        if typ:
            rows = [r for r in rows if effective_type(r) == typ]
        if member:
            rows = [r for r in rows if r.get("member", "") == member]
        rows.sort(key=lambda r: (r["ts"], r.get("updated_at") or r["ts"]), reverse=True)
        exp = sum(exp_amount(r) for r in rows
                  if r["type"] == "支出" and r.get("account") == account)
        refund = sum(dec(r["amount"]) for r in rows
                     if is_refund(r) and r.get("account") == account)
        inc = sum(dec(r["amount"]) for r in rows
                  if r["type"] == "收入" and r.get("account") == account)
        tin = sum(dec(r["amount"]) for r in rows if r.get("account2") == account)
        tout = sum(dec(r["amount"]) for r in rows
                   if r.get("account") == account and effective_type(r) in ("转账", "还款", "借出"))
        # 筛选区（折叠）：账户可搜索切换，点选即提交，标题与数据始终一致
        vis = visible_accounts(recs)
        acct_count = {}
        for x in recs:
            for k in ("account", "account2"):
                a = x.get(k) or ""
                if a:
                    acct_count[a] = acct_count.get(a, 0) + 1
        bill_accts = [[a, acct_count.get(a, 0)] for a in
                      sorted(vis, key=lambda a: (-acct_count.get(a, 0), a))]
        if account not in vis:  # 已隐藏账户直接点进来也能看，补进下拉数据
            bill_accts.insert(0, [account, acct_count.get(account, 0)])
        combo_js = ('<script>var BILLACCTS=' + json.dumps(bill_accts, ensure_ascii=False) + ';'
                    + COMBO_JS
                    + 'makeCombo("billAccount","billAccountList",BILLACCTS,'
                      'function(){document.getElementById("billFilter").submit();});</script>')
        modeopts = "".join(f'<option value="{v}"{" selected" if v == mode else ""}>{lbl}</option>'
                           for v, lbl in (("billing", "账单月"), ("month", "自然月"),
                                          ("custom", "自定义")))
        tyopts = '<option value="">全部</option>' + "".join(
            f'<option{" selected" if t == typ else ""}>{t}</option>' for t in SEMANTIC_TYPES)
        members = sorted({x.get("member", "") for x in recs if x.get("member")}
                         | set(CONFIG.get("members", [])))
        if DEFAULT_MEMBER and DEFAULT_MEMBER not in members:
            members = [DEFAULT_MEMBER] + members
        mopts = '<option value="">全部</option>' + "".join(
            f'<option{" selected" if m == member else ""}>{esc(m)}</option>' for m in members)
        filt_bits = [period, typ or "全部类型"]
        if member:
            filt_bits.append(member)
        filt = (f'<details class="acct-fold bill-fold" data-keep="bill-filter"><summary>筛选'
                f'<span class="cnt">{" · ".join(filt_bits)}</span>'
                f'<span class="chev">⌄</span></summary>'
                f'<form method="get" action="/billing" id="billFilter" class="bill-filter">'
                f'<div><label>账户</label><div class="combo">'
                f'<input id="billAccount" name="account" value="{esc(account)}" '
                f'autocomplete="off" placeholder="输入搜账户">'
                f'<div class="combo-list" id="billAccountList"></div></div></div>'
                f'<div><label>月份类型</label><select name="mode">{modeopts}</select></div>'
                f'<div><label>月份</label><select name="ym">{month_options(recs, ym)}</select></div>'
                f'<div><label>自定义开始</label>'
                f'<input type="date" name="start" value="{start.isoformat()}"></div>'
                f'<div><label>自定义结束</label>'
                f'<input type="date" name="end" value="{end.isoformat()}"></div>'
                f'<div><label>类型</label><select name="type">{tyopts}</select></div>'
                f'<div><label>使用人</label><select name="member">{mopts}</select></div>'
                f'<div><button type="submit">查看</button></div>'
                f'</form></details>')
        _m = acct_meta(account)
        if mode == "billing":
            sd = STMT_DAY.get(account)
            due_label = _due_day_label(_m)
            stmt_note = (f"账单日 {sd} 号" + (f"，还款日 {due_label}" if due_label else "")
                         if sd else "账单日未设，按自然月")
        else:
            stmt_note = ""
        recon_note = "与账单核对口径" if mode == "billing" and not typ and not member else ""
        refund_note = f"含退款 ¥{money(refund)}" if refund else ""
        exp_note = " · ".join(x for x in (refund_note, recon_note) if x)
        period_line = (f'<div class="bill-period"><span class="per">{period}</span>'
                       f'<span class="rng">{start} ～ {end}</span>'
                       + (f'<span>{stmt_note}</span>' if stmt_note else "") + "</div>")
        if rows:
            metrics = [("支出合计", f"¥{money(exp)}", exp_note, " exp"),
                       ("收入", f"¥{money(inc)}", "", " inc"),
                       ("转入", f"¥{money(tin)}", "", " neu"),
                       ("转出/还款/借出", f"¥{money(tout)}", "", " neu")]
            sum_card = ('<div class="sum bill-sum">' + period_line
                        + '<div class="bill-metrics">'
                        + "".join(f'<div class="m"><span class="k">{k}</span>'
                                  f'<span class="v{c}">{v}</span>'
                                  + (f'<span class="n">{n}</span>' if n else "")
                                  + "</div>" for k, v, n, c in metrics)
                        + "</div></div>")
            listing = table(rows, show_ledger=True,
                            toolbar_left=f"{len(rows)} 笔 · 点卡片查看")
        else:
            hint = ("当前筛选下没有记录，改一下筛选看看" if (typ or member)
                    else "这个周期没有记录，换个月份或回列表选其他账户")
            sum_card = '<div class="sum bill-sum">' + period_line + "</div>"
            listing = f'<div class="empty">{hint}</div>'
        extra = ""
        if mode != "billing":
            extra += f"&mode={mode}"
        if typ:
            extra += f"&type={quote(typ)}"
        if member:
            extra += f"&member={quote(member)}"
        body = (f'<div class="subbar"><a class="back-btn" href="/billing?ym={ym}">'
                f'‹ 按月账单</a></div>'
                + month_nav(extra) + filt + sum_card + listing + combo_js)
        self._send(page(f"{account} {ym} {period}", "", body, tab="accounts"))

        # ---- 统计 ----
    def _stats(self, recs, get):
        ledger = get("ledger", default_ledger())
        lrecs = recs if ledger == ALL_LEDGERS else [r for r in recs if r["ledger"] == ledger]
        # 统计不算报销：剔除待报销/已报销支出与报销款收入（待报销卡单独算，见下）
        _pend_all = [r for r in lrecs if r["type"] == "支出" and reimburse_status(r) == 1]
        lrecs = [r for r in lrecs if not stats_excluded(r)]
        # 周期：y=年份，m=1-12 或 all（全年）；兼容旧链接 ym=YYYY-MM。
        # 默认当年当月。年份行列有数据的年份（并含当年），月份点开弹全年+1-12月。
        _now = datetime.now()
        _ym_old = get("ym", "")
        is_all_years = str(get("y", "")).lower() in ("all", "0")
        try:
            year = int(get("y", "") or (_ym_old[:4] if len(_ym_old) >= 4 else _now.year))
        except ValueError:
            year = _now.year
        _m_raw = get("m", "") or (_ym_old[5:7] if len(_ym_old) >= 7 else str(_now.month))
        is_year = is_all_years or str(_m_raw).lower() in ("all", "0", "year")
        try:
            month = int(_m_raw)
            if not 1 <= month <= 12:
                raise ValueError
        except (TypeError, ValueError):
            month = _now.month
            is_year = is_all_years or str(_m_raw).lower() in ("all", "0", "year")
        month_param = "all" if is_year else str(month)
        y_param = "all" if is_all_years else str(year)
        # 自选：mode=custom，sel 只能选一个（周期季/周/日与范围近1年/近30天/近7天/自定义互斥，不叠加）
        is_custom = get("mode", "") == "custom"
        _sel_raw = get("sel", "")
        if _sel_raw in ("quarter", "week", "day", "1y", "30d", "7d", "custom"):
            custom_sel = _sel_raw
        elif get("range", "") == "custom":
            custom_sel = "custom"  # 旧链接兼容
        elif get("cycle", "") in ("quarter", "week", "day"):
            custom_sel = get("cycle", "")  # 旧链接 cycle+range 叠加时只取周期
        elif get("range", "") in ("1y", "30d", "7d"):
            custom_sel = get("range", "")
        else:
            custom_sel = "quarter"
        _today = _now.date()
        def _parse_d(v):
            try:
                return date.fromisoformat(str(v)[:10])
            except (TypeError, ValueError):
                return None
        _cs, _ce = _parse_d(get("start", "")), _parse_d(get("end", ""))
        # 周期与范围互斥单选：选季/周/日只看锚点所在自然周期
        # （季=自然季、周=周一到周日、日=当天，如当前季 10-01~12-31）；
        # 选近1年/近30天/近7天只看截至锚点的该范围；自定义保持填的起止日期。
        def _add_months_d(_d, _n):
            _m0 = _d.month - 1 + _n
            _y0 = _d.year + _m0 // 12
            _m1 = _m0 % 12 + 1
            return date(_y0, _m1, min(_d.day, calendar.monthrange(_y0, _m1)[1]))
        def _nat_period(_d, _cy):
            if _cy == "quarter":
                _s = date(_d.year, (_d.month - 1) // 3 * 3 + 1, 1)
                return _s, _add_months_d(_s, 3) - timedelta(days=1)
            if _cy == "week":
                _s = _d - timedelta(days=_d.weekday())
                return _s, _s + timedelta(days=6)
            if _cy == "month":
                _s = date(_d.year, _d.month, 1)
                return _s, _add_months_d(_s, 1) - timedelta(days=1)
            return _d, _d
        if custom_sel == "custom" and _cs and _ce:
            if _cs > _ce:
                _cs, _ce = _ce, _cs
        elif custom_sel in ("quarter", "week", "day"):
            # end 作锚点（上一/下一导航传相邻周期内日期）；无锚点看当前周期
            _cs, _ce = _nat_period(_ce or _cs or _today, custom_sel)
        elif custom_sel in ("1y", "30d", "7d") and _cs and _ce and _cs < _ce:
            pass  # 导航/分类链接传的精确窗口直接用
        else:
            _anchor = _ce or _cs or _today
            if custom_sel == "1y":
                _cs, _ce = _add_months_d(_anchor, -12) + timedelta(days=1), _anchor
            elif custom_sel == "30d":
                _cs, _ce = _anchor - timedelta(days=29), _anchor
            elif custom_sel == "7d":
                _cs, _ce = _anchor - timedelta(days=6), _anchor
            else:  # 自定义未填日期时退回当前季
                custom_sel = "quarter"
                _cs, _ce = _nat_period(_today, "quarter")
        # 趋势分桶随所选一项走：季/近1年按月，周/日/近30天/近7天按天，自定义按长度
        if custom_sel in ("quarter", "1y"):
            bucket_kind = "month"
        elif custom_sel == "custom":
            _span = (_ce - _cs).days + 1
            bucket_kind = "day" if _span <= 62 else ("week" if _span <= 186 else "month")
        else:
            bucket_kind = "day"
        if is_custom:
            is_all_years = False
            is_year = False
        _period_qs = (f"mode=custom&sel={custom_sel}"
                      f"&start={_cs.isoformat()}&end={_ce.isoformat()}"
                      if is_custom else f"y={y_param}&m={month_param}")
        # 分类下钻到搜索页的日期范围（与本期一致；全部年份不带日期）
        if is_custom:
            _drill_qs = f"&start={_cs.isoformat()}&end={_ce.isoformat()}"
        elif is_all_years:
            _drill_qs = ""
        elif is_year:
            _drill_qs = f"&start={year}-01-01&end={year}-12-31"
        else:
            _drill_qs = (f"&start={year}-{month:02d}-01"
                         f"&end={year}-{month:02d}-{calendar.monthrange(year, month)[1]:02d}")
        # 趋势：全年模式固定12月柱、不显示切换；月份模式才显示月/周/天切换，
        # 月=该月全月逐日双柱，周=按周双柱，天=日历方块。月份模式默认天格子。
        _trend_raw = get("trend", "")
        trend_mode = "custom" if is_custom else ("month" if is_year else (
            _trend_raw if _trend_raw in ("month", "week", "day") else "day"))
        ym = f"{year}-{month:02d}"
        period = "" if is_all_years else (str(year) if is_year else ym)
        _q_lbl = (f"{_ce.year}年Q{(_ce.month - 1) // 3 + 1}（{_cs.isoformat()} ~ {_ce.isoformat()}）"
                   if is_custom and custom_sel == "quarter" else None)
        period_label = (_q_lbl or f"{_cs.isoformat()} ~ {_ce.isoformat()}" if is_custom else
                        "全部年份" if is_all_years else (f"{year}年" if is_year else ym))
        period_word = "本期" if is_custom else ("全部" if is_all_years else ("本年" if is_year else "本月"))
        def in_period(r):
            _ts = r.get("ts") or ""
            return (_cs.isoformat() <= _ts[:10] <= _ce.isoformat()) if is_custom else _ts.startswith(period)
        _years = sorted({int(r["ts"][:4]) for r in lrecs
                         if r.get("ts") and len(r["ts"]) >= 4 and r["ts"][:4].isdigit()}
                        | {_now.year, year}, reverse=True)
        by_month = {}
        for r in lrecs:
            if not r.get("ts") or len(r["ts"]) < 7:
                continue  # 防御：时间戳为空/异常的记录不进月度统计
            m = r["ts"][:7]
            e = by_month.setdefault(m, [ZERO, ZERO])
            if r["type"] == "支出":
                e[0] += exp_amount(r)
            elif r["type"] == "收入":
                e[1] += dec(r["amount"])
        _cat1_total = {}
        for r in lrecs:
            if in_period(r) and r["type"] == "支出":
                _c1 = r.get("cat1") or "未分类"
                _cat1_total[_c1] = _cat1_total.get(_c1, ZERO) + exp_amount(r)
        cat_total = sum(_cat1_total.values()) or ONE
        _pal = ["#f97316", "#14b8a6", "#3b82f6", "#a855f7", "#ec4899", "#eab308", "#22c55e", "#64748b"]
        # 标签支出（本月，按“标签”维度；一条记录有多个标签时全额各算一次）
        tags = {}
        for r in lrecs:
            if in_period(r) and r["type"] == "支出":
                for t in (r.get("tags") or []):
                    tags[t] = tags.get(t, ZERO) + exp_amount(r)
        tag_total = sum(tags.values()) or ONE
        tag_max = max(tags.values()) if tags else ZERO
        trows = "".join(
            f"<tr class=\"cat-row\"><td><span class=\"tag-pill\">{esc(t)}</span>"
            f"<div class=\"bar-wrap\"><div class=\"bar exp\" style=\"width:{(v / tag_max * 100) if tag_max else 0:.1f}%\"></div></div></td>"
            f"<td class=\"num\">{money(v)}<br><span class=\"muted\">{v / tag_total * 100:.1f}%</span></td></tr>"
            for t, v in sorted(tags.items(), key=lambda kv: -kv[1]))
        # 支出趋势（近 12 个月，纯 CSS 柱状图）
        months12 = sorted(by_month.items())[-12:]
        tmax = max((v[0] for _, v in months12), default=ZERO) or ONE
        trend = ('<div class="trend">' + "".join(
            f'<div class="col" data-tip="{m} 支出 ¥{money(v[0])} · 收入 ¥{money(v[1])}">'
            f'<div class="bar" style="height:{v[0] / tmax * 100:.1f}%"></div>'
            f'<div class="lbl">{m[5:7]}月</div></div>' for m, v in months12) + "</div>")
        # 当月摘要卡 + 月卡（本月支出大卡：橙色渐变 + 大字金额）
        if is_custom:
            m_exp = sum((exp_amount(r) for r in lrecs if in_period(r) and r["type"] == "支出"), ZERO)
            m_inc = sum((dec(r["amount"]) for r in lrecs if in_period(r) and r["type"] == "收入"), ZERO)
        elif is_year:
            _yv = [v for k, v in by_month.items() if is_all_years or k.startswith(str(year))]
            m_exp = sum((v[0] for v in _yv), ZERO)
            m_inc = sum((v[1] for v in _yv), ZERO)
        else:
            m_exp, m_inc = by_month.get(ym, [ZERO, ZERO])
        m_refund = sum(dec(r["amount"]) for r in lrecs if in_period(r) and is_refund(r))
        # 支出原额：普通支出原额合计，退款行不计入也不抵减（环比/日均/推算用；
        # 摘要大字仍是含退款的净额 m_exp）。lrecs 已剔除报销口径。
        m_exp_gross = sum((dec(r["amount"]) for r in lrecs
                           if in_period(r) and r["type"] == "支出" and not is_refund(r)), ZERO)
        refund_note = f"（含退款 ¥{money(m_refund)}）" if m_refund else ""
        _pend_amt = sum(dec(r["amount"]) for r in _pend_all if in_period(r))
        if _pend_amt:
            refund_note += f"（支出不含待报销 ¥{money(_pend_amt)}）"
        # ---- 环比与日均：上一周期（月比上月、年比上一年、自选比紧邻等长上一段）----
        if is_custom:
            _cur_s, _cur_e = _cs, _ce
            _span_d = (_ce - _cs).days + 1
            _prev_e = _cs - timedelta(days=1)
            _prev_s = _prev_e - timedelta(days=_span_d - 1)
            _prev_word = "上一段"
        elif is_all_years:
            _dates = sorted(r["ts"][:10] for r in lrecs if r.get("ts") and len(r["ts"]) >= 10)
            _cur_s = _parse_d(_dates[0]) if _dates else _today
            _cur_e = _today
            _prev_s = _prev_e = None
            _prev_word = ""
        elif is_year:
            _cur_s, _cur_e = date(year, 1, 1), date(year, 12, 31)
            _prev_s, _prev_e = date(year - 1, 1, 1), date(year - 1, 12, 31)
            _prev_word = "上一年"
        else:
            _cur_s = date(year, month, 1)
            _cur_e = date(year, month, calendar.monthrange(year, month)[1])
            _prev_e = _cur_s - timedelta(days=1)
            _prev_s = date(_prev_e.year, _prev_e.month, 1)
            _prev_word = "上月"
        def _range_sums(_s, _e):
            _exp = _inc = ZERO
            if _s and _e:
                for r in lrecs:
                    if _s.isoformat() <= (r.get("ts") or "")[:10] <= _e.isoformat():
                        if r["type"] == "支出" and not is_refund(r):
                            _exp += dec(r["amount"])  # 原额口径，同 m_exp_gross
                        elif r["type"] == "收入":
                            _inc += dec(r["amount"])
            return _exp, _inc
        def _cmp_txt(_cur, _prev, _word):
            _diff = _cur - _prev
            _dir = "多" if _diff > 0 else ("少" if _diff < 0 else "持平")
            if _diff == 0:
                return f"{_word}与{_prev_word}持平"
            _pc = f"（{abs(_diff / _prev * 100):.1f}%）" if _prev else "（—）"
            return f"{_word}比{_prev_word}{_dir} ¥{money(abs(_diff))}{_pc}"
        if _prev_s:
            _prev_exp, _prev_inc = _range_sums(_prev_s, _prev_e)
            _cmp_line = (_cmp_txt(m_exp_gross, _prev_exp, "支出原额")
                         + (f"（本期退款 ¥{money(m_refund)}）" if m_refund else "")
                         + "　" + _cmp_txt(m_inc, _prev_inc, "收入"))
        else:
            _prev_exp = _prev_inc = ZERO
            _cmp_line = "全部年份不算环比"
        # 日均（原额口径）：当前月按已过天数并推算月底，过去月按全月天数；全年/自选按已过/周期天数
        _full_days = (_cur_e - _cur_s).days + 1
        if not is_custom and not is_year and not is_all_years and (year, month) == (_now.year, _now.month):
            _elapsed = _today.day
            _daily = m_exp_gross / _elapsed if _elapsed else ZERO
            _daily_line = (f"日均支出原额 ¥{money(_daily)}（已过 {_elapsed} 天）"
                           f"　按此速度月底约 ¥{money(_daily * _full_days)}")
        elif _cur_s <= _today <= _cur_e:
            _elapsed = (_today - _cur_s).days + 1
            _daily_line = f"日均支出原额 ¥{money(m_exp_gross / _elapsed if _elapsed else ZERO)}（已过 {_elapsed} 天）"
        else:
            _daily_line = f"日均支出原额 ¥{money(m_exp_gross / _full_days if _full_days else ZERO)}（共 {_full_days} 天）"
        if m_refund and not _prev_s:
            _daily_line += f"（本期退款 ¥{money(m_refund)}）"
        month_card = (
            f'<div class="hero"><div class="k">{period_label} · {esc(ledger_label(ledger))} {period_word}支出</div>'
            f'<div class="big">¥{money(m_exp)}</div>'
            f'<div class="sub">{period_word}收入 <b>¥{money(m_inc)}</b>　结余 <b>¥{money(m_inc - m_exp)}</b>{refund_note}</div>'
            f'<div class="cmp">{_cmp_line}<br>{_daily_line}</div></div>'
        )
        # 净资产变化卡：账户跨账本共用，按全部账本算（不按当前账本筛选），
        # 口径同账户页 net_assets()。期初=本期开始前一天末，期末=本期结束
        # （当前期到今天，未来期还没开始则期末=期初、变化 0）。
        _net_end = min(_cur_e, _today)
        if _net_end < _cur_s:
            _net_end = _cur_s - timedelta(days=1)
        _net_open = net_assets(recs, _cur_s - timedelta(days=1))["net"]
        _net_close = net_assets(recs, _net_end)["net"]
        _net_diff = _net_close - _net_open
        _net_col = "#d92d20" if _net_diff > 0 else ("#22c55e" if _net_diff < 0 else "var(--muted)")
        _net_sign = "+" if _net_diff > 0 else ("−" if _net_diff < 0 else "")
        net_card = (
            '<div class="chart-card"><h3>净资产变化'
            '<span class="muted" style="font-size:12.5px;font-weight:400;margin-left:8px">全部账本</span></h3>'
            '<div class="net-grid">'
            f'<div><span class="k">期初</span><span class="v">¥{money(_net_open)}</span>'
            f'<span class="d">{(_cur_s - timedelta(days=1)).isoformat()}</span></div>'
            f'<div><span class="k">变化</span>'
            f'<span class="v" style="color:{_net_col}">{_net_sign}¥{money(abs(_net_diff))}</span>'
            f'<span class="d">{period_label}</span></div>'
            f'<div><span class="k">期末</span><span class="v">¥{money(_net_close)}</span>'
            f'<span class="d">{_net_end.isoformat()}</span></div>'
            '</div><div class="trend-hint">口径同账户页：不计入名单的账户不算，待报销计入资产</div></div>')
        pend = _pend_all
        pend_total = sum(dec(r["amount"]) for r in pend)
        pend_line = (f'<a class="pend-card" href="/reimburse"><span class="ic">报</span>'
                     f'<span class="mid"><span class="nm">待报销</span>'
                     f'<span class="sub" style="display:block">{len(pend)} 笔待报销，点进报销管理</span></span>'
                     f'<span class="amt">¥{money(pend_total)}</span><span class="chev">›</span></a>'
                     if pend else '<a class="pend-card" href="/reimburse"><span class="ic">报</span>'
                     '<span class="mid"><span class="nm">待报销</span>'
                     '<span class="sub" style="display:block">没有待报销的记录</span></span>'
                     '<span class="amt">¥0.00</span><span class="chev">›</span></a>')

        # ---- 图表：近12月收支柱状 / 支出分类环图 / 收入构成 / 账户余额分布 ----
        _pal = ["#f97316", "#14b8a6", "#3b82f6", "#a855f7", "#ec4899", "#eab308", "#22c55e", "#64748b"]
        # 当月逐日数据（周/天图用；全年模式下 month 为当月）
        _by_day = {}
        _ndays = calendar.monthrange(year, month)[1]
        for r in lrecs:
            if r["ts"].startswith(ym) and len(r["ts"]) >= 10 and r["ts"][8:10].isdigit():
                _d = int(r["ts"][8:10])
                if 1 <= _d <= _ndays:
                    _e = _by_day.setdefault(_d, [ZERO, ZERO])
                    if r["type"] == "支出":
                        _e[0] += exp_amount(r)
                    elif r["type"] == "收入":
                        _e[1] += dec(r["amount"])
        if is_custom:
            # 自选趋势分桶：季/近1年按月，周/日/近30天/近7天按天，自定义按长度；
            # 首尾桶按所选窗口裁剪
            _buckets = []
            _b = _nat_period(_cs, bucket_kind)[0]
            while _b <= _ce and len(_buckets) < 400:
                _ps, _pe = _nat_period(_b, bucket_kind)
                if bucket_kind == "month":
                    _lbl = f"{_ps.year % 100:02d}-{_ps.month:02d}"
                else:
                    _lbl = _ps.strftime("%m-%d")
                _buckets.append((max(_ps, _cs), min(_pe, _ce), _lbl))
                _b = _pe + timedelta(days=1)
            _m12 = []
            for _i, (_bs, _be, _lbl) in enumerate(_buckets):
                _bv = [ZERO, ZERO]
                for r in lrecs:
                    if _bs.isoformat() <= (r.get("ts") or "")[:10] <= _be.isoformat():
                        if r["type"] == "支出":
                            _bv[0] += exp_amount(r)
                        elif r["type"] == "收入":
                            _bv[1] += dec(r["amount"])
                _tick = _lbl if len(_buckets) <= 14 or _i % max(1, len(_buckets) // 12) == 0 else ""
                _m12.append((f"{_bs.isoformat()} ~ {_be.isoformat()}", _bv, _tick, _bs, _be))
            _trend_title = f"{period_label} 收支趋势"
        elif is_all_years:
            # 全部年份：逐年双柱
            _m12 = []
            for _yy in sorted(_years):
                _yv2 = [v for k, v in by_month.items() if k.startswith(str(_yy))]
                _m12.append((f"{_yy}年",
                             [sum((v[0] for v in _yv2), ZERO), sum((v[1] for v in _yv2), ZERO)],
                             str(_yy), date(_yy, 1, 1), date(_yy, 12, 31)))
            _trend_title = "历年收支趋势"
        elif trend_mode == "month" and is_year:
            # 全年：12 个月柱
            _m12 = [(f"{year}-{_i:02d}", by_month.get(f"{year}-{_i:02d}", [ZERO, ZERO]), f"{_i}月",
                     date(year, _i, 1), date(year, _i, calendar.monthrange(year, _i)[1]))
                    for _i in range(1, 13)]
            _trend_title = f"{year}年各月收支趋势"
        elif trend_mode == "month":
            # 月图（月份模式）：该月全月逐日双细柱，日期隔5标
            _m12 = [(f"{ym}-{_d:02d}", _by_day.get(_d, [ZERO, ZERO]),
                     str(_d) if _d == 1 or _d % 5 == 0 or _d == _ndays else "",
                     date(year, month, _d), date(year, month, _d))
                    for _d in range(1, _ndays + 1)]
            _trend_title = f"{ym} 收支趋势"
        else:
            # 周图：当月按周双柱（1-7/8-14/15-21/22-28/29-月末）；天图走日历方块
            _m12 = []
            for _w, _start in enumerate(range(1, _ndays + 1, 7), 1):
                _end = min(_start + 6, _ndays)
                _wv = [sum((_by_day.get(_d, [ZERO, ZERO])[_j] for _d in range(_start, _end + 1)), ZERO)
                       for _j in range(2)]
                _m12.append((f"{ym} 第{_w}周（{_start}-{_end}日）", _wv, f"第{_w}周",
                             date(year, month, _start), date(year, month, _end)))
            _trend_title = f"{ym} 收支趋势"
        _tmax = max([max(v) for _, v, _, _, _ in _m12], default=ZERO) or ONE
        # 累计结余（逐段累计收入-支出净额，末点=本期结余）；折线单独缩放
        _cum = []
        _run = ZERO
        for _m, _v, _tick, _bs2, _be2 in _m12:
            _run += _v[1] - _v[0]
            _cum.append(_run)
        _W, _H, _base = 720, 230, 196
        _step = _W / max(len(_m12), 1)
        _bars = ""
        for _i, (_m, _v, _tick, _bs2, _be2) in enumerate(_m12):
            if len(_m12) <= 12:
                _x = _i * _step + _step * 0.16
                _bw = _step * 0.3
                _gap = 2
                _rx = 3
            else:
                _bw = max(_step * 0.32, 2.5)
                _gap = 1.5
                _x = _i * _step + (_step - _bw * 2 - _gap) / 2
                _rx = 1.5
            _seg = ""
            for _j, _val in enumerate(_v):
                _h = max(_val, 0) / _tmax * 158
                if _h > 0:
                    _h = max(_h, 2)
                _col = "var(--primary)" if _j == 0 else "#22c55e"
                _seg += (f'<rect x="{_x + _j * (_bw + _gap):.1f}" y="{_base - _h:.1f}" width="{_bw:.1f}" '
                         f'height="{_h:.1f}" rx="{_rx}" fill="{_col}"></rect>')
                # 数值直接标注（tufte，2026-12-28）：桶少时柱顶标紧凑金额，不用悬停猜
                if len(_m12) <= 12 and _val > 0:
                    _av = abs(_val)
                    _vt = (f"{_av / 10000:.1f}".rstrip("0").rstrip(".") + "万"
                           if _av >= 10000 else f"{_av:.0f}")
                    _seg += (f'<text x="{_x + _j * (_bw + _gap) + _bw / 2:.1f}" '
                             f'y="{max(_base - _h - 5, 12):.1f}" font-size="11.5" '
                             f'text-anchor="middle" fill="var(--muted)">{_vt}</text>')
            _bars += (f'<a href="/search?ledger={quote(ledger)}&start={_bs2.isoformat()}&end={_be2.isoformat()}">'
                      f'<title>{_m} 支出 ¥{money(_v[0])} 收入 ¥{money(_v[1])}，点看明细</title>'
                      f'<rect x="{_i * _step:.1f}" y="0" width="{_step:.1f}" height="{_base}" fill="transparent"></rect>'
                      + _seg + '</a>')
            if _tick:
                _bars += (f'<text x="{_x + _bw + _gap / 2:.1f}" y="{_base + 20}" '
                          f'font-size="13" text-anchor="middle" '
                          f'fill="var(--muted)">{_tick}</text>')
        _cum_svg = ""
        if _cum:
            _cmin = min([ZERO] + _cum)
            _cmax = max([ZERO] + _cum)
            if _cmax == _cmin:
                _cmax = _cmin + ONE
            def _cy(_v):
                return (_base - 6) - (_v - _cmin) / (_cmax - _cmin) * (_base - 24)
            _pts = " ".join(f"{_i * _step + _step / 2:.1f},{_cy(_v):.1f}"
                            for _i, _v in enumerate(_cum))
            _zero = (f'<line x1="0" y1="{_cy(ZERO):.1f}" x2="{_W}" y2="{_cy(ZERO):.1f}" '
                     f'stroke="var(--muted)" stroke-dasharray="4 4" opacity="0.5" '
                     f'pointer-events="none"/>') if _cmin < 0 else ""
            _cum_svg = (_zero
                        + f'<polyline points="{_pts}" fill="none" stroke="#3b82f6" '
                          f'stroke-width="2.5" stroke-linejoin="round" pointer-events="none">'
                          f'<title>累计结余末点 ¥{money(_cum[-1])}</title></polyline>'
                        + "".join(f'<circle cx="{_i * _step + _step / 2:.1f}" cy="{_cy(_v):.1f}" '
                                  f'r="3" fill="#3b82f6" pointer-events="none"/>'
                                  for _i, _v in enumerate(_cum)))
        _base_url = f"/stats?ledger={quote(ledger)}&{_period_qs}"
        _trend_switch = "" if (is_year or is_custom) else (
            '<div class="trend-switch">'
            + "".join(
                f'<a href="{_base_url}&trend={_tm}"{" class=\"on\"" if trend_mode == _tm else ""}>{_tl}</a>'
                for _tm, _tl in (("month", "月"), ("week", "周"), ("day", "天")))
            + '</div>')
        # 累计结余折线：天模式默认显示，月/周/全年/自选默认隐藏，开关可打开；
        # 用户显式切换后记 localStorage，切换粒度时保持选择
        _cum_on = trend_mode == "day"
        _cum_style = "" if _cum_on else ' style="display:none"'
        _cum_toggle = (f'<button type="button" class="cum-chip{" on" if _cum_on else ""}" '
                       f'id="cumToggle" data-default="{"1" if _cum_on else "0"}" '
                       f'aria-pressed="{"true" if _cum_on else "false"}">累计结余</button>')
        _cum_js = ('<script>(function(){var btn=document.getElementById("cumToggle");if(!btn)return;'
                   'var cur=false;'
                   'function apply(on){cur=on;btn.classList.toggle("on",on);'
                   'btn.setAttribute("aria-pressed",on?"true":"false");'
                   'document.querySelectorAll("[data-cum-vis]").forEach(function(e){'
                   'e.style.display=on?"":"none"})}'
                   'var saved=null;try{saved=localStorage.getItem("bk-stats-cum")}catch(e){}'
                   'apply(saved===null?btn.dataset.default==="1":saved==="1");'
                   'btn.addEventListener("click",function(){apply(!cur);'
                   'try{localStorage.setItem("bk-stats-cum",cur?"1":"0")}catch(e){}})'
                   '})();</script>')
        _trend_head = f'<div class="trend-head"><h3>{_trend_title}</h3>{_trend_switch}{_cum_toggle}</div>'
        if trend_mode == "day":
            # 挖财式日历方块：周一到周日，日期 + 收入红/支出金额，点某天看当天明细
            _cells = "".join(f'<div class="wd">{_w}</div>' for _w in "一二三四五六日")
            _cells += '<div class="cell blank"></div>' * calendar.monthrange(year, month)[0]
            _tot_e = _tot_i = ZERO
            for _d in range(1, _ndays + 1):
                _e, _i = _by_day.get(_d, [ZERO, ZERO])
                _tot_e += _e
                _tot_i += _i
                _date = f"{ym}-{_d:02d}"
                _cls = "cell" + ("" if (_e or _i) else " zero") + \
                    (" today" if _date == _now.strftime("%Y-%m-%d") else "")
                def _compact(_v):
                    _a = abs(_v)
                    if _a >= 100000:
                        return f"{_a / 10000:.0f}万"
                    if _a >= 10000:
                        return f"{_a / 10000:.1f}".rstrip("0").rstrip(".") + "万"
                    if _a >= 1000:
                        return f"{_a:.0f}"
                    _t = money(_a)
                    return _t[:-3] if _t.endswith(".00") else _t
                _amts = (f'<span class="amt inc" title="收入 ¥{money(_i)}">+{_compact(_i)}</span>' if _i else "") + \
                    (f'<span class="amt exp" title="支出 ¥{money(_e)}">-{_compact(_e)}</span>' if _e else "")
                _cells += (
                    f'<a class="{_cls}" href="/search?ledger={quote(ledger)}'
                    f'&start={_date}&end={_date}">'
                    f'<span class="d">{_d}</span>{_amts}</a>')
            _dcum = []
            _drun = ZERO
            for _d in range(1, _ndays + 1):
                _e, _i = _by_day.get(_d, [ZERO, ZERO])
                _drun += _i - _e
                _dcum.append(_drun)
            _dmin = min([ZERO] + _dcum)
            _dmax = max([ZERO] + _dcum)
            if _dmax == _dmin:
                _dmax = _dmin + ONE
            def _dy(_v):
                return 104 - (_v - _dmin) / (_dmax - _dmin) * 88
            _dstep = 720 / max(_ndays, 1)
            _dpts = " ".join(f"{_i * _dstep + _dstep / 2:.1f},{_dy(_v):.1f}"
                             for _i, _v in enumerate(_dcum))
            _dzero = (f'<line x1="0" y1="{_dy(ZERO):.1f}" x2="720" y2="{_dy(ZERO):.1f}" '
                      f'stroke="var(--muted)" stroke-dasharray="4 4" opacity="0.5"/>') if _dmin < 0 else ""
            trend_svg = (
                f'<div class="chart-card">{_trend_head}'
                f'<div class="day-cal">{_cells}</div>'
                f'<div class="day-total"><span>合计</span>'
                f'<span class="inc">收入 ¥{money(_tot_i)}</span>'
                f'<span>支出 ¥{money(_tot_e)}</span>'
                f'<span>结余 ¥{money(_tot_i - _tot_e)}</span></div>'
                f'<div data-cum-vis{_cum_style}><div class="legend" style="margin-top:10px"><span>'
                f'<i class="line-i" style="background:#3b82f6"></i>累计结余 ¥{money(_dcum[-1])}</span></div>'
                f'<svg viewBox="0 0 720 120" style="width:100%;height:auto" role="img">'
                f'{_dzero}<polyline points="{_dpts}" fill="none" stroke="#3b82f6" '
                f'stroke-width="2.5" stroke-linejoin="round">'
                f'<title>累计结余末点 ¥{money(_dcum[-1])}</title></polyline>'
                f'<line x1="0" y1="110" x2="720" y2="110" stroke="var(--line)"/></svg></div>'
                f'{_cum_js}</div>')
        else:
            trend_svg = (f'<div class="chart-card">{_trend_head}'
                         f'<div class="legend"><span><i style="background:var(--primary)"></i>支出</span>'
                         f'<span><i style="background:#22c55e"></i>收入</span>'
                         f'<span data-cum-vis{_cum_style}><i class="line-i" style="background:#3b82f6"></i>累计结余 ¥{money(_cum[-1])}</span></div>'
                         f'<svg viewBox="0 0 {_W} {_H}" style="width:100%;height:auto" role="img">{_bars}'
                         f'<g data-cum-vis{_cum_style}>{_cum_svg}</g>'
                         f'<line x1="0" y1="{_base}" x2="{_W}" y2="{_base}" stroke="var(--line)"/></svg>'
                         f'<div class="trend-hint">点柱子看该段明细</div>{_cum_js}</div>'
                         if _m12 else f'<div class="chart-card">{_trend_head}<div class="empty">还没有数据</div></div>')
        # 分类占比/排行按支出原额（同日均/使用人/商家）：退款行不计入也不抵减，
        # 摘要大字仍是含退款冲减的净额，退款金额在卡片上注明。
        _cat1 = {}
        for r in lrecs:
            if in_period(r) and r["type"] == "支出" and not is_refund(r):
                _k = r.get("cat1") or "未分类"
                _cat1[_k] = _cat1.get(_k, ZERO) + dec(r["amount"])
        _cat1 = {k: v for k, v in _cat1.items() if v > 0}
        _ctot = sum(_cat1.values())
        # 异常标注（dashboard 思路，2026-12-28）：与上一等长周期比，
        # 大类翻倍且金额够大、或上期没有本期大额新增，标在占比卡上可下钻
        _anom = {}
        if not is_all_years:
            if is_custom:
                _span_d = (_ce - _cs).days + 1
                _ps2, _pe2 = _cs - timedelta(days=_span_d), _cs - timedelta(days=1)
            elif is_year:
                _ps2, _pe2 = date(year - 1, 1, 1), date(year - 1, 12, 31)
            else:
                _pm = _add_months_d(date(year, month, 1), -1)
                _ps2 = _pm
                _pe2 = date(_pm.year, _pm.month, calendar.monthrange(_pm.year, _pm.month)[1])
            _prev_cat = {}
            for r in lrecs:
                if (_ps2.isoformat() <= (r.get("ts") or "")[:10] <= _pe2.isoformat()
                        and r["type"] == "支出" and not is_refund(r)):
                    _k2 = r.get("cat1") or "未分类"
                    _prev_cat[_k2] = _prev_cat.get(_k2, ZERO) + dec(r["amount"])
            for _k2, _v2 in _cat1.items():
                _pv = _prev_cat.get(_k2, ZERO)
                if _pv > 0 and _v2 >= 500 and _v2 >= _pv * 2:
                    _anom[_k2] = f"比上期 {_v2 / _pv:.1f} 倍"
                elif _pv <= 0 and _v2 >= 1000:
                    _anom[_k2] = "上期没有"
        if _ctot > 0:
            _items = sorted(_cat1.items(), key=lambda kv: -kv[1])
            if len(_items) > 7:
                _items = _items[:7] + [("其他", sum(v for _, v in _items[7:]))]
            _acc, _segs, _leg = ZERO, [], ""
            for _i, (_k, _v) in enumerate(_items):
                _pc = _v / _ctot * 100
                _segs.append(f"{_pal[_i % len(_pal)]} {_acc:.2f}% {_acc + _pc:.2f}%")
                _acc += _pc
                _lk = (f"/search?ledger={quote(ledger)}&type={quote('支出')}{_drill_qs}"
                       f"&cat={quote(encode_entity('category', _k, 'expense1', ''))}"
                       if _k != "其他" else "")
                _nm = (f'<a class="nm" href="{_lk}" style="text-decoration:none;color:inherit">{esc(_k)}</a>'
                       if _lk else f'<span class="nm">{esc(_k)}</span>')
                _badge = (f'<span class="anom-badge">{esc(_anom[_k])}</span>'
                          if _k in _anom else "")
                _leg += (f'<div data-tip="{esc(_k)} ¥{money(_v)} · 占 {_pc:.1f}%">'
                         f'<i style="background:{_pal[_i % len(_pal)]}"></i>{_nm}{_badge}'
                         f'<span class="v">¥{money(_v)}</span><span class="pc">{_pc:.1f}%</span></div>')
            _top_k, _top_v = _items[0]
            _anom_line = ""
            if _anom:
                _ak = sorted(_anom, key=lambda k: -_cat1[k])[:3]
                _anom_line = ('<div class="anom-line">⚠ ' + "、".join(
                    f'<a href="/search?ledger={quote(ledger)}&type={quote("支出")}{_drill_qs}'
                    f'&cat={quote(encode_entity("category", k, "expense1", ""))}">{esc(k)}</a>'
                    f' {_anom[k]}（¥{money(_cat1[k])}）' for k in _ak)
                    + '，点类名看明细</div>')
            donut = (f'<div class="chart-card"><h3>'
                     f'<span>{period_label} 支出分类占比</span>'
                     f'<span class="muted" style="margin-left:10px;font-size:14px">'
                     f'{esc(_top_k)}占 {_top_v / _ctot * 100:.0f}%</span>'
                     f'<button type="button" id="catViewToggle" class="btn btn-ghost btn-sm" style="margin-left:8px;padding:3px 10px;font-size:12px;min-height:26px">显示小类</button>'
                     f'</h3>{_anom_line}<div class="donut-wrap">'
                     f'<div class="donut" style="background:conic-gradient({",".join(_segs)})">'
                     f'<div class="donut-c">支出<b>¥{money(_ctot)}</b></div></div>'
                     f'<div class="donut-legend">{_leg}</div></div>'
                     f'<div id="catViewBars" class="cat-view-bars"></div>'
                     + (f'<div class="trend-hint">分类按支出原额，本期退款 ¥{money(m_refund)} 不计入</div>'
                        if m_refund else '')
                     + '</div>')
        else:
            donut = (f'<div class="chart-card"><h3>{period_label} 支出分类占比</h3>'
                     f'<div class="empty">{period_word}没有支出记录</div>'
                     + (f'<div class="trend-hint">分类按支出原额，本期退款 ¥{money(m_refund)} 不计入</div>'
                        if m_refund else '')
                     + '</div>')
        _inc = {}
        for r in lrecs:
            if in_period(r) and r["type"] == "收入":
                _k = r.get("cat2") or "未分类"
                _inc[_k] = _inc.get(_k, ZERO) + dec(r["amount"])
        _itot = sum(_inc.values())
        if _itot > 0:
            _imax = max(_inc.values())
            def _inc_row(k, v):
                _lk = (f"/search?ledger={quote(ledger)}&type={quote('收入')}{_drill_qs}&statsexcl=1"
                       f"&cat={quote(encode_entity('category', '' if k == '未分类' else k, 'income', ''))}")
                return (f'<a class="rank-row" href="{_lk}"><div class="hbar"><div class="top"><span>{esc(k)}</span>'
                        f'<span class="v">¥{money(v)}</span><span class="muted">{v / _itot * 100:.1f}%</span></div>'
                        f'<div class="bar-wrap"><div class="bar inc" style="width:{v / _imax * 100:.1f}%"></div></div></div></a>')
            _rows = "".join(_inc_row(k, v)
                            for k, v in sorted(_inc.items(), key=lambda kv: -kv[1]))
            _itop_k, _itop_v = max(_inc.items(), key=lambda kv: kv[1])
            inc_chart = (f'<div class="chart-card"><h3>{period_label} 收入构成'
                         f'<span class="muted" style="margin-left:10px;font-size:14px">'
                         f'总计 ¥{money(_itot)} · {esc(_itop_k)}占 {_itop_v / _itot * 100:.0f}%'
                         f'</span></h3>{_rows}</div>')
        else:
            inc_chart = f'<div class="chart-card"><h3>{period_label} 收入构成</h3><div class="empty">{period_word}没有收入记录</div></div>'
        # ---- 使用人 / 商家 / 最大单笔 页签卡（本期支出，口径同统计）----
        _members = {}
        _merchants = {}
        _acct_rank = {}
        _big = []
        for r in lrecs:
            if in_period(r) and r["type"] == "支出" and not is_refund(r):
                # 排行按支出原额（退款不进排行，摘要卡仍按净额并注明含退款）
                _mb = r.get("member") or "未填写"
                _members[_mb] = _members.get(_mb, ZERO) + dec(r["amount"])
                if r.get("merchant"):
                    _merchants[r["merchant"]] = _merchants.get(r["merchant"], ZERO) + dec(r["amount"])
                _ak = r.get("account") or "未填写"
                _acct_rank[_ak] = _acct_rank.get(_ak, ZERO) + dec(r["amount"])
                _big.append(r)
        _big = sorted(_big, key=lambda r: -dec(r["amount"]))[:5]
        def _rank_rows(_items, _tot, _kind):
            if not _items:
                return f'<div class="empty">{period_word}没有支出记录</div>'
            _mx = max(v for _, v in _items) or ONE
            def _row(k, v):
                _inner = (f'<div class="hbar"><div class="top"><span>{esc(k)}</span>'
                          f'<span class="v">¥{money(v)}</span><span class="muted">{(v / _tot * 100) if _tot else 0:.1f}%</span></div>'
                          f'<div class="bar-wrap"><div class="bar exp" style="width:{max(min(v / _mx * 100, 100), 0) if _mx else 0:.1f}%"></div></div></div>')
                if _kind == "account" and k == "未填写":
                    return f'<div class="rank-row">{_inner}</div>'
                _name = "" if (_kind == "member" and k == "未填写") else k
                _lk = (f"/search?ledger={quote(ledger)}&type={quote('支出')}{_drill_qs}&norefund=1&statsexcl=1"
                       f"&ent={quote(encode_entity(_kind, _name))}")
                return f'<a class="rank-row" href="{_lk}">{_inner}</a>'
            return "".join(_row(k, v) for k, v in _items)
        _mem_items = sorted(_members.items(), key=lambda kv: -kv[1])
        _mer_items = sorted(_merchants.items(), key=lambda kv: -kv[1])[:10]
        _acct_items = sorted(_acct_rank.items(), key=lambda kv: -kv[1])[:10]
        _big_rows = "".join(
            f'<a class="rank-row" href="/record?id={quote(r["uuid"])}"><div class="hbar"><div class="top">'
            f'<span>{esc((r.get("ts") or "")[:10])} {esc(r.get("cat1") or "")}'
            f'{" / " + esc(r["cat2"]) if r.get("cat2") else ""}'
            f'{" · " + esc(r["merchant"]) if r.get("merchant") else ""}'
            f'{" · " + esc(r["member"]) if r.get("member") else ""}</span>'
            f'<span class="v">¥{money(dec(r["amount"]))}</span></div></div></a>'
            for r in _big) or f'<div class="empty">{period_word}没有支出记录</div>'
        rank_card = (
            '<div class="chart-card"><div class="rank-tabs" role="tablist">'
            '<button type="button" class="on" data-rank-tab="member">使用人</button>'
            '<button type="button" data-rank-tab="merchant">商家</button>'
            '<button type="button" data-rank-tab="account">账户</button>'
            '<button type="button" data-rank-tab="big">最大单笔</button></div>'
            f'<div data-rank-panel="member" style="margin-top:8px">{_rank_rows(_mem_items, sum(_members.values()), 'member')}</div>'
            f'<div data-rank-panel="merchant" style="margin-top:8px" hidden>{_rank_rows(_mer_items, sum(_merchants.values()), 'merchant')}</div>'
            f'<div data-rank-panel="account" style="margin-top:8px" hidden>{_rank_rows(_acct_items, sum(_acct_rank.values()), 'account')}</div>'
            f'<div data-rank-panel="big" style="margin-top:8px" hidden>{_big_rows}</div>'
            '<div class="trend-hint">排行按支出原额，退款不计入排行</div>'
            '<script>(function(){var bs=document.querySelectorAll("[data-rank-tab]");'
            'bs.forEach(function(b){b.addEventListener("click",function(){'
            'bs.forEach(function(x){x.classList.toggle("on",x===b);});'
            'document.querySelectorAll("[data-rank-panel]").forEach(function(pn){'
            'pn.hidden=pn.dataset.rankPanel!==b.dataset.rankTab;});});});})();</script></div>')
        # 账户余额分布（口径同账户页；用全量 recs，不按账本筛选，否则余额会偏小）
        _bal = account_balances(recs)
        _ignore = set(CONFIG.get("ignore_balance", []))
        # 只显示有金额的账户：阈值与 money() 一致（<0.005 显示 0.00，视为无余额），滤掉浮点误差账户
        _pos = sorted(((a, v) for a, v in _bal.items() if v > EPS and a not in _ignore),
                      key=lambda kv: -kv[1])
        _show = _pos[:8]
        if _show:
            _bmax = _show[0][1]
            _rows = "".join(
                f'<div class="hbar"><div class="top">{acct_badge(a)}<span>{esc(a)}</span>'
                f'<span class="v">¥{money(v)}</span></div>'
                f'<div class="bar-wrap"><div class="bar" style="width:{v / _bmax * 100:.1f}%;'
                f'background:{acct_color(a)}"></div></div></div>' for a, v in _show)
            _title = "账户余额分布" + ("（正余额前 8）" if len(_pos) > 8 else "")
            bal_chart = (f'<details class="chart-card bal-fold"><summary>{_title}'
                         f'<span class="chev">展开 ›</span></summary>{_rows}</details>')
        else:
            bal_chart = ('<details class="chart-card bal-fold"><summary>账户余额分布'
                         '<span class="chev">展开 ›</span></summary>'
                         '<div class="empty">没有正余额账户</div></details>')
        def _stats_url(_y2, _m2):
            _u = f"/stats?ledger={quote(ledger)}&y={_y2}&m={_m2}"
            # 同模式翻页保留当前图；全年<->月份切换不带 trend，回到该模式默认图
            return _u + f"&trend={trend_mode}" if (trend_mode in ("month", "week", "day") and (str(_m2) == "all") == is_year) else _u
        def _custom_url(_sel, _s, _e):
            return (f"/stats?ledger={quote(ledger)}&mode=custom&sel={_sel}"
                    f"&start={_s.isoformat()}&end={_e.isoformat()}")
        if is_custom:
            if custom_sel in ("quarter", "week", "day"):
                # 上一/下一平移一个自然周期（锚点传相邻周期内日期）
                _pa = _nat_period(_ce, custom_sel)[0] - timedelta(days=1)
                _na = _ce + timedelta(days=1)
                _ps = _pe = _pa
                _ns = _ne = _na
            elif custom_sel == "1y":
                _ps, _pe = _add_months_d(_cs, -12), _add_months_d(_ce, -12)
                _ns, _ne = _add_months_d(_cs, 12), _add_months_d(_ce, 12)
            else:
                _step = timedelta(days=(_ce - _cs).days + 1)
                _ps, _pe = _cs - _step, _ce - _step
                _ns, _ne = _cs + _step, _ce + _step
            _prev_url = _custom_url(custom_sel, _ps, _pe)
            _next_url = _custom_url(custom_sel, _ns, _ne)
            _sel_lbl = {"quarter": "季", "week": "周", "day": "日",
                        "1y": "年", "30d": "30天", "7d": "7天", "custom": "段"}[custom_sel]
            _prev_lbl, _next_lbl = f"‹ 上一{_sel_lbl}", f"下一{_sel_lbl} ›"
            _pick_lbl = period_label
        elif is_year:
            _prev_url, _next_url = _stats_url(year - 1, "all"), _stats_url(year + 1, "all")
            _prev_lbl, _next_lbl = "‹ 上一年", "下一年 ›"
            _pick_lbl = "全年"
        else:
            _py, _pm = (year - 1, 12) if month == 1 else (year, month - 1)
            _ny, _nm = (year + 1, 1) if month == 12 else (year, month + 1)
            _prev_url, _next_url = _stats_url(_py, _pm), _stats_url(_ny, _nm)
            _prev_lbl, _next_lbl = "‹ 上一月", "下一月 ›"
            _pick_lbl = f"{month}月"
        # 年份行单选：自选 / 全部 / 某年 只高亮一个
        _year_sel = "custom" if is_custom else ("all" if is_all_years else year)
        _year_row = ('<div class="year-row">'
                     f'<button type="button" id="customPickBtn" aria-haspopup="dialog"'
                     f'{" class=\"on\"" if _year_sel == "custom" else ""}>自选 ▾</button>'
                     f'<a href="{_stats_url("all", "all")}"'
                     f'{" class=\"on\"" if _year_sel == "all" else ""}>全部</a>'
                     + "".join(
                         f'<a href="{_stats_url(_yy, month_param)}"'
                         f'{" class=\"on\"" if _yy == _year_sel else ""}>{_yy}年</a>'
                         for _yy in _years) + "</div>")
        _month_grid = (f'<a class="all{" on" if (is_year and not is_all_years and not is_custom) else ""}" href="{_stats_url(year, "all")}">全年</a>'
                       + "".join(
                           f'<a href="{_stats_url(year, _i)}"'
                           f'{" class=\"on\"" if (not is_year and not is_custom and _i == month) else ""}>{_i}月</a>'
                           for _i in range(1, 13)))
        # 月份模式：月份前「全年」、后「本月」（非当前月才显示，跳回当前年月）；全年模式不显示全年
        _mid_extra_l = _mid_extra_r = ""
        if not is_year and not is_custom:
            _mid_extra_l = f'<a class="period-extra" href="{_stats_url(year, "all")}">全年</a>'
            if not (year == _now.year and month == _now.month):
                _mid_extra_r = (f'<a class="period-extra" '
                                f'href="{_stats_url(_now.year, _now.month)}">本月</a>')
        # 自选弹窗：周期与范围互斥、总共只能选一个，点选即应用并关闭（跳新页弹窗默认关）；
        # 「自定义」先在弹窗里露起止日期，点查看才应用关闭。点选回到当前周期/截至今天的范围。
        _cyc_row = "".join(
            f'<a href="{_custom_url(_cy, _today, _today)}"'
            f'{" class=\"on\"" if is_custom and custom_sel == _cy else ""}>{_cl}</a>'
            for _cy, _cl in (("quarter", "季"), ("week", "周"), ("day", "日")))
        _range_row = "".join(
            f'<a href="{_custom_url(_rk, _cs, _ce) if _rk == "custom" else _custom_url(_rk, _today, _today)}"'
            f'{" data-cp-custom=\"1\"" if _rk == "custom" else ""}'
            f'{" class=\"on\"" if is_custom and custom_sel == _rk else ""}>{_rl}</a>'
            for _rk, _rl in (("1y", "近1年"), ("30d", "近30天"), ("7d", "近7天"), ("custom", "自定义")))
        _custom_panel = (
            '<div class="cp-backdrop" id="cpBackdrop" hidden></div>'
            '<div class="custom-panel" id="customPanel" role="dialog" aria-label="自选周期和范围" hidden>'
            '<div class="cp-title">周期</div>'
            f'<div class="cp-row">{_cyc_row}</div>'
            '<div class="cp-title">范围</div>'
            f'<div class="cp-row range">{_range_row}</div>'
            f'<form method="get" action="/stats" class="cp-dates" id="cpDates"{" hidden" if not (is_custom and custom_sel == "custom") else ""}>'
            f'<input type="hidden" name="ledger" value="{esc(ledger)}">'
            '<input type="hidden" name="mode" value="custom">'
            '<input type="hidden" name="sel" value="custom">'
            f'<input type="date" name="start" value="{_cs.isoformat()}">'
            '<span class="muted">~</span>'
            f'<input type="date" name="end" value="{_ce.isoformat()}">'
            '<button type="submit" class="btn btn-primary btn-sm">查看</button></form>'
            '</div>'
            '<script>(function(){'
            'var panel=document.getElementById("customPanel"),'
            'back=document.getElementById("cpBackdrop"),dates=document.getElementById("cpDates");'
            'if(!panel)return;'
            'function close(){panel.hidden=true;if(back)back.hidden=true;}'
            'document.querySelectorAll("#customPickBtn").forEach(function(btn){'
            'btn.addEventListener("click",function(e){e.stopPropagation();'
            'var open=panel.hidden;panel.hidden=!open;if(back)back.hidden=!open;});});'
            'if(back)back.addEventListener("click",close);'
            'document.addEventListener("keydown",function(e){if(e.key==="Escape")close();});'
            'panel.querySelectorAll(".cp-row a").forEach(function(a){'
            'a.addEventListener("click",function(e){'
            'panel.querySelectorAll(".cp-row a").forEach(function(x){x.classList.remove("on");});'
            'a.classList.add("on");'
            'if(a.dataset.cpCustom){e.preventDefault();if(dates)dates.hidden=false;return;}'
            'close();});});'
            'document.querySelectorAll(".year-row a").forEach(function(a){'
            'a.addEventListener("click",function(){'
            'document.querySelectorAll(".year-row .on").forEach(function(x){x.classList.remove("on");});'
            'a.classList.add("on");});});'
            '})();</script>')
        if is_custom:
            month_nav = (_year_row + _custom_panel
                         + f'<div class="period-nav"><a href="{_prev_url}">{_prev_lbl}</a>'
                         + f'<div class="period-mid"><span class="period-label">{period_label}</span></div>'
                         + f'<a href="{_next_url}">{_next_lbl}</a></div>')
        elif is_all_years:
            month_nav = _year_row + _custom_panel
        else:
            month_nav = (
            _year_row + _custom_panel
            + f'<div class="period-nav"><a href="{_prev_url}">{_prev_lbl}</a>'
            + '<div class="period-mid">' + _mid_extra_l
            + f'<details class="month-pick"><summary>{_pick_lbl} ▾</summary>'
            + f'<div class="month-sheet"><div class="ms-title">{year}年 · 选择月份</div>'
            + f'<div class="month-grid">{_month_grid}</div></div></details>'
                + _mid_extra_r + '</div>'
                + f'<a href="{_next_url}">{_next_lbl}</a></div>')
        body = (""
                + month_nav + month_card + net_card + trend_svg + '<div class="chart-grid">' + donut + inc_chart + '</div>' + rank_card + bal_chart + pend_line
                + (
                    f'<details class="cat-group"><summary class="cat-group-summary">'
                    f'<span><span class="cat-dot" style="background:#eab308"></span>{period_label} 标签支出 '
                    f'<span class="muted">（{len(tags)} 个标签）</span></span>'
                    f'<span class="cat-group-amt">¥{money(sum(tags.values())) or ZERO}<span class="muted cat-group-pc">'
                    f'{(sum(tags.values()) / cat_total * 100) if cat_total else 0:.1f}%</span></span></summary>'
                    + (f'<table><tr><th>标签</th><th class="num">金额</th></tr>{trows or ""}</table>'
                       if tags else f'<p class="muted" style="padding:10px 14px">{period_word}支出没有带标签的记录</p>')
                    + '</details>' if tags else ''))
        # 统计页：支出分类 donut 切换大类/小类
        cat_toggle_js = ""
        if _ctot > 0:
            # 服务端把两套数据都传给前端
            _cat1_items = sorted(_cat1.items(), key=lambda kv: -kv[1])
            _cat1_items7 = _cat1_items[:7] if len(_cat1_items) > 7 else _cat1_items
            _cat1_other = sum(v for _, v in _cat1_items[7:]) if len(_cat1_items) > 7 else ZERO
            # 上一周期大类金额（排行环比用，口径同本期：支出原额，退款不计）
            _prev_cat1 = {}
            if _prev_s:
                for r in lrecs:
                    if _prev_s.isoformat() <= (r.get("ts") or "")[:10] <= _prev_e.isoformat() \
                            and r["type"] == "支出" and not is_refund(r):
                        _k = r.get("cat1") or "未分类"
                        _prev_cat1[_k] = _prev_cat1.get(_k, ZERO) + dec(r["amount"])
            _cat1_js = [(k, fnum(v), fnum(_prev_cat1.get(k, ZERO)), k, "") for k, v in _cat1_items]
            _cat1_donut_js = [(k, fnum(v), None, k, "") for k, v in _cat1_items7] + \
                ([("其他", fnum(_cat1_other), None, "", "")] if _cat1_other > 0 else [])
            # 完整小类数据（按 cat1 分组）
            _cat2_by_cat1 = {}
            for r in lrecs:
                if in_period(r) and r["type"] == "支出" and not is_refund(r):
                    _c1 = r.get("cat1") or "未分类"
                    _c2 = r.get("cat2") or "未分类"
                    _amt = dec(r["amount"])
                    _cat2_by_cat1.setdefault(_c1, {})
                    _cat2_by_cat1[_c1][_c2] = _cat2_by_cat1[_c1].get(_c2, ZERO) + _amt
            _cat2_by_cat1 = {k: {k2: fnum(v2) for k2, v2 in v.items()}
                             for k, v in _cat2_by_cat1.items()}
            cat_toggle_js = f"""
<script>
(function(){{
  function money(x){{var v=parseFloat(x);if(isNaN(v))v=0;if(Math.abs(v)<0.005)v=0;return v.toFixed(2);}}
  function esc(s){{return String(s).replace(/[&<>"']/g,function(c){{return {{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}}[c];}});}}
  // 1) 环形图 + 横向百分条切换（catViewToggle + catViewBars）
  var CAT1 = {json.dumps(_cat1_js, ensure_ascii=False)};
  var CAT1_DONUT = {json.dumps(_cat1_donut_js, ensure_ascii=False)};
  var CAT2_BY_C1 = {json.dumps(_cat2_by_cat1, ensure_ascii=False)};
  var CTOT = {fnum(_ctot)};
  var PAL = {json.dumps(_pal, ensure_ascii=False)};
  var donutToggle = document.getElementById('catViewToggle');
  var barsBox = document.getElementById('catViewBars');
  var isBigDonut = true;
  function catLink(d){{
    if(!d[3]) return '';
    var ent=JSON.stringify(['category', d[4]?'expense2':'expense1', d[4]?d[3]:'', d[4]||d[3]]);
    return '/search?ledger='+encodeURIComponent('{ledger}')+'&type='+encodeURIComponent('支出')+'{_drill_qs}&cat='+encodeURIComponent(ent);
  }}
  function cmpTxt(cur, prev){{
    if(prev===undefined||prev===null) return '';
    if(!prev) return '<span class="muted">环比 —</span>';
    var pc=(cur-prev)/prev*100;
    if(Math.abs(pc)<0.05) return '<span class="muted">环比 —</span>';
    return '<span class="muted">环比 '+(pc>0?'↑':'↓')+Math.abs(pc).toFixed(1)+'%</span>';
  }}
  function renderBars(data, title, bigMode){{
    if(!data.length){{ barsBox.innerHTML='<p class="muted">无数据</p>'; return; }}
    var maxV = data[0][1];
    barsBox.innerHTML = '<h4 style="margin:12px 0 6px">'+title+'</h4>'
      + data.map(function(d,i){{
        var pc = (d[1]/CTOT*100).toFixed(1);
        var link = catLink(d);
        var col = PAL[i%PAL.length];
        if(!bigMode){{
          return (link?'<a class="rank-row" href="'+link+'">':'<div class="rank-row">')+'<div class="hbar"><div class="top"><span style="display:inline-flex;align-items:center;gap:6px;min-width:0">'
            + '<i style="width:8px;height:8px;border-radius:50%;flex:none;background:'+col+'"></i>'+esc(d[0])
            + '</span><span class="v">¥'+money(d[1])+'</span><span class="muted">'+pc+'%</span>'+cmpTxt(d[1],d[2])+'</div>'
            + '<div class="bar-wrap"><div class="bar exp" style="width:'+(d[1]/maxV*100).toFixed(1)+'%;background:'+col+'"></div></div></div>'+(link?'</a>':'</div>');
        }}
        var subs = CAT2_BY_C1[d[0]] || {{}};
        var subItems = Object.keys(subs).map(function(k){{return [k, subs[k]];}})
          .filter(function(x){{return x[1]!==0;}})
          .sort(function(a,b){{return b[1]-a[1];}});
        var subHtml = subItems.map(function(x){{
          var spc = d[1] ? x[1]/d[1]*100 : 0;
          var w = Math.max(0, Math.min(100, spc));
          var slink = catLink([x[0], x[1], null, d[0], x[0]]);
          return '<a class="rank-row cat-sub" href="'+slink+'"><div class="hbar"><div class="top">'
            + '<span style="min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap">'+esc(x[0])+'</span>'
            + '<span class="v">¥'+money(x[1])+'</span><span class="muted">'+spc.toFixed(1)+'%</span></div>'
            + '<div class="bar-wrap"><div class="bar exp" style="width:'+w.toFixed(1)+'%;background:'+col+';opacity:.5"></div></div></div></a>';
        }}).join("");
        return '<div class="cat-rank-item"><div class="hbar cat-rank-head"><div class="top">'
          + '<button type="button" class="cat-toggle" aria-expanded="false"><span class="chev">▸</span>'
          + '<i style="width:8px;height:8px;border-radius:50%;flex:none;background:'+col+'"></i>'+esc(d[0])+'</button>'
          + '<span class="v">¥'+money(d[1])+'</span><span class="muted">'+pc+'%</span>'+cmpTxt(d[1],d[2])
          + (link?'<a class="cat-detail" href="'+link+'">明细 ›</a>':'')
          + '</div><div class="bar-wrap"><div class="bar exp" style="width:'+(d[1]/maxV*100).toFixed(1)+'%;background:'+col+'"></div></div></div>'
          + '<div class="cat-subs" hidden>'+(subHtml||'<p class="muted" style="margin:6px 0">没有小类</p>')+'</div></div>';
      }}).join("");
    if(bigMode){{
      barsBox.querySelectorAll('.cat-rank-head').forEach(function(head){{
        head.addEventListener('click',function(e){{
          if(e.target.closest('a')) return;
          var item=head.parentElement, panel=item.querySelector('.cat-subs');
          var open=panel.hidden;
          panel.hidden=!open;
          item.classList.toggle('open',open);
          var btn=head.querySelector('.cat-toggle');
          if(btn) btn.setAttribute('aria-expanded',open?'true':'false');
        }});
      }});
    }}
  }}
  function renderDonut(data){{
    var acc=0, segs="", leg="";
    data.forEach(function(d,i){{
      var pc=d[1]/CTOT*100;
      segs+=PAL[i%PAL.length]+" "+acc.toFixed(2)+"% "+(acc+pc).toFixed(2)+"%";
      acc+=pc;
      var _lk=catLink(d);
      leg+='<div><i style="background:'+PAL[i%PAL.length]+'"></i>'+(_lk?'<a href="'+_lk+'" style="text-decoration:none;color:inherit">'+esc(d[0])+'</a>':'<span>'+esc(d[0])+'</span>')
        +'<span class="v">¥'+money(d[1])+'</span><span class="pc">'+pc.toFixed(1)+'%</span></div>';
    }});
    var donutEl=document.querySelector('.donut');
    var legEl=document.querySelector('.donut-legend');
    if(donutEl) donutEl.style.background='conic-gradient('+segs+')';
    if(legEl) legEl.innerHTML=leg;
  }}
  if(donutToggle){{
    donutToggle.addEventListener('click',function(){{
      isBigDonut=!isBigDonut;
      donutToggle.textContent=isBigDonut?'显示小类':'显示大类';
      if(isBigDonut){{
        renderDonut(CAT1_DONUT);
        renderBars(CAT1, '支出分类排行', true);
      }}else{{
        var flat=[];
        for(var c1 in CAT2_BY_C1){{
          for(var c2 in CAT2_BY_C1[c1]) flat.push([c1+' / '+c2, CAT2_BY_C1[c1][c2], null, c1, c2]);
        }}
        flat.sort(function(a,b){{return b[1]-a[1];}});
        var donutData=flat.slice(0,7);
        var other=flat.slice(7).reduce(function(s,d){{return s+d[1];}},0);
        if(other>0) donutData.push(['其他',other,null,'','']);
        renderDonut(donutData);
        renderBars(flat.slice(0,20), '小类金额（前 20）', false);
      }}
    }});
  }}
  // 初始渲染
  if(isBigDonut){{ renderBars(CAT1, '支出分类排行', true); }}

}})();
</script>
"""

        body += cat_toggle_js

        self._send(page("统计", "", body, tab="stats",
                        ledger_html=ledger_topbar("/stats", recs, ledger,
                                                  keep=({"mode": "custom", "sel": custom_sel,
                                                         "start": _cs.isoformat(), "end": _ce.isoformat(),
                                                         } if is_custom else
                                                        {"y": y_param, "m": month_param}),
                                                  allow_all=True)))

    def _search(self, recs, get):
        rows, _sp = search_filter(recs, get)
        q, ledger, rb = _sp["q"], _sp["ledger"], _sp["rb"]
        refund_only, no_refund = _sp["refund_only"], _sp["no_refund"]
        stats_excl, attach_only = _sp["stats_excl"], _sp["attach_only"]
        _cat_raw, _cat_ent = _sp["cat_raw"], _sp["cat_ent"]
        _ent_raw, _ent = _sp["ent_raw"], _sp["ent"]
        _t, start, end = _sp["type"], _sp["start"], _sp["end"]
        try:
            _page = max(1, int(get("page", "1")))
        except ValueError:
            _page = 1
        _pagesz = 200
        _summary_rows = rows
        rows = merged_display_rows(rows)  # 0 本金+利息合并一笔显示/计数
        _total = len(rows)
        # 汇总按当前筛选的全部结果算（不是本页）：支出净额含退款冲减，
        # 转账与借贷另列、不计入收入/支出/结余，避免重复计。
        _inc = sum(dec(r["amount"]) for r in _summary_rows if r["type"] == "收入")
        _exp = sum(exp_amount(r) for r in _summary_rows if r["type"] == "支出")
        _refund = sum(dec(r["amount"]) for r in _summary_rows if is_refund(r))
        _transfer = sum(dec(r["amount"]) for r in _summary_rows if effective_type(r) == "转账")
        _loan_in = sum(dec(r["amount"]) for r in _summary_rows
                       if effective_type(r) in ("借入", "收款"))
        _loan_out = sum(dec(r["amount"]) for r in _summary_rows
                        if effective_type(r) in ("借出", "还款"))
        _summary = (
            '<div class="search-summary"><div class="search-summary-grid">'
            f'<div><span class="k">笔数</span><span class="v">{_total} 笔</span></div>'
            f'<div><span class="k">收入合计</span><span class="v inc">¥{money(_inc)}</span></div>'
            f'<div><span class="k">支出合计</span><span class="v exp">¥{money(_exp)}</span></div>'
            f'<div><span class="k">结余</span><span class="v">¥{money(_inc - _exp)}</span></div>'
            '</div><div class="search-summary-note">'
            f'转账 <b>¥{money(_transfer)}</b>　借入/收款 <b>¥{money(_loan_in)}</b>　'
            f'借出/还款 <b>¥{money(_loan_out)}</b>（不计入收/支）'
            + (f'　含退款 ¥{money(_refund)}（已冲减支出）' if _refund else '')
            + '</div></div>')
        rows = rows[(_page - 1) * _pagesz:_page * _pagesz]
        type_opts = "".join(f'<option value="{t}"{" selected" if t == _t else ""}>{t}</option>'
                            for t in ("收入", "支出", "转账"))
        type_opts += ('<optgroup label="借贷">'
                      f'<option value="借贷"{" selected" if _t == "借贷" else ""}>借贷（全部）</option>'
                      + "".join(f'<option value="{t}"{" selected" if t == _t else ""}>{t}</option>'
                                for t in ("借入", "借出", "还款", "收款"))
                      + '</optgroup>')
        rbopts = "".join(f'<option value="{v}"{" selected" if v == rb else ""}>{lbl}</option>'
                         for v, lbl in (("", "全部"), ("1", "待报销"), ("2", "已报销"), ("any", "报销相关")))
        _pages = (_total + _pagesz - 1) // _pagesz if _total else 1
        def _page_url(p):
            qs = []
            if q: qs.append(f'q={quote(q)}')
            if _t: qs.append(f'type={quote(_t)}')
            if start: qs.append(f'start={quote(start)}')
            if end: qs.append(f'end={quote(end)}')
            if ledger != ALL_LEDGERS: qs.append(f'ledger={quote(ledger)}')
            if rb: qs.append(f'rb={rb}')
            if refund_only: qs.append('refund=1')
            if no_refund: qs.append('norefund=1')
            if stats_excl: qs.append('statsexcl=1')
            if attach_only: qs.append('attach=1')
            if _cat_raw: qs.append(f'cat={quote(_cat_raw)}')
            if _ent_raw: qs.append(f'ent={quote(_ent_raw)}')
            qs.append(f'page={p}')
            return '/search?' + '&'.join(qs)
        _pg = ''
        if _pages > 1:
            _pg = '<div class="search-pager">'
            if _page > 1:
                _pg += f'<a href="{_page_url(_page-1)}">上一页</a>'
            _pg += f'<span class="pager-now">{_page} / {_pages}</span>'
            if _page < _pages:
                _pg += f'<a href="{_page_url(_page+1)}">下一页</a>'
            _pg += f'<span class="pager-meta">共 {_total} 笔，每页 {_pagesz} 笔</span></div>'
        body = (f'<form method="get" action="/search" class="search-filter"><div class="row"><div><label>搜关键词</label>'
                f'<input name="q" value="{esc(q)}" placeholder="备注/商家/类别/使用人/账户/标签/金额"></div>'
                f'<div><label>类型</label><select name="type"><option value="">全部</option>{type_opts}</select></div>'
                f'<div><label>起始</label><input type="date" name="start" value="{esc(start)}"></div>'
                f'<div><label>截止</label><input type="date" name="end" value="{esc(end)}"></div>'
                f'<input type="hidden" name="ledger" value="{esc(ledger)}">'
                + (f'<input type="hidden" name="cat" value="{esc(_cat_raw)}">' if _cat_raw else '')
                + (f'<input type="hidden" name="ent" value="{esc(_ent_raw)}">' if _ent_raw else '')
                + ('<input type="hidden" name="refund" value="1">' if refund_only else '')
                + ('<input type="hidden" name="norefund" value="1">' if no_refund else '')
                + ('<input type="hidden" name="statsexcl" value="1">' if stats_excl else '')
                + f'<div><label>附件</label><select name="attach"><option value="">全部</option>'
                  f'<option value="1"{" selected" if attach_only else ""}>有附件</option></select></div>'
                + f'<div style="display:none"><label>报销状态</label><select name="rb">{rbopts}</select></div>'
                f'<div class="search-actions"><button type="submit">搜索</button><a class="btn btn-outline" href="/search?ledger={esc(ledger)}">清除</a></div></div></form>'
                + (f'<div class="cat-filter-bar">退款筛选<span class="cat-chip">退款明细</span>'
                   f'<span>共 {_total} 笔</span><a href="/settings/refund">返回退款管理</a>{_summary}</div>'
                   if refund_only else
                   f'<div class="cat-filter-bar">附件筛选<span class="cat-chip">有附件</span>'
                   f'<span>共 {_total} 笔</span><a href="/settings/attach">返回附件管理</a>{_summary}</div>'
                   if attach_only else
                   f'<div class="cat-filter-bar">类别筛选<span class="cat-chip">{esc(entity_label(_cat_ent))}</span>'
                   f'<span>共 {_total} 笔</span><a href="/settings/cats">返回类别管理</a>{_summary}</div>'
                   if _cat_ent else
                   f'<div class="cat-filter-bar">{ENTITY_KINDS[_ent["kind"]]}筛选'
                   f'<span class="cat-chip">{esc(entity_label(_ent))}</span>'
                   f'<span>共 {_total} 笔</span>'
                   f'<a href="/settings/{ENTITY_SECTION[_ent["kind"]]}">'
                   f'返回{ENTITY_KINDS[_ent["kind"]]}管理</a>{_summary}</div>'
                   if _ent else _summary)
                + f"{_pg}" + table(rows, show_ledger=True,
                                   toolbar_left=f"共 {_total} 笔",
                                   toolbar_extra=(
                                       '<a class="tool-pill" title="导出当前搜索结果 Excel" '
                                       'href="/export?page=1&scope=search&'
                                       + _page_url(1).split("?", 1)[1].rsplit("&page=", 1)[0]
                                       + '">导出</a>')))
        self._send(page("搜索", "", body, tab="month",
                        ledger_html=ledger_topbar("/search", recs, ledger,
                                                  keep={"q": q, "rb": rb, "type": _t, "start": start, "end": end, "cat": _cat_raw,
                                                        "ent": _ent_raw,
                                                        "refund": "1" if refund_only else "",
                                                        "norefund": "1" if no_refund else "",
                                                        "statsexcl": "1" if stats_excl else "",
                                                        "attach": "1" if attach_only else ""},
                                                  allow_all=True)))

    def _reimburse(self, recs, get):
        """报销管理：列出待报销，勾选后填报销金额，保存即生成一笔报销款收入，并把勾选的改成已报销。"""
        done = get("done", "") == "1"
        pend = [r for r in recs if r["type"] == "支出" and reimburse_status(r) == 1]
        pend.sort(key=lambda r: (r["ts"], r.get("updated_at") or r["ts"]), reverse=True)  # 最新在上面（日期倒序）
        total = sum(dec(r["amount"]) for r in pend)
        done_n = [r for r in recs if r["type"] == "支出" and reimburse_status(r) == 2]
        if pend:
            def _rb_row(r):
                _sub = " · ".join(x for x in (
                    r["ts"][:10], r["ledger"], r.get("account", ""),
                    r.get("merchant", ""), r.get("member", "")) if x)
                _note = esc(r.get("note", ""))
                return (
                    f'<div class="app-row rb-row" id="rb-{r["uuid"]}" title="点行查看" '
                    f'onclick="location.href=\'/record?id={r["uuid"]}\'">'
                    f'<input type="checkbox" name="ids" value="{r["uuid"]}" '
                    f'data-amt="{fnum(r["amount"]):.2f}" checked aria-label="勾选这笔" '
                    f'onclick="event.stopPropagation()">'
                    f'<span class="mid">'
                    f'<span class="nm">{esc(cat_label(r))}</span>'
                    f'<span class="sub" style="display:block">{esc(_sub)}</span>'
                    + (f'<span class="sub" style="display:block">{_note}</span>' if _note else "")
                    + f'</span>'
                    f'<span class="amt">¥{money(r["amount"])}'
                    f'<span class="st">待报销</span></span>'
                    f'{rec_ops(r, show_rb=False)}</div>')
            table_html = (
                '<div class="list-card">'
                '<label class="app-row rb-row"><input type="checkbox" id="rbAll" checked>'
                '<span class="mid"><span class="nm">全选</span>'
                f'<span class="sub" style="display:block">共 {len(pend)} 笔，点记录看详情</span></span></label>'
                + "".join(_rb_row(r) for r in pend) + '</div>')
        else:
            table_html = '<div class="empty">没有待报销的记录</div>'
        accts = visible_accounts(recs)
        if "现金" not in accts:
            accts = ["现金"] + accts
        aopts = "".join(f'<option{" selected" if a == "现金" else ""}>{esc(a)}</option>' for a in accts)
        today = datetime.now().strftime("%Y-%m-%d")
        msg = '<p><b>已保存报销款，勾选的已改成已报销。</b></p>' if done else ""
        rb_js = ('<script>function rbSum(){var t=0;document.querySelectorAll(\'input[name="ids"]:checked\')'
                 '.forEach(function(c){t+=parseFloat(c.getAttribute("data-amt"))||0;});'
                 'var a=document.getElementById("rbAmt");if(a)a.value=t.toFixed(2);}'
                 'document.querySelectorAll(\'input[name="ids"]\').forEach(function(c){c.addEventListener("change",rbSum);});'
                 'var all=document.getElementById("rbAll");if(all){all.addEventListener("change",function(){'
                 'document.querySelectorAll(\'input[name="ids"]\').forEach(function(c){c.checked=all.checked;});rbSum();});}'
                 'rbSum();</script>')
        body = (f"<h2>待报销 <span class=\"pill\">{len(pend)} 笔 · 合计 ¥{money(total)}</span></h2>"
                + msg +
                f'<form method="post" action="/reimburse">'
                f"{table_html}"
                f'<div class="card"><h3>填写报销款</h3><div class="grid2">'
                f'<div><label>报销金额（元，默认等于勾选合计）</label><div class="amount-wrap"><span class="yen">¥</span>'
                f'<input type="number" step="0.01" inputmode="decimal" id="rbAmt" name="amount" value="{total:.2f}" required></div></div>'
                f'<div><label>报销日期</label><input type="date" name="date" value="{today}" required></div>'
                f'<div><label>到账账户</label><select name="account">{aopts}</select></div>'
                f'<div><label>账本</label>{ledger_select(recs, default_ledger())}</div>'
                f'<div class="full"><label>备注（可选）</label><input name="note" placeholder="比如：社保报销、公司报销"></div>'
                f'</div><div class="form-actions"><button type="submit">保存报销</button></div></div>'
                f"{rb_js}"
                f'</form>'
                f'<p class="muted">已报销 {len(done_n)} 笔 · <a href="/search?rb=2">查看已报销</a> · <a href="/search?rb=1">待报销列表</a></p>')
        self._send(page("报销管理", "", body, tab="stats"))

    # ---- 账户列表 ----

    # ---- 信用卡还款看板（参考云闪付还款列表 / 手工「欠的钱」表）----
    def _cards(self, recs, get):
        """每张信用卡：已出账应还、已还、还差、到期日、本周期已花、当前欠款。
        应还=出账日时点欠款（含此前未还）；已还=出账后转入还款合计（封顶应还）；
        本周期已花=出账后净新增（支出/转出减退款/收入，还款不计）。
        还款日优先 config due_day，未设按银行免息期推算并标注「推算」。"""
        import calendar as _cal
        today = date.today()
        hid = hidden_accounts()
        names = [a for a in settings_accounts(recs)
                 if acct_group(a) == "信用卡" and a not in hid]
        # 各银行常见免息期（天）：还款日未设时推算，用户在账户设置填了以设置为准
        grace = [("交行", 25), ("交通", 25), ("工行", 25), ("工商", 25),
                 ("顺德", 24), ("广发", 19), ("平安", 19)]
        cards = []
        for a in names:
            meta = acct_meta(a)
            sd, due_day = meta["statement_day"], meta["due_day"]
            est = False
            if not sd and "花呗" in a:
                sd, due_day, est = 1, due_day or 10, not due_day
            bal_now = sum(acct_delta(r, a) for r in recs)
            debt_now = -bal_now
            if abs(debt_now) < EPS:
                debt_now = ZERO
            if not sd:
                cards.append(dict(name=a, sd=None, due_day=due_day,
                                  due_day_mode=meta.get("due_day_mode", "fixed"),
                                  stmt=None,
                                  due=None, est=False, billed=ZERO, repaid=ZERO,
                                  remain=max(debt_now, ZERO), spent=ZERO,
                                  debt=debt_now, refund=ZERO, status="未设账单日",
                                  cls="none", days=None, expiry=meta.get("expiry") or ""))
                continue
            y, m = today.year, today.month
            if today.day < sd:
                m -= 1
                if m == 0:
                    y, m = y - 1, 12
            stmt = date(y, m, min(sd, _cal.monthrange(y, m)[1]))
            bal_stmt = sum(acct_delta(r, a) for r in recs if r["ts"][:10] <= stmt.isoformat())
            billed = max(-bal_stmt, ZERO)
            if billed < EPS:
                billed = ZERO
            repaid_raw = ZERO
            delta_after = ZERO
            refund = ZERO
            for r in recs:
                if r["ts"][:10] <= stmt.isoformat():
                    continue
                d = acct_delta(r, a)
                delta_after += d
                if r.get("account2") == a and r["type"] == "转账":
                    repaid_raw += dec(r["amount"])
                if r["type"] == "支出" and r.get("account") == a and is_refund(r):
                    refund += dec(r["amount"])
            repaid = min(repaid_raw, billed)
            remain = billed - repaid
            if remain < EPS:
                remain = ZERO
            spent = -(delta_after - repaid_raw)  # 净新增：消费/转出 - 退款/收入
            if abs(spent) < EPS:
                spent = ZERO
            if due_day:
                mode = meta.get("due_day_mode") or "fixed"
                if mode == "offset":
                    # 账单日后 N 天：直接在出账日加天数（自动跨月）
                    due = stmt + timedelta(days=int(due_day))
                else:
                    dy, dm = stmt.year, stmt.month
                    # 还款日在出账日之后：due_day<=sd 归下月，否则同月
                    if due_day <= sd:
                        dm += 1
                        if dm > 12:
                            dy, dm = dy + 1, 1
                    due = date(dy, dm, min(due_day, _cal.monthrange(dy, dm)[1]))
            else:
                g = next((v for k, v in grace if k in a), 20)
                due = stmt + timedelta(days=g)
                est = True
            days = (due - today).days
            if billed <= 0:
                status, cls = ("未出账", "none") if debt_now > EPS else ("本期无欠款", "none")
            elif remain <= 0:
                status, cls = "已还清", "paid"
            elif repaid > 0:
                status, cls = "部分已还", "partial"
            else:
                status, cls = "未还清", "unpaid"
            cards.append(dict(name=a, sd=sd, due_day=due_day,
                              due_day_mode=meta.get("due_day_mode", "fixed"),
                              stmt=stmt, due=due,
                              est=est, billed=billed, repaid=repaid, remain=remain,
                              spent=spent, debt=debt_now, refund=refund,
                              status=status, cls=cls, days=days,
                              expiry=meta.get("expiry") or ""))
        # 年费状态：只存到期月份，年份自动算下一次到期；次数=到期月往前12个月周期内支出笔数（退款不算）
        for c in cards:
            rule = acct_meta(c["name"]).get("annual_fee_rule") or {}
            c["fee_rule"] = rule
            c["fee_text"] = ""
            c["fee_alert"] = False
            c["fee_eff"] = None  # 下一次年费到期 YYYY-MM，年费排序用
            mode = rule.get("mode", "")
            if not mode:
                c["fee_bucket"], c["fee_remain_n"] = 3, 0
                c["fee_months_left"] = None
                continue
            em = fee_due_month(rule)
            eff = None
            months_left = None
            if em:
                # 只存月份，年份自动算：本月未过算今年本月，已过算明年同月
                ey = today.year if em >= today.month else today.year + 1
                eff = f"{ey:04d}-{em:02d}"
                months_left = (ey - today.year) * 12 + em - today.month
                c["fee_eff"] = f"{ey:04d}-{em:02d}"  # 下一次年费到期 YYYY-MM（年费排序用）
                start = f"{ey - 1:04d}-{em:02d}-01"
                cyc = [r for r in recs if r.get("account") == c["name"]
                       and r["type"] == "支出" and not is_refund(r)
                       and r["ts"][:10] >= start]
            else:
                cyc = []
            n = len(cyc)
            spent_amt = sum(dec(r["amount"]) for r in cyc)
            need = rule.get("need")
            fee_amt = acct_meta(c["name"]).get("annual_fee")
            when = f"{eff} 到期" if eff else "到期月未设"
            if mode == "free":
                c["fee_text"] = f"年费：无条件免 · {when}"
            elif mode == "valid":
                c["fee_text"] = f"年费：有效期内免 · {when}"
            elif mode == "none":
                c["fee_text"] = f"年费：不免" + (f" ¥{money(fee_amt)}" if fee_amt else "") + f" · {when}"
                c["fee_alert"] = months_left is not None and months_left <= 3
            elif mode == "count" and need:
                met = n >= need
                c["fee_text"] = (f"年费：刷{int(need)}次免 · {when} · 已刷 {n} 次"
                                 + (" · 已达标" if met else f" · 还差 {int(need) - n} 次"))
                c["fee_alert"] = (not met and months_left is not None and months_left <= 3)
            elif mode == "points" and need:
                c["fee_text"] = (f"年费：{int(need)}积分免"
                                 + (f"（年费 ¥{money(fee_amt)}）" if fee_amt else "")
                                 + f" · {when} · 本周期已消费 ¥{money(spent_amt)}，积分请在银行App核对")
                c["fee_alert"] = months_left is not None and months_left <= 3
            elif mode == "amount" and need:
                met = spent_amt >= need
                c["fee_text"] = (f"年费：消费¥{money(need)}免 · {when} · 已消费 ¥{money(spent_amt)}"
                                 + (" · 已达标" if met else f" · 还差 ¥{money(need - spent_amt)}"))
                c["fee_alert"] = (not met and months_left is not None and months_left <= 3)
            c["fee_months_left"] = months_left
            # 年费排序档位（主人定的顺序）：
            #   0 还没达标（仍有年费没达标）
            #   1 积分（积分无法判断，在不免前面）
            #   2 不免（年费不免）
            #   3 未获取到（没设年费规则，在不免和积分后面）
            #   4 已达标（刷次/金额已达标）
            #   5 有效期内免（卡在有效期内免）
            #   6 无条件免（免费类放最后）
            _fm = rule.get("mode", "")
            if mode == "count" and need:
                c["fee_bucket"], c["fee_remain_n"] = (4, 0) if n >= need else (0, int(need) - n)
            elif mode == "amount" and need:
                _fee_gap_amt = dec(need) - spent_amt
                c["fee_bucket"], c["fee_remain_n"] = (4, 0) if spent_amt >= need else (0, _fee_gap_amt)
            elif mode == "points":
                c["fee_bucket"], c["fee_remain_n"] = (1, 0)
            elif mode == "none":
                c["fee_bucket"], c["fee_remain_n"] = (2, 0)
            elif mode == "valid":
                c["fee_bucket"], c["fee_remain_n"] = (5, 0)
            elif mode == "free":
                c["fee_bucket"], c["fee_remain_n"] = (6, 0)
            elif not mode:
                c["fee_bucket"], c["fee_remain_n"] = (3, 0)
            else:
                c["fee_bucket"], c["fee_remain_n"] = (3, 0)
        def sort_key(c):
            if c["remain"] > 0:
                grp = 0
            elif c["status"] == "未出账" or c["debt"] > EPS:
                grp = 1
            else:
                grp = 2
            return (grp, c["due"] or date(9999, 1, 1), -c["remain"], c["name"])
        def grp_of(c):
            if c["remain"] > 0:
                return 0
            if c["status"] == "未出账" or c["debt"] > EPS:
                return 1
            return 2
        cards.sort(key=sort_key)
        tot_billed = sum(c["billed"] for c in cards)
        tot_remain = sum(c["remain"] for c in cards)
        n_paid = sum(1 for c in cards if c["status"] in ("已还清", "本期无欠款"))
        upcoming = [c for c in cards if c["remain"] > 0 and c["due"]]
        nearest = min(upcoming, key=lambda c: c["due"]) if upcoming else None
        fee_alerts = [c for c in cards if c.get("fee_alert")]
        hero = (f'<div class="hero"><div class="k">信用卡还款 · 本期应还合计</div>'
                f'<div class="big">¥{money(tot_billed)}</div>'
                f'<div class="sub">还差 <b>¥{money(tot_remain)}</b> 未还 · '
                f'已还清/本期无欠款 {n_paid}/{len(cards)} 张'
                + (f'<br>最近到期：{esc(nearest["name"])} {nearest["due"]} 还 ¥{money(nearest["remain"])}'
                   if nearest else '<br>没有待还的账单')
                + (f'<br>⚠ 年费提醒：' + "、".join(
                    f'{esc(c["name"])}（{esc(c["fee_text"].split("·")[1].strip()) if "·" in c["fee_text"] else ""}未达标）'
                    for c in fee_alerts) if fee_alerts else '')
                + '</div></div>')
        def days_text(c):
            if c["remain"] <= 0 or c["days"] is None:
                return ""
            d = c["days"]
            if d < 0:
                return f' <span class="cc-days hot">已逾期{-d}天</span>'
            if d == 0:
                return ' <span class="cc-days hot">今天到期</span>'
            if d == 1:
                return ' <span class="cc-days hot">明天到期</span>'
            cls = "hot" if d <= 3 else "warm" if d <= 7 else "ok"
            return f' <span class="cc-days {cls}">剩{d}天</span>'
        rows = ""
        for c in cards:
            ym = c["stmt"].strftime("%Y-%m") if c["stmt"] else today.strftime("%Y-%m")
            if c["stmt"]:
                due_line = (f'已出账 ¥<b class="amt-exp">{money(c["billed"])}</b>'
                            f' · {c["stmt"].month}月{c["stmt"].day}日出账'
                            f' · {c["due"].month}月{c["due"].day}日到期'
                            + ('（推算）' if c["est"] else '') + days_text(c))
                if c["due_day"]:
                    _dd_lbl = (f"每月 {c['due_day']} 号" if c.get("due_day_mode") != "offset"
                               else f"账单日后 {c['due_day']} 天")
                    sub = f'账单日 {c["sd"]} 号 · 还款日 {_dd_lbl}'
                else:
                    sub = f'账单日 {c["sd"]} 号 · 还款日未设（推算）'
            else:
                due_line = '未设账单日，去账户设置填账单日/还款日后这里自动算应还和到期日'
                sub = '账单日未设'
            _exp_lbl = _expiry_label(c)
            if _exp_lbl:
                sub += " · " + _exp_lbl
            refund_note = f'<div class="sub">含退款 ¥{money(c["refund"])}</div>' if c["refund"] else ""
            _set = quote(encode_entity("account", c["name"], "", ""))
            # 前端年费排序用数据属性：data-grp 还款状态分组、data-due 本期还款日、
            # data-fee 年费到期日（只存月份，取当月 1 号）、data-remain 还差（欠款口径）
            _fee_eff = c.get("fee_eff")
            _fee_d = _fee_eff + "-01" if _fee_eff else ""
            rows += (f'<div class="cc-card" data-grp="{grp_of(c)}" '
                     f'data-due="{c["due"].isoformat() if c["due"] else ""}" '
                     f'data-fee="{_fee_d}" data-fee-bucket="{c.get("fee_bucket", 3)}" '
                     f'data-fee-remain="{c.get("fee_remain_n", 0):.2f}" '
                     f'data-fee-months="{c.get("fee_months_left") if c.get("fee_months_left") is not None else ""}" '
                     f'data-remain="{c["remain"]:.2f}" '
                     f'data-name="{esc(c["name"])}" '
                     f'onclick="location.href=\'/billing?account={quote(c["name"])}&ym={ym}\'">'
                     f'<div class="cc-head">{acct_badge(c["name"])}'
                     f'<span class="nm">{esc(c["name"])}</span>'
                     f'<span class="cc-status {c["cls"]}">{c["status"]}</span>'
                     f'<a class="cc-set" href="/add?type=%E8%BD%AC%E8%B4%A6&cat1=%E8%BD%AC%E8%B4%A6&cat2=%E8%BD%AC%E8%B4%A6&account2={quote(c["name"])}&amount={c["remain"]:.2f}" '
                     f'onclick="event.stopPropagation()">💳 还款</a>'
                     f'<a class="cc-set" href="/settings/accounts?edit={_set}&from=cards" '
                     f'onclick="event.stopPropagation()">⚙ 设置</a></div>'
                     f'<div class="sub">{sub}</div>'
                     f'<div class="cc-due">{due_line}</div>'
                     f'<div class="cc-grid">'
                     f'<div><div class="k">已还</div><div class="v amt-neu">¥{money(c["repaid"])}</div></div>'
                     f'<div><div class="k">还差</div><div class="v amt-exp">¥{money(c["remain"])}</div></div>'
                     f'<div><div class="k">本周期已花</div><div class="v amt-exp">¥{money(c["spent"])}</div>{refund_note}</div>'
                     f'<div><div class="k">当前总欠款</div><div class="v">¥{money(c["debt"])}</div></div>'
                     f'</div>'
                     + (f'<div class="cc-due" style="{"color:#dc2626;font-weight:700" if c.get("fee_alert") else ""}">'
                        f'{esc(c["fee_text"])}</div>' if c.get("fee_text") else '')
                     + '</div>')
        # 「查看年费」切换按钮 + 前端排序 JS：点击循环切换 [按还款日] <-> [按年费]，
        # 直接对已渲染卡片重排 DOM。进看板默认按还款日（未还最近到期在前），
        # 年费只是本次查看的临时排序，不持久化，免得下次进来还停在年费序像排序坏了。
        # 按还款日模式：分组 data-grp（待还>未出账>已还清），组内按 data-due 升序，
        # 同日期按 data-remain 从大到小，再按卡名（与后端 sort_key 同口径）。
        # 按年费模式（主人定的顺序）：data-fee-bucket 档位
        #   0 还没达标 > 1 积分 > 2 不免 > 3 未获取到(没设年费规则) > 4 已达标 > 5 有效期内免 > 6 无条件免(最后)，再按：
        #   ① 月份靠近（data-fee-months 升序）；② 剩余笔数/金额大（data-fee-remain 降序）；
        #   ③ 还款到期近（data-due 升序）；④ 还差金额大（data-remain 降序）；⑤ 卡名。
        sort_js = """<script>
function _cardKey(c,mode){
  var due=c.getAttribute("data-due")||"9999-12-31";
  var remain=-(parseFloat(c.getAttribute("data-remain"))||0);
  var name=c.getAttribute("data-name")||"";
  if(mode==="fee"){
    var bucket=parseInt(c.getAttribute("data-fee-bucket")||"3",10);
    var fm=c.getAttribute("data-fee-months");
    var months=(fm===""||fm==null)?999:parseInt(fm,10);
    var frem=-(parseFloat(c.getAttribute("data-fee-remain"))||0);
    return [bucket,months,frem,due,remain,name];
  }
  return [parseInt(c.getAttribute("data-grp")||"2",10),due,remain,name];
}
function _cardCmp(a,b,mode){
  var ka=_cardKey(a,mode),kb=_cardKey(b,mode);
  for(var i=0;i<ka.length;i++){if(ka[i]<kb[i])return -1;if(ka[i]>kb[i])return 1;}
  return 0;
}
var _cardMode="due";
function _cardSortMode(){return _cardMode;}
function _cardApply(mode){
  var board=document.querySelector(".card-board");if(!board)return;
  var cards=Array.prototype.slice.call(board.querySelectorAll(".cc-card"));
  cards.sort(function(a,b){return _cardCmp(a,b,mode);});
  cards.forEach(function(c){board.appendChild(c);});
  var btn=document.getElementById("cardSortBtn");
  if(btn)btn.textContent=(mode==="fee")?"当前：按年费排序 · 切回按还款日":"📅 查看年费（当前按还款日）";
}
function toggleCardSort(){
  _cardMode=(_cardMode==="due")?"fee":"due";
  _cardApply(_cardMode);
}
(function(){_cardMode="due";_cardApply("due");})();
</script>"""
        btn = ('<div class="top-actions" style="margin:12px 0 0">'
               '<button type="button" class="btn btn-sm" id="cardSortBtn" '
               'onclick="toggleCardSort()">📅 查看年费（当前按还款日）</button></div>')
        body = hero + btn + f'<div class="card-board">{rows}</div>' + sort_js
        self._send(page("信用卡还款", "", body, tab="accounts"))

    def _accounts(self, recs, get):
        show_hidden = get("show_hidden", "") == "1"
        hid = hidden_accounts()
        ignore = set(CONFIG.get("ignore_balance", []))
        _na = net_assets(recs)
        bal = _na["bal"]
        pend_total = _na["pend"]
        # 每个账户：笔数、支出、收入（全部账本、全部时间；account2 只计笔数）
        stats = {}
        for r in recs:
            for k in ("account", "account2"):
                a = r.get(k) or ""
                if not a:
                    continue
                s = stats.setdefault(a, [0, ZERO, ZERO])
                s[0] += 1
                if k == "account":
                    if r["type"] == "支出":
                        s[1] += exp_amount(r)
                    elif r["type"] == "收入":
                        s[2] += dec(r["amount"])
        # 本月（账单周期）流入/流出：口径同账户详情——有账单日按账单月
        # （日期>账单日归下月），无账单日按自然月；acct_delta 正=流入、负=流出。
        # 这样余额为 0 也能看出是本月没交易，还是交易后还清变 0。
        _today = date.today()
        def _pkey(sd, y, m, d):
            if sd and d > sd:
                m += 1
                if m > 12:
                    m, y = 1, y + 1
            return f"{y:04d}-{m:02d}"
        flow = {}
        _cur = {}
        for r in recs:
            ts = r.get("ts", "")
            if len(ts) < 10:
                continue
            y, m, d = int(ts[:4]), int(ts[5:7]), int(ts[8:10])
            for a in {r.get("account") or "", r.get("account2") or ""}:
                if not a:
                    continue
                sd = acct_meta(a)["statement_day"]
                if a not in _cur:
                    _cur[a] = _pkey(sd, _today.year, _today.month, _today.day)
                if _pkey(sd, y, m, d) != _cur[a]:
                    continue
                dlt = acct_delta(r, a)
                f = flow.setdefault(a, [ZERO, ZERO])
                if dlt > 0:
                    f[0] += dlt
                elif dlt < 0:
                    f[1] += -dlt
        names = settings_accounts(recs)  # 已去掉已删除的账户
        groups = ACCOUNT_GROUPS
        grouped = {g: [] for g in groups}
        for a in names:
            grouped[acct_group(a)].append(a)
        for g in grouped:
            grouped[g] = sort_accounts(grouped[g], recs)
        n_hidden = sum(1 for a in names if a in hid)
        if show_hidden:
            toggle = '<a class="btn btn-ghost btn-sm" style="flex:1" href="/accounts">只看显示的</a>'
        elif n_hidden:
            toggle = (f'<a class="btn btn-ghost btn-sm" style="flex:1" href="/accounts?show_hidden=1">已隐藏（{n_hidden}）</a>')
        else:
            toggle = ""

        def acct_row(a):
            n, e, i = stats.get(a, [0, ZERO, ZERO])
            hidden = a in hid
            cls = "acct-row hidden-acct" if hidden else "acct-row"
            tag = ' <span class="pill-grey">已隐藏</span>' if hidden else ""
            sub = f"{n} 笔"
            _m = acct_meta(a)
            if _m["statement_day"]:
                sub += " · 账单日 %s 号" % _m["statement_day"]
            if _m["due_day"]:
                sub += " · 还款日 " + _due_day_label(_m)
            if _expiry_label(_m):
                sub += " · " + _expiry_label(_m)
            grey = ' style="color:#999"' if a in ignore else ""
            _b = bal.get(a, ZERO)
            # 负余额用红色
            _neg = ' style="color:#dc2626"' if _b < 0 else grey
            amt = f'<div class="amt"><div class="v"{_neg}>{money(_b)}</div></div>'
            fin, fout = flow.get(a, [ZERO, ZERO])
            _lbl = "本账单月" if _m["statement_day"] else "本月"
            sub2 = f"{_lbl}流入 {money(fin)} · 流出 {money(fout)}"
            return (f'<a class="{cls}" href="/account?name={quote(a)}">'
                    f'<div class="dot" style="background:{acct_color(a)}">{esc(a[:1])}</div>'
                    f'<div class="mid"><div class="nm">{esc(a)}{tag}</div>'
                    f'<div class="sub">{sub}</div>'
                    f'<div class="sub">{sub2}</div></div>{amt}</a>')

        def group_card(g):
            """一组账户一张白卡，可折叠的分组卡片。"""
            members = [a for a in grouped[g] if show_hidden or a not in hid]
            if not members:
                return ""
            tot_b = sum(bal.get(a, ZERO) for a in members if a not in ignore)
            if g == "应收应付":
                tot_b += pend_total
            tot = money(tot_b)
            return (f'<details class="acct-group-card" data-keep="grp-{g}" open><summary class="acct-group-head">'
                    f'<span>{g} <span class="cnt">({len(members)})</span></span>'
                    f'<span class="tot">{tot}</span><span class="chev">⌄</span></summary>'
                    + "".join(acct_row(a) for a in members) + "</details>")

        # 待报销计入净资产（用户 2026-12-16 纠正恢复原口径），口径见 net_assets()
        total_assets, total_liab, net = _na["assets"], _na["liab"], _na["net"]
        hero = (f'<div class="hero"><div class="k">净资产</div>'
                f'<div class="big">{money(net)}</div>'
                f'<div class="sub">总资产 {money(total_assets)} · 总负债 {money(total_liab)}</div></div>')
        body = (hero + '<div class="top-actions">'
                + toggle +
                '<a class="btn btn-ghost btn-sm" style="flex:1" href="/billing">按月账单</a>'
                '<a class="btn btn-sm" style="flex:1.2" href="/cards">信用卡还款看板</a></div>'
                + ('<p class="muted" style="margin:-4px 0 8px">灰色的是已隐藏的账户</p>' if show_hidden else '') +
                "".join(group_card(g) for g in groups) +
                '<p><a class="btn btn-ghost btn-sm" href="/settings/accounts">去设置页管理隐藏的账户</a></p>')
        self._send(page("账户", "", body, tab="accounts"))

    def _account_detail(self, recs, get):
        """账户详情：顶部欠款/余额卡 + 按账单月流入流出，可展开看记录。

        往来（应收应付）流水一套逻辑：0 转账 + 利息成对，只还利息记
        还款 0、利息 350，流水合并显示还款 −350；本金有金额时配对利息
        合并显示在本金卡上（备注「利息 X」，不重复出一行）。
        余额、月流入/流出只算本金，利息不改往来余额，月头另标利息收/付。
        """
        name = get("name", "")
        mine = [r for r in recs if r.get("account") == name or r.get("account2") == name]
        mine.sort(key=lambda r: (r["ts"], r.get("updated_at") or ""))
        _by_uuid = {r["uuid"]: r for r in recs}
        _mine_ids = {r["uuid"] for r in mine}
        flow = list(mine)
        _int_flow = {}   # 纯利息流水 uuid -> 主记录（显示用，不计余额）
        _paired = {}     # 本金 uuid -> 同时间配对利息行（合并显示）
        if acct_group(name) == "应收应付":
            for r in recs:
                _main = _by_uuid.get(r.get("interest_of") or "")
                if not _main or name not in (_main.get("account"), _main.get("account2")):
                    continue
                if r["ts"] == _main["ts"]:
                    _paired.setdefault(_main["uuid"], []).append(r)
                elif r["uuid"] not in _mine_ids:
                    _int_flow[r["uuid"]] = _main
                    flow.append(r)
            flow.sort(key=lambda r: (r["ts"], r.get("updated_at") or ""))

        def delta(r):
            amt = dec(r["amount"])
            a, a2, t = r.get("account") or "", r.get("account2") or "", effective_type(r)
            if t == "支出":
                return (amt if is_refund(r) else -amt) if a == name else ZERO
            if t == "收入":
                return amt if a == name else ZERO
            if t in ("转账", "借出", "收款", "还款"):
                return (-amt if a == name else ZERO) + (amt if a2 == name else ZERO)
            if t == "借入":
                if r.get("source") == "backfill-db" and a == "专用现金3":
                    return (amt if a == name else ZERO) + (-amt if a2 == name else ZERO)
                return (amt if a2 == name else ZERO) + (-amt if a == name else ZERO)
            return ZERO

        _meta = acct_meta(name)
        sd = _meta["statement_day"]
        def period_key(r):
            y, m, d = int(r["ts"][:4]), int(r["ts"][5:7]), int(r["ts"][8:10])
            if sd and d > sd:
                m += 1
                if m > 12:
                    m, y = 1, y + 1
            return f"{y:04d}-{m:02d}"

        months = {}
        bal = ZERO
        _flow_ids = {x["uuid"] for x in flow}
        for r in flow:
            _is_int = r["uuid"] in _int_flow
            # 现金侧：0 主记录与利息行都在流水里，合并显示主记录一笔，
            # 利息行不重复出卡，但金额计入本月流出/流入
            _paired_main = _by_uuid.get(r.get("interest_of") or "")
            _hide_pair = bool(_paired_main and is_zero_interest_main(_paired_main)
                              and _paired_main["uuid"] in _flow_ids)
            dlt = ZERO if _is_int else delta(r)   # 余额只算本金
            bal += dlt
            k = period_key(r)
            mo = months.setdefault(k, [ZERO, ZERO, bal, [], ZERO, ZERO])
            if _is_int:
                if r["type"] == "收入":
                    mo[4] += dec(r["amount"])
                else:
                    mo[5] += dec(r["amount"])
            elif dlt > 0:
                mo[0] += dlt
            else:
                mo[1] += -dlt
            # 往来侧：0 主记录月头标利息收/付（余额只算本金 0）
            if is_zero_interest_main(r):
                _cp = r.get("account") if effective_type(r) in ("借入", "收款") \
                    else r.get("account2")
                if name == _cp:
                    if effective_type(r) in ("还款", "借入"):
                        mo[5] += abs(dec(r.get("interest") or 0))
                    else:
                        mo[4] += abs(dec(r.get("interest") or 0))
            mo[2] = bal
            if not _hide_pair:
                mo[3].append(r)
        is_card = acct_group(name) == "信用卡"
        label = "人民币欠款" if is_card else "当前余额"
        shown = -bal if is_card else bal
        _bits = []
        if sd:
            _bits.append(f"账单日 {sd} 号")
        if _meta["due_day"]:
            _bits.append('还款日 ' + _due_day_label(_meta))
        if _meta["credit_limit"] is not None:
            _bits.append(f'额度 ¥{money(_meta["credit_limit"])}')
        if _meta["annual_fee"] is not None:
            _bits.append(f'年费 ¥{money(_meta["annual_fee"])}')
        if _expiry_label(_meta):
            _bits.append(_expiry_label(_meta))
        sub = f'<div class="sub">{" · ".join(_bits)}</div>' if _bits else ""
        hero = (f'<div class="hero" style="background:linear-gradient(135deg,#3cb371,#2e9e8b)">'
                f'<div class="k">{label}</div><div class="big">{money(shown)}</div>{sub}</div>')
        def _flow_card(r):
            if r["uuid"] in _int_flow:
                _m = _int_flow[r["uuid"]]
                _dir = (f"付利息给{name}" if effective_type(_m) in ("还款", "借入")
                        else f"{name}付利息")
                _note = _dir + (f' · {r["note"]}' if r.get("note") else "")
                return rec_card(dict(r, note=_note))
            if is_zero_interest_main(r):
                # 合并显示：还款 −350（本金 0、利息 350，详情里分开列）
                return rec_card(dict(r, amount=abs(r.get("interest") or 0)))
            if r["uuid"] in _paired and r.get("interest") is None:
                # 配对利息合并显示：本金卡备注带利息额，不再单独出一行
                _amt = sum((dec(x["amount"]) if x["type"] == "支出"
                            else -dec(x["amount"]) for x in _paired[r["uuid"]]), ZERO)
                return rec_card(dict(r, interest=float(_amt)))
            return rec_card(r)

        cards = ""
        for k in sorted(months, reverse=True):
            inflow, outflow, endbal, rows, int_in, int_out = months[k]
            endshown = -endbal if is_card else endbal
            endlabel = "欠款" if is_card else "余额"
            rec_html = "".join(_flow_card(r) for r in reversed(rows))
            _int_line = ""
            if int_in or int_out:
                _parts = ([f"利息收 {money(int_in)}"] if int_in else []) + \
                         ([f"利息付 {money(int_out)}"] if int_out else [])
                _int_line = "<br>" + " · ".join(_parts)
            cards += (f'<details class="acct-group-card acct-month-flat" data-keep="m-{k}">'
                      f'<summary class="acct-group-head">'
                      f'<span>{int(k[5:7])}月 <span class="cnt">{k[:4]}</span></span>'
                      f'<span class="cnt">流入 {money(inflow)}<br>流出 {money(outflow)}{_int_line}</span>'
                      f'<span class="tot">{money(endshown)}<br><span class="cnt">{endlabel}</span></span>'
                      f'<span class="chev">⌄</span></summary>'
                      f'<div class="acct-recs">{rec_html}</div></details>')
        body = ('<div class="top-actions">'
                f'<a class="btn btn-ghost btn-sm" href="/accounts">← 返回账户</a>'
                f'<a class="btn btn-ghost btn-sm" href="/billing?account={quote(name)}">账单页</a>'
                f'<a class="btn btn-ghost btn-sm" href="/settings/accounts?edit={quote(encode_entity("account", name, "", ""))}">账户设置</a>'
                f'<a class="btn btn-sm" style="padding:4px 12px;min-height:30px;font-size:13px;white-space:nowrap" href="/add?account={quote(name)}">记一笔</a></div>'
                + hero + cards)
        self._send(page(name, "", body, tab="accounts"))

    # ---- 设置：隐藏账户 ----
    # ---- 设置（App 式二级页面：/settings 分组列表，/settings/<section> 子页）----
    SET_SECTIONS = {
        "theme": "外观配色", "spaces": "记账空间管理", "ledgers": "账本管理", "accounts": "账户管理",
        "cats": "类别管理", "merchants": "商家管理", "tags": "标签管理",
        "members": "成员管理", "reimburse": "报销管理", "refund": "退款管理",
        "sync": "同步与备份", "other": "其他设置", "about": "关于",
        "migrate": "数据迁移", "trash": "回收站", "history": "变更记录",
        "attach": "附件管理",
    }

    def _settings(self, recs, get, section=""):
        saved = get("saved", "")
        names = settings_accounts(recs)
        hid = hidden_accounts()
        ignore = set(CONFIG.get("ignore_balance", []))
        cnt = {}
        merch_cnt, merch_last, tag_cnt, member_cnt, ledger_cnt = {}, {}, {}, {}, {}
        for r in recs:
            for k in ("account", "account2"):
                a = r.get(k) or ""
                if a:
                    cnt[a] = cnt.get(a, 0) + 1
            m = r.get("merchant") or ""
            if m:
                merch_cnt[m] = merch_cnt.get(m, 0) + 1
                merch_last[m] = max(merch_last.get(m, ""), r["ts"])
            for t in (r.get("tags") or []):
                tag_cnt[t] = tag_cnt.get(t, 0) + 1
            mb = r.get("member") or ""
            if mb:
                member_cnt[mb] = member_cnt.get(mb, 0) + 1
            ledger_cnt[r["ledger"]] = ledger_cnt.get(r["ledger"], 0) + 1
        for _m in CONFIG.get("merchants", []):
            merch_cnt.setdefault(_m, 0)
        for _t in CONFIG.get("tags", []):
            tag_cnt.setdefault(_t, 0)
        for _m in CONFIG.get("members", []):
            member_cnt.setdefault(_m, 0)
        merchs = sorted(merch_cnt, key=lambda m: merch_last.get(m, ""), reverse=True)
        trash_n = len(trash_entries()) + len(load_deleted_records())
        pend = [r for r in recs if r["type"] == "支出" and reimburse_status(r) == 1]
        pend_amt = sum(dec(r["amount"]) for r in pend)
        refunds = [r for r in recs if is_refund(r)]
        refund_amt = sum(dec(r["amount"]) for r in refunds)
        cats_cfg = CONFIG.get("categories", {})
        _msg = get("msg", "")
        _err = get("err", "")
        saved_bar = (f'<div class="saved-bar">{esc(_msg)}</div>' if _msg
                     else '<div class="saved-bar">已保存</div>' if saved else "")
        if _err:
            saved_bar += f'<div class="err-bar">{esc(_err)}</div>'

        def row(sec, name, sub, color, ic, val=""):
            return (f'<a class="app-row" href="/settings/{sec}">'
                    f'<span class="ic" style="background:{color}">{ic}</span>'
                    f'<span class="mid"><span class="nm">{name}</span>'
                    f'<span class="sub" style="display:block">{sub}</span></span>' \
                    + (f'<span class="val">{val}</span>' if val else "") \
                    + '<span class="chev">›</span></a>')

        def list_row(name, sub="", right="", badge="", href=""):
            inner = (badge + f'<span class="mid"><span class="nm">{name}</span>'
                     + (f'<span class="sub" style="display:block">{sub}</span>' if sub else "")
                     + f'</span>{right}')
            if href:
                return f'<a class="app-row" href="{href}">{inner}</a>'
            return f'<div class="app-row">{inner}</div>'

        def edit_href(sec, e):
            return (f'/settings/{sec}?edit='
                    f'{quote(encode_entity(e["kind"], e["name"], e["cat_kind"], e["parent"]))}')

        def cnt_link(e, n, href=""):
            """各管理统一笔数：右侧主题色下划线，点笔数查看该实体明细，点行进编辑。"""
            _h = href or entity_search_href(e)
            return (f'<span class="cnt cnt-link" role="link" '
                    f'title="查看{ENTITY_KINDS[e["kind"]]}明细" '
                    f'onclick="event.preventDefault();event.stopPropagation();'
                    f'location.href=\'{_h}\'">{n} 笔</span>')

        def target_options(kind, src):
            opts = []
            for x in all_entities(recs, kind):
                if kind == "category" and x["cat_kind"] != src["cat_kind"]:
                    continue
                if (x["name"], x["cat_kind"], x["parent"]) == \
                        (src["name"], src["cat_kind"], src["parent"]):
                    continue
                opts.append(f'<option value="{esc(encode_entity(kind, x["name"], x["cat_kind"], x["parent"]))}">'
                            f'{esc(entity_label(x))}（{entity_count(recs, x)} 笔）</option>')
            return "".join(opts)

        _topbar_btn = ""  # 账户编辑时「查看明细」放页面标题行右侧，不占编辑卡标题行

        def edit_panel(sec, kind):
            """?edit= 时显示的编辑卡：改名（提示影响历史笔数）+ 删除（有数据先迁移）。"""
            nonlocal _topbar_btn
            raw = get("edit", "")
            if not raw:
                return ""
            e = parse_entity(raw)
            if e["kind"] != kind or not e["name"]:
                return ""
            n = entity_count(recs, e)
            enc = esc(encode_entity(kind, e["name"], e["cat_kind"], e["parent"]))
            # 历史数据影响说明不在编辑页常驻，改名/迁移/删除点了以后在确认页提示
            rename_form = ""
            _fixed_big = kind == "category" and e.get("cat_kind") == "transfer1"
            _fixed_loan = _is_fixed_loan_sub(e)
            if _fixed_loan:
                rename_form = ('<p class="hint">借贷默认同名小类是固定的，不能改名或删除；'
                               '只能在其大类下新增其他小类（如车贷/垫付）。</p>')
            elif _fixed_big:
                rename_form = '<p class="hint">转账大类是固定的，不能改名或删除；只能改其下小类。</p>'
            elif not (kind == "category" and e.get("parent") == "借贷"):
                rename_form = (
                    f'<form method="post" action="/settings/{sec}">'
                    f'<input type="hidden" name="action" value="rename_entity">'
                    f'<input type="hidden" name="kind" value="{kind}">'
                    f'<input type="hidden" name="src" value="{enc}">'
                    f'<div class="inline-form"><input name="new_name" value="{esc(e["name"])}" '
                    f'autocomplete="off"><button type="submit">改名</button></div></form>')
            else:
                rename_form = '<p class="hint">转账大类是固定的，不能改名；只能改其下小类。</p>'
            # 改名与迁移相邻成组、两个独立功能，与下面的账户设置分开
            if _fixed_loan or _fixed_big:
                migrate_form = ""
            else:
                _ret = f"/settings/{sec}?edit={quote(encode_entity(kind, e['name'], e['cat_kind'], e['parent']))}"
                migrate_form = (
                    f'<form method="post" action="/settings/{sec}" style="margin-top:10px">'
                    f'<input type="hidden" name="action" value="migrate_entity">'
                    f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    f'<input type="hidden" name="kind" value="{kind}">'
                    f'<input type="hidden" name="src" value="{enc}">'
                    f'<input type="hidden" name="return_to" value="{esc(_ret)}">'
                    f'<label>迁移（把 {n} 笔记录迁到另一个{ENTITY_KINDS[kind]}，不删除这个）</label>'
                    f'<div class="inline-form"><select name="target" required>'
                    f'<option value="">请选择迁移目标</option>{target_options(kind, e)}</select>'
                    f'<button type="submit" class="btn-outline">迁移</button></div></form>')
            rename_migrate = ('<div class="grp-title" style="margin-top:14px">改名与迁移</div>'
                              f'<label>改名</label>{rename_form}{migrate_form}')
            if n:
                _empty_opt = ('<option value="__empty__">留空（历史记录该字段清空）</option>'
                              if kind in ("merchant", "member", "tag") else "")
                _hint = ('，也可以选「留空」把历史记录该字段清空'
                         if kind in ("merchant", "member", "tag") else '，不能留空')
                del_inner = (f'<label>「{esc(e["name"])}」存在 {n} 笔数据，删除前先把这 {n} 笔记录迁移到{_hint}</label>'
                             f'<select name="target" required>'
                             f'<option value="">请选择迁移目标</option>'
                             f'{target_options(kind, e)}{_empty_opt}</select>')
                del_btn = f'处理 {n} 笔并删除'
                del_confirm = (f'存在 {n} 笔数据：将先按所选目标迁移'
                               f'（或留空），再删除并放入回收站，确定吗？')
            else:
                del_inner = '<p class="hint">没有历史记录，可直接删除（放入回收站，可恢复）。</p>'
                del_btn = '删除（放入回收站）'
                del_confirm = '删除并放入回收站，确定吗？'
            delete_form = (
                f'<form method="post" action="/settings/{sec}" style="margin-top:14px">'
                f'<input type="hidden" name="action" value="delete_entity">'
f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                f'<input type="hidden" name="kind" value="{kind}">'
                f'<input type="hidden" name="src" value="{enc}">'
                f'{del_inner}<button type="submit" class="danger" '
                f'style="width:100%">{del_btn}</button></form>')
            if _fixed_loan or _fixed_big:
                delete_form = ""  # 固定大类/借贷同名小类不给删除入口
            extra_form = ""
            switches_form = ""
            if kind == "account":
                # 隐藏/不计净资产常用，提到改名上面，拨动即保存
                switches_form = (
                    f'<form method="post" action="/settings/{sec}">'
                    f'<input type="hidden" name="action" value="toggle_account_flags">'
                    f'<input type="hidden" name="name" value="{esc(e["name"])}">'
                    f'<div class="acct-switches">'
                    f'<label class="switch-row"><span>隐藏账户</span>'
                    f'<input type="checkbox" class="switch" name="hide" value="1"'
                    f'{" checked" if e["name"] in hid else ""} '
                    f'onchange="this.form.submit()"></label>'
                    f'<label class="switch-row"><span>不计入净资产</span>'
                    f'<input type="checkbox" class="switch" name="ignore" value="1"'
                    f'{" checked" if e["name"] in ignore else ""} '
                    f'onchange="this.form.submit()"></label>'
                    f'</div></form>')
                _m = acct_meta(e["name"])
                def _fee_fields(_m):
                    _r = _m.get("annual_fee_rule") or {}
                    _modes = [("", "未设置"), ("count", "按刷卡次数免"),
                              ("points", "按积分免"), ("amount", "按消费金额免"),
                              ("free", "无条件免"), ("none", "不免年费"),
                              ("valid", "有效期内免")]
                    _opts = "".join(
                        f'<option value="{v}"{" selected" if _r.get("mode", "") == v else ""}>{t}</option>'
                        for v, t in _modes)
                    _fm = fee_due_month(_r)
                    _mopts = '<option value="">未设置</option>' + "".join(
                        f'<option value="{i}"{" selected" if _fm == i else ""}>{i}月</option>'
                        for i in range(1, 13))
                    return (f'<div><label>免年费方式</label>'
                            f'<select name="fee_mode">{_opts}</select></div>'
                            f'<div><label>免年费要求</label>'
                            f'<input name="fee_need" type="number" step="any" min="0" '
                            f'inputmode="decimal" value="{_v(_r.get("need"))}" '
                            f'placeholder="次数/积分/金额，可空"></div>'
                            f'<div class="span2"><label>年费到期月</label>'
                            f'<select name="fee_month">{_mopts}</select></div>')
                _grp = acct_group(e["name"])
                _gopts = "".join(
                    f'<option value="{g}"{" selected" if g == _grp else ""}>{g}</option>'
                    for g in ACCOUNT_GROUPS)
                def _v(x):
                    return "" if x is None else esc(x)
                extra_form = (
                    f'<form method="post" action="/settings/{sec}" style="margin-top:14px">'
                    f'<input type="hidden" name="action" value="update_account">'
                    f'<input type="hidden" name="name" value="{esc(e["name"])}">'
                    f'<div class="grp-title" style="margin-top:0">账户设置</div>'
                    f'<div class="acct-edit-grid">'
                    f'<div><label>分组</label><select name="group">{_gopts}</select></div>'
                    f'<div><label>账单日</label>'
                    f'<input name="statement_day" type="number" min="1" max="31" '
                    f'inputmode="numeric" value="{_v(_m["statement_day"])}" '
                    f'placeholder="出账日 1-31，可空"></div>'
                    f'<div><label>还款方式</label>'
                    f'<select name="due_day_mode" '
                    f'onchange="document.querySelector(\'input[name=due_day]\').placeholder='
                    f'this.value==\'offset\'?\'账单日后几天 1-60，可空\':\'每月几号 1-31，可空\'">'
                    f'<option value="fixed"{" selected" if _m.get("due_day_mode") != "offset" else ""}>固定日期</option>'
                    f'<option value="offset"{" selected" if _m.get("due_day_mode") == "offset" else ""}>账单日后 N 天</option>'
                    f'</select></div>'
                    f'<div><label>还款日</label>'
                    f'<input name="due_day" type="number" min="1" max="60" '
                    f'inputmode="numeric" value="{_v(_m["due_day"])}" '
                    f'placeholder="{"账单日后几天 1-60，可空" if _m.get("due_day_mode") == "offset" else "每月几号 1-31，可空"}"></div>'
                    f'<div><label>信用额度</label>'
                    f'<input name="credit_limit" type="number" step="0.01" min="0" '
                    f'inputmode="decimal" value="{_v(_m["credit_limit"])}" '
                    f'placeholder="元，可空"></div>'
                    f'<div><label>年费</label>'
                    f'<input name="annual_fee" type="number" step="0.01" min="0" '
                    f'inputmode="decimal" value="{_v(_m["annual_fee"])}" '
                    f'placeholder="元，可空"></div>'
                    f'<div><label>有效期</label>'
                    f'<input name="expiry" type="month" value="{_v(_m.get("expiry"))}" '
                    f'placeholder="YYYY-MM，可空"></div>'
                    + _fee_fields(_m)
                    + f'</div>'
                    f'<p class="hint">账单日决定账单月周期和账户详情的月份划分；'
                    f'还款日/额度/年费/有效期显示在账户详情和还款看板；年费到期月只选月份，年份自动算。'
                    f'留空表示不设置。</p>'
                    f'<button type="submit" style="width:100%">保存账户设置</button></form>')
            elif kind == "ledger":
                _hidden = e["name"] in hidden_ledgers()
                extra_form = (
                    f'<form method="post" action="/settings/{sec}" style="margin-top:14px">'
                    f'<input type="hidden" name="action" value="toggle_ledger_hidden">'
                    f'<input type="hidden" name="name" value="{esc(e["name"])}">'
                    f'<p class="hint">{"这个账本已隐藏：记一笔、明细、统计的账本选择里不显示，数据保留。"
                    if _hidden else "隐藏后记一笔、明细、统计的账本选择里不显示这个账本，数据保留，可随时取消隐藏。"}</p>'
                    f'<button type="submit" class="btn-outline" style="width:100%">'
                    f'{"取消隐藏账本" if _hidden else "隐藏这个账本"}</button></form>')
            _back_cards = ('<p><a class="btn" href="/cards">‹ 返回还款看板</a></p>'
                           if get("from", "") == "cards" else "")
            _card_guide = (
                '<p class="grp-note">还款看板指引：未还清且到期近的排前面，点卡片看该期账单明细，'
                '点卡片右上「设置」改该卡账单日/还款日/年费。还款日标「推算」的是按银行免息期估的，'
                '在设置→账户管理里填真实还款日后以设置为准。</p>'
                if kind == "account" and get("from", "") == "cards" else "")
            _title_name = entity_label(e) if kind == "category" else e["name"]
            _title_extra = ""
            _detail_btn = ""
            if kind == "account":
                _bal = sum((acct_delta(r, e["name"]) for r in recs), ZERO)
                _title_extra = f' · 余额 ¥{money(_bal)}'
                _href = f'/account?name={quote(e["name"])}'
            else:
                # 类别/成员/标签/商家/账本：同账户，查看明细进搜索页按该实体筛选
                _href = entity_search_href(e)
            _topbar_btn = f'<a class="btn btn-sm detail-btn-mobile" href="{_href}">查看明细</a>'
            _detail_btn = (f'<a class="btn btn-sm detail-btn-wide" '
                           f'style="margin-left:auto;flex:none" href="{_href}">查看明细</a>')
            # 顺序：开关→账户设置→保存→改名与迁移/删除区
            return (_back_cards + f'<div class="add-card">'
                    f'<h3 style="display:flex!important;align-items:center;gap:8px">编辑'
                    f'{ENTITY_KINDS[kind]}：{esc(_title_name)} · {n} 笔{_title_extra}{_detail_btn}</h3>'
                    f'{switches_form}{extra_form}{rename_migrate}{delete_form}</div>' + _card_guide)

        def add_form(sec, kind, placeholder, extra=""):
            return (f'<div class="grp-title">新增{ENTITY_KINDS[kind]}</div>'
                    f'<form method="post" action="/settings/{sec}"><div class="add-card">'
                    f'<input type="hidden" name="action" value="add_entity">'
                    f'<input type="hidden" name="kind" value="{kind}">'
                    f'<div class="inline-form"><input name="name" placeholder="{placeholder}" '
                    f'autocomplete="off" required>{extra}'
                    f'<button type="submit">＋新增</button></div></div></form>')

        # ---------- 设置首页：分组列表 ----------
        if section not in self.SET_SECTIONS:
            body = (saved_bar
                + f'<div class="set-hero"><div class="big">设置</div>'
                  f'<div class="sub">当前空间：{esc(CURRENT_SPACE_NAME)} · {len(LEDGERS)} 个账本 · {len(names)} 个账户 · {len(recs)} 笔记录</div></div>' \
                + '<div class="set-groups"><div>' \
                + '<div class="grp-title">外观</div><div class="list-card">' \
                + row("theme", "外观配色", "主题颜色、金额颜色，点一下立即切换", "#f97316", "色",
                      '<span id="curThemeName"></span>') \
                + '</div>' \
                + '<div class="grp-title">数据管理</div><div class="list-card">' \
                + row("spaces", "记账空间管理",
                      "当前：" + CURRENT_SPACE_NAME + "（每套账本/账户/记录完全独立）",
                      "#155e75", "空", f"{len(spaces_registry()['spaces'])} 个") \
                + row("ledgers", "账本管理",
                      "、".join(visible_ledgers())
                      + (f"（隐藏 {len(hidden_ledgers())} 个）" if hidden_ledgers() else ""),
                      "#0e7490", "账", f"{len(LEDGERS)} 个") \
                + row("accounts", "账户管理", "点账户进设置：账单日/还款日/额度、隐藏", "#1d4f9c", "户",
                      f"{len(names)} 个") \
                + row("cats", "类别管理", "支出 / 收入 / 转账 / 借贷", "#7c3aed", "类") \
                + row("merchants", "商家管理", "按最近使用排序", "#b45309", "商", f"{len(merchs)} 个") \
                + row("tags", "标签管理", "记账时用的标签", "#0d9488", "签", f"{len(tag_cnt)} 个") \
                + row("members", "成员管理", "使用人", "#db2777", "员", f"{len(member_cnt)} 个") \
                + row("migrate", "数据迁移", "把某账户/商家/类别等的数据批量迁到另一个", "#0891b2", "迁") \
                + row("trash", "回收站", "删除的记录和项目，可恢复", "#78716c", "收", f"{trash_n} 项") \
                + row("history", "变更记录", "所有字段变更，可搜索勾选批量撤销/恢复", "#0f766e", "变") \
                + row("attach", "附件管理", "附件总数、占用空间、孤儿附件清理", "#0369a1", "件") \
                + '</div></div><div>' \
                + '<div class="grp-title">财务</div><div class="list-card">' \
                + '<a class="app-row" href="/cards"><span class="ic" style="background:#b91c1c">卡</span>'
                  '<span class="mid"><span class="nm">信用卡还款</span>'
                  '<span class="sub" style="display:block">出账/应还/到期/已还清看板</span></span>'
                  '<span class="chev">›</span></a>' \
                + row("reimburse", "报销管理", f"待报销 {len(pend)} 笔", "#c7000b", "报",
                      f"¥{money(pend_amt)}") \
                + row("refund", "退款管理", f"退款 {len(refunds)} 笔", "#2563eb", "退",
                      f"¥{money(refund_amt)}") \
                + '</div>' \
                + '<div class="grp-title">其他</div><div class="list-card">' \
                + row("sync", "同步与备份", "文件夹/WebDAV 同步、同步包、冲突列表", "#0891b2", "同") \
                + row("other", "其他设置", "默认成员、导出", "#64748b", "设",
                      esc(CONFIG.get("default_member", ""))) \
                + row("about", "关于", "版本与数据说明", "#475569", "关") \
                + '</div></div></div>' \
                + """<script>
var _tn={orange:"橙红","soft-red":"柔和红",green:"清新绿","soft-green":"柔和绿",
blue:"深海蓝","soft-blue":"柔和蓝",purple:"紫色",morandi:"浅灰绿"};
var _ct=document.getElementById("curThemeName");
if(_ct)_ct.textContent=(_tn[document.documentElement.dataset.theme||"orange"]||"")
+(document.documentElement.dataset.modePref==="auto"
?" · 跟随系统（"+(document.documentElement.dataset.mode==="dark"?"深色":"浅色")+"）"
:(document.documentElement.dataset.mode==="dark"?" · 深色":" · 浅色"));
var _hm={"sec-theme":"theme","sec-ledgers":"ledgers","sec-accounts":"accounts","sec-cats":"cats",
"sec-merchants":"merchants","sec-tags":"tags","sec-members":"members","sec-reimburse":"reimburse",
"sec-refund":"refund","sec-other":"other"};
var _h=location.hash.replace("#","");
if(_hm[_h])location.replace("/settings/"+_hm[_h]);
</script>""")
            self._send(page("设置", "", body, tab="settings"))
            return

        title = self.SET_SECTIONS[section]
        head = (f'<div class="subbar"><a class="back-btn" href="/settings">‹ 设置</a></div>' \
                + saved_bar)

        if section == "theme":
            themes = [("orange", "橙红", "linear-gradient(135deg,#ff7a1a,#ff5722)"),
                      ("soft-red", "柔和红", "linear-gradient(135deg,#a45760,#91464f)"),
                      ("green", "清新绿", "linear-gradient(135deg,#22c55e,#0d9488)"),
                      ("soft-green", "柔和绿", "linear-gradient(135deg,#55765c,#4a694f)"),
                      ("blue", "深海蓝", "linear-gradient(135deg,#3b82f6,#1e40af)"),
                      ("soft-blue", "柔和蓝", "linear-gradient(135deg,#52749b,#45688f)"),
                      ("purple", "紫色", "linear-gradient(135deg,#a855f7,#6d28d9)"),
                      ("morandi", "浅灰绿", "linear-gradient(135deg,#b8c5bc,#8b9a8f)")]
            body = head + '<div class="grp-title">明暗</div><div class="list-card">' \
                + '<button type="button" class="app-row mode-pick" data-mode="light">' \
                + '<span class="theme-swatch" style="background:#ffffff;border:1px solid var(--line)"></span>' \
                + '<span class="mid"><span class="nm">浅色</span>' \
                + '<span class="sub">白底</span></span><span class="theme-check"></span></button>' \
                + '<button type="button" class="app-row mode-pick" data-mode="dark">' \
                + '<span class="theme-swatch" style="background:linear-gradient(135deg,#374151,#111418)"></span>' \
                + '<span class="mid"><span class="nm">深色</span>' \
                + '<span class="sub">黑底，主题色不变</span></span><span class="theme-check"></span></button>' \
                + '<button type="button" class="app-row mode-pick" data-mode="auto">' \
                + '<span class="theme-swatch" style="background:linear-gradient(90deg,#ffffff 50%,#111418 50%);border:1px solid var(--line)"></span>' \
                + '<span class="mid"><span class="nm">跟随系统</span>' \
                + '<span class="sub">随手机/电脑系统的深浅色自动切换</span></span><span class="theme-check"></span></button>' \
                + '</div><p class="grp-note">明暗与主题颜色分开选：深色下选什么颜色还是什么颜色；跟随系统时系统切深浅色，这里立即跟着切。</p>' \
                + '<div class="grp-title">主题颜色</div><div class="list-card">' + "".join(
                f'<button type="button" class="app-row theme-pick" data-theme="{t}">'
                f'<span class="theme-swatch" style="background:{g}"></span>'
                f'<span class="mid"><span class="nm">{name}</span></span>'
                f'<span class="theme-check"></span></button>' for t, name, g in themes) \
                + '</div><p class="grp-note">点一下立即切换，保存在这台设备上；换设备需重新选择。</p>' \
                + '<div class="grp-title">金额颜色</div><div class="list-card">' \
                + '<button type="button" class="app-row amt-pick" data-amt="cn">' \
                + '<span class="mid"><span class="nm">收入红支出黑（默认）</span>' \
                + '<span class="sub">收入红 · 支出黑 · 转账借贷蓝</span></span>' \
                + '<span class="amt-preview"><span style="color:#d92d20">+100.00</span> ' \
                + '<span style="color:var(--ink)">−50.00</span> ' \
                + '<span style="color:#2563eb">200.00</span></span>' \
                + '<span class="theme-check"></span></button>' \
                + '<button type="button" class="app-row amt-pick" data-amt="classic">' \
                + '<span class="mid"><span class="nm">支出红收入绿</span>' \
                + '<span class="sub">支出红 · 收入绿 · 转账借贷蓝</span></span>' \
                + '<span class="amt-preview"><span style="color:#12805c">+100.00</span> ' \
                + '<span style="color:#d92d20">−50.00</span> ' \
                + '<span style="color:#2563eb">200.00</span></span>' \
                + '<span class="theme-check"></span></button>' \
                + '<button type="button" class="app-row amt-pick" data-amt="exp-green">' \
                + '<span class="mid"><span class="nm">支出绿收入红</span>' \
                + '<span class="sub">支出绿 · 收入红 · 转账借贷蓝</span></span>' \
                + '<span class="amt-preview"><span style="color:#d92d20">+100.00</span> ' \
                + '<span style="color:#12805c">−50.00</span> ' \
                + '<span style="color:#2563eb">200.00</span></span>' \
                + '<span class="theme-check"></span></button>' \
                + '<label class="app-row" style="cursor:pointer">' \
                + '<span class="mid"><span class="nm">明细类别标题一起变色</span>' \
                + '<span class="sub">类别标题跟金额同色；关则标题保持默认色</span></span>' \
                + '<input type="checkbox" class="switch" id="amtCatToggle"></label>' \
                + '</div><p class="grp-note">金额颜色立即生效于明细、账单、搜索、账户、统计和详情；深色模式下自动用浅色保证可读。</p>' \
                + """<script>
function markTheme(){var cur=document.documentElement.dataset.theme||"orange";
document.querySelectorAll(".theme-pick").forEach(function(b){
b.querySelector(".theme-check").textContent=(b.getAttribute("data-theme")===cur)?"✓":"";});}
document.querySelectorAll(".theme-pick").forEach(function(b){b.addEventListener("click",function(){
var t=b.getAttribute("data-theme");document.documentElement.dataset.theme=t;
try{localStorage.setItem("bk-theme",t);}catch(e){}markTheme();});});
markTheme();
function markMode(){var cur=document.documentElement.dataset.modePref||document.documentElement.dataset.mode||"light";
document.querySelectorAll(".mode-pick").forEach(function(b){
b.querySelector(".theme-check").textContent=(b.getAttribute("data-mode")===cur)?"✓":"";});}
document.querySelectorAll(".mode-pick").forEach(function(b){b.addEventListener("click",function(){
var m=b.getAttribute("data-mode");
var r=m==="auto"?((window.matchMedia&&window.matchMedia("(prefers-color-scheme: dark)").matches)?"dark":"light"):m;
document.documentElement.dataset.mode=r;document.documentElement.dataset.modePref=m;
document.documentElement.style.colorScheme=r;
try{localStorage.setItem("bk-mode",m);}catch(e){}markMode();});});
if(window.matchMedia){var _mq2=window.matchMedia("(prefers-color-scheme: dark)");
var _onSys=function(){if(document.documentElement.dataset.modePref==="auto"){
var r=_mq2.matches?"dark":"light";document.documentElement.dataset.mode=r;
document.documentElement.style.colorScheme=r;}};
if(_mq2.addEventListener)_mq2.addEventListener("change",_onSys);
else if(_mq2.addListener)_mq2.addListener(_onSys);}
markMode();
function markAmt(){var cur=document.documentElement.dataset.amt||"cn";
document.querySelectorAll(".amt-pick").forEach(function(b){
b.querySelector(".theme-check").textContent=(b.getAttribute("data-amt")===cur)?"✓":"";});}
document.querySelectorAll(".amt-pick").forEach(function(b){b.addEventListener("click",function(){ \
var a=b.getAttribute("data-amt");document.documentElement.dataset.amt=a;
try{localStorage.setItem("bk-amt",a);}catch(e){}markAmt();});});
markAmt();
var _act=document.getElementById("amtCatToggle");
if(_act){_act.checked=document.documentElement.dataset.amtCat==="1";
_act.addEventListener("change",function(){
var v=_act.checked?"1":"0";document.documentElement.dataset.amtCat=v;
try{localStorage.setItem("bk-amt-cat",v);}catch(e){}});}
</script>"""

        elif section == "spaces":
            _reg = spaces_registry()
            _parts = [head,
                      '<div class="grp-title">新建记账空间</div>'
                      '<form method="post" action="/settings/spaces"><div class="add-card">'
                      '<input type="hidden" name="action" value="add_space">'
                      '<div class="inline-form"><input name="name" placeholder="新记账空间名字" '
                      'autocomplete="off" required><button type="submit">＋新建</button>'
                      '</div>'
                      '<div style="margin-top:10px"><label>创建方式</label>'
                      '<select name="source_id"><option value="">全新创建（默认账户和类别）</option>'
                      + "".join(
                          f'<option value="{esc(x["id"])}">复制「{esc(x["name"])}」的结构</option>'
                          for x in spaces_registry()["spaces"])
                      + '</select></div>'
                      '<label class="switch-row" style="margin-top:8px"><span>复制时带上记录数据'
                      '（不勾选只复制账本/账户/类别等结构）</span>'
                      '<input type="checkbox" class="switch" name="include_records" value="1"></label>'
                      '<p class="hint">全新创建：默认账本、示例账户（现金/银行卡/信用卡/支付宝/微信等）、'
                      '默认类别，无记录。复制创建：结构与来源空间相同，副本完全独立，'
                      '改副本不影响原空间。</p></div></form>',
                      '<div class="grp-title">记账空间（切换后全站只看该套数据）</div>']
            for _sp in _reg["spaces"]:
                _is_cur = _sp["id"] == CURRENT_SPACE_ID
                _parts.append('<div class="add-card">')
                _parts.append(
                    f'<div style="display:flex;align-items:center;gap:8px">'
                    f'<b style="flex:1">{esc(_sp["name"])}</b>'
                    + ('<span class="pill-grey">当前使用</span>' if _is_cur else
                       f'<form method="post" action="/settings/spaces">'
                       f'<input type="hidden" name="action" value="switch_space">'
                       f'<input type="hidden" name="space_id" value="{esc(_sp["id"])}">'
                       f'<button type="submit">切换到此空间</button></form>')
                    + '</div>')
                _parts.append(
                    f'<form method="post" action="/settings/spaces" style="margin-top:10px">'
                    f'<input type="hidden" name="action" value="rename_space">'
                    f'<input type="hidden" name="space_id" value="{esc(_sp["id"])}">'
                    f'<div class="inline-form"><input name="new_name" value="{esc(_sp["name"])}" '
                    f'autocomplete="off"><button type="submit">改名</button></div></form>')
                _parts.append(
                    f'<p style="margin:10px 0 0"><a class="btn" '
                    f'href="/settings/spaces/export?page=1&space_id={esc(_sp["id"])}">'
                    f'导出这个空间（zip）</a></p>')
                if not _is_cur and _sp["id"] != "default":
                    _parts.append(
                        f'<form method="post" action="/settings/spaces" style="margin-top:10px">'
                        f'<input type="hidden" name="action" value="delete_space">'
                        f'<input type="hidden" name="space_id" value="{esc(_sp["id"])}">'
f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                        f'<button type="submit" class="danger" style="width:100%">'
                        f'删除这个记账空间</button></form>')
                _parts.append('</div>')
            if len(_reg["spaces"]) < 2:
                _parts.append('<div class="grp-title">合并记账空间</div>'
                              '<p class="grp-note">现在只有一个记账空间。新建或导入另一个空间后，'
                              '这里可以选择来源空间合并进目标空间。</p>')
            if len(_reg["spaces"]) >= 2:
                _opts = "".join(
                    f'<option value="{esc(x["id"])}">{esc(x["name"])}</option>'
                    for x in _reg["spaces"])
                _parts.append(
                    '<div class="grp-title">合并记账空间</div>'
                    '<form method="post" action="/settings/spaces"><div class="add-card">'
                    '<input type="hidden" name="action" value="merge_space">'
f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    f'<label>来源空间</label><select name="source_id">{_opts}</select>'
                    f'<label style="margin-top:8px">合并进目标空间</label>'
                    f'<select name="target_id">{_opts}</select>'
                    '<label class="switch-row" style="margin-top:8px"><span>确认合并'
                    '（来源空间保留，不自动删除）</span>'
                    '<input type="checkbox" class="switch" name="confirm_merge" value="1"></label>'
                    '<button type="submit" style="margin-top:10px">合并</button>'
                    '<p class="hint">记录按统一规则合并：相同记录去重、改过的以最后修改为准、'
                    '删掉的不再冒出来，被覆盖的进冲突列表可恢复；账本/账户/类别/商家/标签/成员'
                    '取并集，同名合并。合并前自动备份目标空间。</p></div></form>')
            _parts.append(
                '<div class="grp-title">导入记账空间</div>'
                '<form method="post" action="/settings/spaces/import" '
                'enctype="multipart/form-data"><div class="add-card">'
                '<input type="file" name="file" accept=".zip" required>'
                '<button type="submit" style="margin-top:10px">导入为新空间</button>'
                '<p class="hint">导入从别处导出的空间 zip，整套作为一个新空间，'
                '不会覆盖现有空间：包里的空间 ID 若与本机已有空间相同，'
                '会自动生成新 ID；名称重名会自动加「（导入）」后缀。'
                '导入前会校验文件，导入后在上面列表切换过去即可。</p>'
                '</div></form>')
            _parts.append('<p class="grp-note">每个记账空间独立一套账本、账户、类别、商家、'
                          '标签、成员和记录，互不混。每个空间的数据都在 spaces/ 目录下'
                          '（默认空间在 spaces/default/）。删除空间不删当前套，'
                          '被删空间数据移到 spaces/.trash 备份。'
                          '明细/统计/搜索页右上角也能直接切换空间。</p>')
            body = "".join(_parts)

        elif section == "ledgers":
            _all_led = list(LEDGERS) + [l for l in sorted(ledger_cnt) if l not in LEDGERS]
            _hid_led = hidden_ledgers()
            body = head + edit_panel("ledgers", "ledger") \
                + add_form("ledgers", "ledger", "新账本名字") \
                + '<div class="grp-title">账本（点一行进设置）</div><div class="list-card">' + "".join(
                    list_row(esc(l) + (' <span class="pill-grey">已隐藏</span>' if l in _hid_led else ""),
                             "不在账本列表里（历史账本）" if l not in LEDGERS
                             else ("已隐藏，选择里不显示" if l in _hid_led else ""),
                             cnt_link({"kind": "ledger", "cat_kind": "", "parent": "", "name": l},
                                      ledger_cnt.get(l, 0))
                             + '<span class="chev">›</span>',
                             href=edit_href("ledgers", {"kind": "ledger", "cat_kind": "",
                                                         "parent": "", "name": l}))
                    for l in _all_led) + '</div>' \
                + '<p class="grp-note">点账本进设置：可隐藏/取消隐藏、改名、删除。隐藏后记一笔、' \
                  + '明细、统计的账本选择里不显示，数据保留；至少保留一个可见账本。' \
                  + '改名会同时改掉该账本下所有历史记录；删除时有记录的要先迁移到其他账本，' \
                  + '删掉的账本进回收站可恢复。</p>'

        elif section == "accounts":
            groups = ACCOUNT_GROUPS
            grouped = {g: [] for g in groups}
            for a in names:
                grouped[acct_group(a)].append(a)
            for g in grouped:
                grouped[g] = sort_accounts(grouped[g], recs)
            _grp_opts = "".join(f'<option value="{g}">{g}</option>' for g in groups)
            parts = [head, edit_panel("accounts", "account"),
                     add_form("accounts", "account", "新账户名字",
                              f'<select name="group" aria-label="账户分组">{_grp_opts}</select>')]
            for gi, g in enumerate(groups):
                if not grouped[g]:
                    continue
                _open = " open" if gi == 0 else ""
                parts.append(f'<details class="acct-fold" data-keep="set-acct-{g}" '
                             f'data-drag-group="1" data-drag-action="reorder_accounts"{_open}><summary>{g}'
                             f'<span class="cnt">{len(grouped[g])} 个</span>'
                             f'<span class="chev">⌄</span></summary>')
                for a in grouped[g]:
                    _m = acct_meta(a)
                    _sub = []
                    if _m["statement_day"]:
                        _sub.append(f'账单日 {_m["statement_day"]} 号')
                    if _m["due_day"]:
                        _sub.append('还款日 ' + _due_day_label(_m))
                    if a in hid:
                        _sub.append("已隐藏")
                    if a in ignore:
                        _sub.append("不计净资产")
                    parts.append(
                        f'<a class="app-row" draggable="true" data-name="{esc(a)}" title="拖动排序" '
                        f'href="{edit_href("accounts", {"kind": "account", "cat_kind": "", "parent": "", "name": a})}">'
                        + acct_badge(a)
                        + f'<span class="mid"><span class="nm">{esc(a)}'
                          f'{_src_badge(a in DEFAULT_ACCOUNTS)}</span>'
                          + (f'<span class="sub" style="display:block">{" · ".join(_sub)}</span>'
                             if _sub else "")
                          + '</span>'
                        + cnt_link({"kind": "account", "cat_kind": "", "parent": "", "name": a},
                                   cnt.get(a, 0), href=f'/account?name={quote(a)}')
                        + '<span class="chev">›</span></a>')
                parts.append('</details>')
            parts.append('<p class="grp-note">按类型折叠，点分组展开/收起；点任意账户进它的设置页：'
                         '改名、分组、隐藏、不计入净资产，信用卡还能设账单日（出账日）、还款日、'
                         '信用额度、年费。改名会同时改掉所有历史记录；删除时有记录的要先迁移到'
                         '其他账户，删掉的账户进回收站可恢复。'
                         '程序自带示例账户：' + "、".join(DEFAULT_ACCOUNTS)
                         + '，与这些同名的算自带，其余是自加。</p>')
            body = "".join(parts)

        elif section == "cats":
            def _cat_txt(d):
                return chr(10).join(f"{k}：" + "、".join(v) for k, v in d.items())
            def cat_card(name, field, rows_n, val, hint):
                return (f'<div class="edit-card"><h3>{name}</h3><p class="hint">{hint}</p>'
                        f'<textarea name="{field}" rows="{rows_n}">{esc(val)}</textarea></div>')
            _cat_ents = _cat_entities(recs)
            # 新增类别：支出/收入大类与小类、转账小类（转账大类固定不给加）
            _add_opts = "".join(
                f'<option value="{k}">{CAT_KINDS[k]}</option>'
                for k in ("expense1", "expense2", "income1", "income2", "transfer2"))
            _parent_opts = "".join(
                f'<option value="{esc(b)}">{esc(b)}</option>'
                for b in list(cats_cfg.get("expense") or {})
                + list(cat_dict("income", cats_cfg.get("income")))
                + FIXED_CAT1["transfer"])
            # 逐个管理：按类型+大类折叠，默认收起，点大类展开小类
            _cat_rows = ""
            for _kind, _label in (("expense", "支出"), ("income", "收入"),
                                  ("transfer", "转账")):
                _bigs = [x for x in _cat_ents if x["cat_kind"] == _kind + "1"]
                if not _bigs:
                    continue
                _cat_rows += (f'<div class="grp-title">{_label}类别'
                              + ('（拖动大类排序）' if _kind != "transfer" else "")
                              + '</div>'
                              f'<div data-drag-group="1" data-drag-action="reorder_cats" '
                              f'data-drag-kind="{_kind}">')
                for _big in _bigs:
                    _subs = [x for x in _cat_ents
                             if x["cat_kind"] == _kind + "2"
                             and x["parent"] == _big["name"]]
                    _fixed = _kind == "transfer"
                    _cat_rows += (
                        f'<details class="acct-fold" data-keep="set-cat-{_kind}-{esc(_big["name"])}"'
                        + (f' draggable="true" data-name="{esc(_big["name"])}" title="拖动排序"'
                           if not _fixed else "")
                        + '>'
                        f'<summary>{esc(_big["name"])}'
                        + _src_badge(_cat_is_builtin(_kind, _big["name"]))
                        + (f'<span class="cnt">固定大类 · {len(_subs)} 个小类 · </span>'
                           if _fixed else
                           f'<span class="cnt">{len(_subs)} 个小类 · </span>')
                        + cnt_link(_big, entity_count(recs, _big))
                        + '<span class="chev">⌄</span></summary>')
                    if not _fixed:
                        _cat_rows += list_row(
                            "改名/删除这个大类", "",
                            '<span class="chev">›</span>',
                            href=edit_href("cats", _big))
                    for x in _subs:
                        _cat_rows += list_row(
                            esc(x["name"]) + _src_badge(
                                _cat_is_builtin(_kind, x["name"], x["parent"])), "",
                            cnt_link(x, entity_count(recs, x))
                            + '<span class="chev">›</span>',
                            href=edit_href("cats", x))
                    _cat_rows += '</details>'
                _cat_rows += '</div>'
            body = head + edit_panel("cats", "category") \
                + '<div class="grp-title">新增类别</div>' \
                + '<form method="post" action="/settings/cats"><div class="add-card">' \
                + '<input type="hidden" name="action" value="add_entity">' \
                + '<input type="hidden" name="kind" value="category">' \
                + '<div class="inline-form"><select name="cat_kind" aria-label="类别类型">' \
                + _add_opts \
                + f'</select><select name="parent" aria-label="所属大类">{_parent_opts}</select>' \
                + '<input name="name" placeholder="新类别名字" autocomplete="off" required>' \
                + '<button type="submit">＋新增</button></div>' \
                + '<p class="hint" style="margin-top:8px">支出、收入大类可新增/改名；转账大类固定，' \
                  '只能在其下加小类（小类要选所属大类）。</p></div></form>' \
                + '<div class="grp-title">逐个管理（点大类展开小类，改名会同时改历史记录）</div>' \
                + _cat_rows \
                + '<p class="grp-note" style="margin:4px 4px 12px">下面是整表编辑：改完点底部保存，' \
                  + '记一笔里的类别选择会同步更新。转账大类固定，改了大类名保存时会被还原，' \
                  + '只改小类。与程序自带默认同名的算「自带」，其余算「自加」。</p>' \
                + '<form method="post" action="/settings/cats">' \
                + cat_card("支出类别", "expense_cats", 10,
                           _cat_txt(cats_cfg.get("expense") or {}),
                           "每行一个大类，格式：大类：小类1、小类2（大类可改）") \
                + cat_card("收入类别", "income_cats", 6,
                           _cat_txt(cat_dict("income", cats_cfg.get("income"))),
                           "每行一个大类，格式：大类：小类1、小类2（大类可改）") \
                + cat_card("转账类别", "transfer_cats", 5,
                           _cat_txt(cat_dict("transfer", cats_cfg.get("transfer"))),
                           "大类固定（转账/借入/借出/还款/收款），只改小类；借贷小类默认同名") \
                + '<div class="savebar"><button type="submit">保存类别</button></div></form>' \
                + _orphan_section(recs, cats_cfg) \
                + '<div class="grp-title danger-zone">恢复与清理</div>' \
                  + '<form method="post" action="/settings/cats"><div class="list-card">' \
                  + '<button type="submit" name="action" value="restore_defaults" class="app-row" ' \
                  + '>' \
                  + '<span class="mid"><span class="nm">恢复默认类别</span>' \
                  + '<span class="sub" style="display:block">回到程序自带类别，默认成员恢复为「自己」</span></span></button>' \
                  + '<button type="submit" name="action" value="clear_custom" class="app-row" ' \
                  + '>' \
                  + '<span class="mid"><span class="nm">清除自加类别</span>' \
                  + '<span class="sub" style="display:block">给别人用时去掉自己加的类别</span></span></button>' \
                  + '</div></form>' \
                  + '<p class="grp-note">恢复默认/清除自加只改类别配置，不动任何历史记录。</p>'

        elif section == "merchants":
            body = head + edit_panel("merchants", "merchant") \
                + add_form("merchants", "merchant", "新商家名字") \
                + '<input id="setMerchSearch" class="search-pill" placeholder="搜索商家" ' \
                  + 'autocomplete="off" style="margin:6px 0 12px">' \
                + f'<div class="grp-title">全部商家（{len(merchs)}，按最近使用）</div>' \
                  + '<div class="list-card" id="setMerchList">' \
                + "".join(list_row(esc(m) + _src_badge(m in DEFAULT_MERCHANTS), "",
                                   cnt_link({"kind": "merchant", "cat_kind": "", "parent": "", "name": m},
                                            merch_cnt[m])
                                   + '<span class="chev">›</span>',
                                   href=edit_href("merchants", {"kind": "merchant", "cat_kind": "",
                                                             "parent": "", "name": m}))
                          for m in merchs) \
                + '</div><p class="grp-note">改名会同时改掉该商家所有历史记录；删除时有记录的' \
                  + '要先迁移到其他商家或留空，删掉的商家进回收站可恢复。新增的商家记一笔时可选。</p>' \
                + """<script>
var sms=document.getElementById("setMerchSearch");
if(sms)sms.addEventListener("input",function(){
document.querySelectorAll("#setMerchList .app-row").forEach(function(b){
b.style.display=(b.textContent.indexOf(sms.value)!==-1)?"":"none";});});
</script>"""

        elif section == "tags":
            tags_sorted = sorted(tag_cnt, key=lambda t: -tag_cnt[t])
            body = head + edit_panel("tags", "tag") \
                + add_form("tags", "tag", "新标签名字") \
                + f'<div class="grp-title">全部标签（{len(tags_sorted)}）</div>' \
                + ('<div class="list-card">' + "".join(
                    list_row(esc(t) + _src_badge(t in DEFAULT_TAGS), "",
                             cnt_link({"kind": "tag", "cat_kind": "", "parent": "", "name": t},
                                      tag_cnt[t])
                             + '<span class="chev">›</span>',
                                   href=edit_href("tags", {"kind": "tag", "cat_kind": "",
                                                  "parent": "", "name": t}))
                    for t in tags_sorted) \
                   + '</div>' if tags_sorted else '<div class="empty">还没有标签</div>') \
                + '<p class="grp-note">改名会同时改掉所有带这个标签的历史记录；删除时有记录的' \
                  + '要先迁移到其他标签或留空，删掉的标签进回收站可恢复。</p>'

        elif section == "members":
            members_sorted = sorted(member_cnt, key=lambda m: -member_cnt[m])
            body = head + edit_panel("members", "member") \
                + add_form("members", "member", "新成员名字") \
                + f'<div class="grp-title">全部成员（{len(members_sorted)}）</div>' \
                + '<div class="list-card">' + "".join(
                    list_row(esc(m) + _src_badge(m in DEFAULT_MEMBERS),
                             "默认成员" if m == CONFIG.get("default_member") else "",
                             cnt_link({"kind": "member", "cat_kind": "", "parent": "", "name": m},
                                      member_cnt[m])
                             + '<span class="chev">›</span>',
                                   href=edit_href("members", {"kind": "member", "cat_kind": "",
                                                     "parent": "", "name": m}))
                    for m in members_sorted) + '</div>' \
                + '<p class="grp-note">改名会同时改掉该成员所有历史记录；删除时有记录的' \
                  + '要先迁移到其他成员或留空，删掉的成员进回收站可恢复。默认成员在「其他设置」里改。</p>'

        elif section == "reimburse":
            body = head \
                + f'<div class="set-hero"><div class="big">待报销 ¥{money(pend_amt)}</div>' \
                  + f'<div class="sub">{len(pend)} 笔待报销</div></div>' \
                + '<div class="grp-title">管理</div><div class="list-card">' \
                  + '<a class="app-row" href="/reimburse"><span class="mid">' \
                  + '<span class="nm">去报销管理</span>' \
                  + '<span class="sub" style="display:block">勾选待报销记录，登记报销款到账</span></span>' \
                  + '<span class="chev">›</span></a></div>' \
                  + '<p class="grp-note">记支出时报销胶囊选「待报销」；报销款到账后在报销管理里' \
                  + '登记，会自动记一笔报销款收入并把原支出标为已报销。</p>'

        elif section == "refund":
            body = head \
                + f'<div class="set-hero"><div class="big">退款 ¥{money(refund_amt)}</div>' \
                  + f'<div class="sub">{len(refunds)} 笔退款记录</div></div>' \
                + '<div class="grp-title">管理</div><div class="list-card">' \
                  + '<a class="app-row" href="/search?refund=1"><span class="mid">' \
                  + '<span class="nm">查看退款明细</span>' \
                  + '<span class="sub" style="display:block">显示全部退款记录，可再按关键词、日期搜索</span></span>' \
                  + '<span class="chev">›</span></a>' \
                  + '<a class="app-row" href="/search"><span class="mid">' \
                  + '<span class="nm">搜索原支出记退款</span>' \
                  + '<span class="sub" style="display:block">找到原支出后点进详情记退款</span></span>' \
                  + '<span class="chev">›</span></a></div>' \
                  + '<p class="grp-note">记退款：打开原支出详情，点「退款」。退款按净额冲减支出。</p>'

        elif section == "attach":
            _st = attachment_stats(recs)
            _orphan_rows = "".join(
                f'<a class="app-row" href="/attach/{quote(_n)}" target="_blank">'
                f'<span class="mid"><span class="nm">{esc(_n)}</span></span>'
                f'<span class="val">{_fmt_bytes(_st["files"][_n])}</span>'
                f'<span class="chev">›</span></a>'
                for _n in _st["orphans"][:100])
            _missing_rows = "".join(
                f'<div class="app-row"><span class="mid"><span class="nm">{esc(_n)}</span>'
                f'<span class="sub" style="display:block">记录引用了但文件不在，可能是还没同步过来</span></span></div>'
                for _n in _st["missing"][:100])
            body = head \
                + f'<div class="set-hero"><div class="big">附件 {len(_st["files"])} 个 · {_fmt_bytes(_st["total_size"])}</div>' \
                  + f'<div class="sub">当前空间「{esc(CURRENT_SPACE_NAME)}」· {_st["recs_with"]} 笔记录带附件 · ' \
                  + f'被引用 {len(_st["referenced"]) - len(_st["missing"])} 个（{_fmt_bytes(_st["ref_size"])}）</div></div>' \
                + '<div class="grp-title">管理</div><div class="list-card">' \
                  + '<a class="app-row" href="/search?attach=1"><span class="mid">' \
                  + '<span class="nm">查看有附件的记录</span>' \
                  + f'<span class="sub" style="display:block">共 {_st["recs_with"]} 笔，可再按关键词、日期搜索</span></span>' \
                  + '<span class="chev">›</span></a></div>' \
                + f'<div class="grp-title">孤儿附件（{len(_st["orphans"])} 个 · {_fmt_bytes(_st["orphan_size"])}）</div>' \
                + ('<div class="list-card">' + _orphan_rows + '</div>'
                   + (f'<p class="grp-note">只列前 100 个，共 {len(_st["orphans"])} 个。</p>'
                      if len(_st["orphans"]) > 100 else '')
                   + '<form method="post" action="/settings/attach" style="margin-top:10px">'
                     '<input type="hidden" name="action" value="clean_orphan_attach">'
                     f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                     f'<button type="submit" class="danger" style="width:100%">清理孤儿附件（{len(_st["orphans"])} 个，释放 {_fmt_bytes(_st["orphan_size"])}）</button></form>'
                   if _st["orphans"] else
                   '<div class="empty">没有孤儿附件，磁盘上的附件都有记录引用。</div>') \
                + (f'<div class="grp-title">缺失附件（{len(_st["missing"])} 个）</div>'
                   '<div class="list-card">' + _missing_rows + '</div>'
                   if _st["missing"] else '') \
                + '<p class="grp-note">孤儿附件 = 磁盘上有、但没有任何记录引用的文件（回收站里记录引用的不算孤儿，恢复后还要用）。' \
                  '清理只删这些文件，不动记录；删之前会先出确认页。</p>'

        elif section == "sync":
            _cfg = _sync_cfg()
            _confs = _cfg.get("conflicts", [])
            _pend_recs, _pend_cfgs = _conflict_files()
            _auto_conf = _cfg.get("auto_conflict", True) is not False
            _auto_unc = bool(_cfg.get("auto_uncertain"))
            def _fmt_size(n):
                return (f"{n} B" if n < 1024 else
                        f"{n/1024:.1f} KB" if n < 1024*1024 else
                        f"{n/1024/1024:.1f} MB")
            _confirm_del = get("confirm_delete", "")
            _pend_rows = ""
            for _x in _pend_recs:
                _nm = esc(_x["name"])
                _mtime = (datetime.fromtimestamp(_x["mtime"]).strftime("%Y-%m-%d %H:%M")
                          if _x.get("mtime") else "")
                _meta = (esc(_x["source"]) + " · "
                         + ("确定冲突" if _x["certain"] else "不确定副本")
                         + f" · {_fmt_size(_x.get('size', 0))} · {_x['count']} 笔"
                         + (f" · 最新修改 {esc(str(_x.get('latest') or '')[:16].replace('T', ' '))}"
                            if _x.get("latest") else "")
                         + (f" · 文件时间 {_mtime}" if _mtime else "")
                         + ("" if _x["valid"] else " · 内容不合法，不能合并")
)
                def _cf_form(_act, _label, _cls="btn-outline", _dis=""):
                    return ('<form method="post" action="/settings/sync" style="display:inline">'
                            f'<input type="hidden" name="action" value="conflict_file">'
                            f'<input type="hidden" name="op" value="{_act}">'
                            f'<input type="hidden" name="name" value="{_nm}">'
                            f'<button type="submit" class="{_cls}"{_dis}>{_label}</button></form>')
                _btns = (_cf_form("merge", "合并", _dis="" if _x["valid"] else " disabled")
                         + ' <a class="btn-outline" style="display:inline-block;padding:6px 12px;'
                           'border:1px solid var(--border);border-radius:8px;color:#c0392b" '
                           f'href="/settings/sync?confirm_delete={quote(_x["name"])}">删除</a>')
                _pend_rows += ('<div class="app-row">'
                               f'<input type="checkbox" class="cf-check" form="conflict-batch" '
                               f'name="names" value="{_nm}" style="margin-right:8px">'
                               '<span class="mid">'
                               f'<span class="nm">{_nm}</span>'
                               f'<span class="sub" style="display:block">{_meta}</span>'
                               f'<span style="display:block;margin-top:6px">{_btns}</span>'
                               '</span></div>')
                if _confirm_del == _x["name"]:
                    _pend_rows += (
                        '<div class="add-card" style="border:1px solid #c0392b">'
                        f'<h3>删除冲突文件？</h3><p class="hint">{_nm}（{_meta}）</p>'
                        '<p class="hint">删除后移入 conflict-backups/ 归档，可恢复，'
                        '不会合并进主文件，也不是真删。</p>'
                        + _cf_form("delete", "确认删除（归档可恢复）", _cls="danger")
                        + ' <a href="/settings/sync">取消</a></div>')
            _hist = _cfg.get("conflict_history", [])
            _hist_html = "".join(
                '<div class="app-row"><span class="mid"><span class="nm">'
                + esc(str(_h.get("at", ""))[:16].replace("T", " ")) + ' '
                + esc(str(_h.get("file", ""))) + '</span>'
                + '<span class="sub" style="display:block">'
                + esc(str(_h.get("result", ""))) + '</span></span></div>'
                for _h in reversed(_hist))
            _batch_del = [x for x in get("confirm_batch_delete", "").splitlines() if x]
            _batch_confirm_html = ""
            if _batch_del:
                _batch_confirm_html = (
                    '<div class="add-card" style="border:1px solid #c0392b">'
                    f'<h3>舍弃所选 {len(_batch_del)} 个冲突文件？</h3>'
                    '<p class="hint">' + "<br>".join(esc(x) for x in _batch_del) + '</p>'
                    '<p class="hint">舍弃后移入 conflict-backups/ 归档，可恢复，'
                    '不会合并进主文件，也不是真删。</p>'
                    '<form method="post" action="/settings/sync">'
                    '<input type="hidden" name="action" value="conflict_batch">'
f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    '<input type="hidden" name="op" value="delete">'
                    '<input type="hidden" name="confirm" value="1">'
                    + "".join(f'<input type="hidden" name="names" value="{esc(x)}">'
                              for x in _batch_del)
                    + '<button type="submit" class="danger">确认舍弃所选（归档可恢复）</button>'
                    ' <a href="/settings/sync">取消</a></form></div>')
            _conf_file_html = (
                '<div class="grp-title">冲突处理</div><div class="list-card">'
                + list_row("自动处理",
                           "已开启：启动、打开明细或本页时自动合并"
                           if _auto_conf else "已关闭：只在手动检查时合并",
                           '<form method="post" action="/settings/sync">'
                           '<input type="hidden" name="action" value="toggle_auto_conflict">'
                           + ('<input type="hidden" name="enabled" value="0">'
                              '<button type="submit" class="btn-outline">关闭</button>'
                              if _auto_conf else
                              '<input type="hidden" name="enabled" value="1">'
                              '<button type="submit">开启自动处理</button>')
                           + '</form>')
                + list_row("不确定副本自动合并",
                           "已开启：(1)/副本/设备名等副本也自动合并"
                           if _auto_unc else "已关闭（默认）：只提示，手动检查才合并",
                           '<form method="post" action="/settings/sync">'
                           '<input type="hidden" name="action" value="toggle_auto_uncertain">'
                           + ('<input type="hidden" name="enabled" value="0">'
                              '<button type="submit" class="btn-outline">关闭</button>'
                              if _auto_unc else
                              '<input type="hidden" name="enabled" value="1">'
                              '<button type="submit">开启</button>')
                           + '</form>')
                + (list_row("config冲突副本（只提示不自动合并）",
                            "、".join(esc(os.path.basename(x)) for x in _pend_cfgs))
                   if _pend_cfgs else "")
                + '</div>'
                + f'<div class="grp-title">冲突副本文件（{len(_pend_recs)}，可单选/多选/全选）</div>'
                + (('<form id="conflict-batch" method="post" action="/settings/sync">'
                    '<input type="hidden" name="action" value="conflict_batch">'
f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    '<div class="add-card"><label><input type="checkbox" '
                    'onchange="document.querySelectorAll(\'.cf-check\').forEach(c=>c.checked=this.checked)"> 全选</label> '
                    '<button type="submit" name="op" value="merge">合并所选</button> '
                    '<button type="submit" name="op" value="delete" class="btn-outline" '
                    'style="color:#c0392b">舍弃所选</button>'
                    '<p class="hint">不操作就是保留，文件留着下次还在列表。舍弃=移入 conflict-backups/ 归档可恢复，不合并、不真删。自动合并开关开时，确定冲突仍会自动合并。</p>'
                    '</div></form>'
                    + _batch_confirm_html
                    + '<div class="list-card">' + _pend_rows + '</div>')
                   if _pend_recs else '<p class="grp-note">无待处理冲突副本。</p>')
                + '<div class="list-card">' 
                + list_row("上次处理",
                           esc(str(_cfg.get("last_conflict_at") or "从未处理")[:16].replace("T", " ")),
                           f'<span class="val">{esc(_cfg.get("last_conflict_result") or "")}</span>')
                + '</div>'
                + '<form method="post" action="/settings/sync"><div class="add-card">'
                + '<input type="hidden" name="action" value="check_conflicts">'
                + '<button type="submit" style="width:100%">检查冲突</button>'
                + '<p class="hint">本地文件同步（网盘、同步盘等）'
                  '和线上同步都可能冲突，统一同一套冲突处理：应用自动按记录合并'
                  '（按 uuid 比修改时间新者胜、删除墓碑生效），被覆盖版本进下方'
                  '冲突列表可恢复，不用二选一。确定冲突副本自动合并；'
                  '(1)/副本/设备名等不确定副本默认只提示。合并前自动备份主文件，'
                  '冲突副本移入 conflict-backups/ 归档不直接删；'
                  'config 冲突副本只提示不自动合并。</p></div></form>'
                + (f'<div class="grp-title">冲突处理记录（{len(_hist)}）</div>'
                   + '<div class="list-card">' + _hist_html + '</div>' if _hist else ""))
            _conf_html = ""
            for _i, _c in enumerate(_confs):
                _w, _l = _c.get("winner", {}), _c.get("loser", {})
                _conf_html += (
                    f'<div class="app-row"><span class="mid"><span class="nm">'
                    f'{esc(str(_l.get("ts", ""))[:16])} {esc(str(_l.get("type", "")))} '
                    f'¥{money(_l.get("amount") or 0)}</span>'
                    f'<span class="sub" style="display:block">胜出：{esc(str(_w.get("note") or ""))} '
                    f'（{esc(str(_w.get("updated_at", "")))}）；被覆盖：{esc(str(_l.get("note") or ""))} '
                    f'（{esc(str(_l.get("updated_at", "")))}）</span></span>'
                    f'<form method="post" action="/settings/sync">'
                    f'<input type="hidden" name="action" value="restore_conflict">'
                    f'<input type="hidden" name="idx" value="{_i}">'
                    f'<button type="submit" class="btn-outline">恢复旧版</button></form></div>')
            _sp_rows = ""
            for _x in spaces_registry()["spaces"]:
                _sp_rows += ('<label class="switch-row"><span>' + esc(_x["name"])
                             + ("（当前）" if _x["id"] == CURRENT_SPACE_ID else "")
                             + '</span><input type="checkbox" class="switch" name="spaces" value="'
                             + esc(_x["id"]) + '"'
                             + (" checked" if _space_sync(_x["id"]).get("enabled") else "")
                             + '></label>')
            body = (head \
                + '<div class="add-card"><h3>两种同步方式</h3>'
                  '<p class="hint">方式一：你把整个记账目录交给自己的同步工具（Syncthing、网盘客户端等），'
                  '应用不参与，下面直接告诉你该同步哪个目录。</p>'
                  '<p class="hint">方式二：填 WebDAV 地址、账号和密码，应用自己上传下载，'
                  '保存后自动生效，不用点按钮，也不用装任何同步软件。</p>'
                  '<p class="hint">两种可以只用一种。本地优先：没网照常记，记录先存本机，联网后再同步，不会丢。</p></div>' \
                + '<div class="grp-title">同步状态</div><div class="list-card">' \
                + list_row("当前记账空间", esc(CURRENT_SPACE_NAME)) \
                + list_row("本设备 ID", esc(device_id())) \
                + list_row("当前空间同步", ("参与 · 同步ID " + esc(_cfg.get("sync_id", ""))
                                        if _cfg.get("enabled") else "未参与（只留本机）")) \
                + list_row("上次同步", esc(_cfg.get("last_sync") or "从未同步"),
                           f'<span class="val">{esc(_cfg.get("last_result") or "")}</span>') \
                + (list_row("后台同步异常", esc(_cfg.get("last_sync_error") or "")) \
                   if _cfg.get("last_sync_error") else "") \
                + '</div>' \
                + '<div class="grp-title">方式一：自己同步文件夹</div><div class="add-card">' \
                + '<p class="hint">把下面这个目录加进你的同步工具（Syncthing、OneDrive/Dropbox/坚果云客户端等），'
                  '多台设备就共用同一份数据。应用不参与，这里也不需要任何设置。</p>' \
                + '<div style="word-break:break-all;background:var(--bg);color:var(--ink);border-radius:10px;'
                  'padding:10px 12px;font-family:ui-monospace,Consolas,monospace;font-size:13px">'
                + esc(sync_display_dir()) + '</div>' \
                + '<p class="hint">目录里放着 spaces/（各空间记录）、spaces.json、config.json。'
                  '同步软件生成的冲突副本，应用打开页面时会自动检测并合并：'
                  'Syncthing / Resilio 的 .sync-conflict-* 副本、'
                  'Dropbox / Nextcloud / 坚果云的 conflicted copy / 冲突副本。'
                  '被覆盖的版本进下方冲突列表可恢复。</p>' \
                + '<p class="hint">手机上的网盘 App 不提供可读文件夹，手机端请用 Syncthing 这类'
                  '整目录同步工具，或者用下面的方式二。</p></div>' \
                + '<div class="grp-title">方式二：WebDAV 自动同步（所有空间共用）</div>' \
                + '<form method="post" action="/settings/sync"><div class="add-card">' \
                + '<input type="hidden" name="action" value="save_sync">' \
                + '<div style="margin-top:10px"><label>WebDAV 地址（坚果云/Nextcloud/群晖）</label>' \
                + '<select onchange="var u=document.getElementById(\'dav-url\');if(this.value)u.value=this.value;" '
                  'aria-label="常用 WebDAV 服务">'
                  '<option value="">选择常用服务，自动填入地址…</option>'
                  '<option value="https://dav.jianguoyun.com/dav/">坚果云</option>'
                  '<option value="https://example.com/remote.php/dav/files/用户名">Nextcloud / ownCloud</option>'
                  '<option value="https://example.com:5006">群晖 WebDAV Server</option>'
                  '</select></div>' \
                + '<div style="margin-top:10px">' \
                + f'<input id="dav-url" name="webdav_url" value="{esc(_cfg.get("webdav_url", ""))}" '
                  'placeholder="https://dav.example.com/remote.php/dav/files/用户名" '
                  'autocomplete="off"></div>' \
                + '<div style="margin-top:10px"><label>WebDAV 账号</label>' \
                + f'<input name="webdav_user" value="{esc(_cfg.get("webdav_user", ""))}" '
                  'autocomplete="off"></div>' \
                + '<div style="margin-top:10px"><label>WebDAV 密码/应用密码'
                  + ("（已保存，留空不改）" if _cfg.get("webdav_pass") else "") + '</label>' \
                + '<input name="webdav_pass" type="password" autocomplete="new-password"></div>' \
                + '<label class="switch-row"><span>清除已保存的 WebDAV 密码</span>' \
                + '<input type="checkbox" class="switch" name="clear_pass" value="1"></label>' \
                + '<p class="hint">保存后自动生效：这笔记完约 5 秒自动上传；空闲时每 5 分钟'
                  '拉一次其它设备的变更。自动同步只处理当前打开的空间，切换空间会自动补一次，'
                  '其它空间可以点下面的按钮同步。每次同步后自动清理旧包，每台设备只留最新 1 个'
                  '（包是全量快照，删旧包不丢记录）。</p>' \
                + '<p class="hint">密码保存在本机各空间配置里（明文），请用应用密码，'
                  '不要用主账号密码；同步包本身不含密码。</p>' \
                + '<button type="submit" style="width:100%">保存 WebDAV（应用到所有空间）</button></div></form>' \
                + '<form method="post" action="/settings/sync" style="margin-top:8px">'
                  '<input type="hidden" name="action" value="test_sync">'
                  '<button type="submit" class="btn-outline" style="width:100%">'
                  '测试已保存的 WebDAV</button></form>' \
                + '<div class="grp-title">参与自动同步的空间</div>' \
                + '<form method="post" action="/settings/sync"><div class="add-card">' \
                + '<input type="hidden" name="action" value="save_sync_spaces">' \
                + _sp_rows \
                + '<p class="hint">勾选的空间共用这个 WebDAV，远端按空间 ID 分目录，互不混淆；'
                  '不勾的空间只留本机，不产生任何流量。</p>' \
                + '<button type="submit" style="width:100%">保存参与自动同步的空间</button></div></form>' \
                + '<div class="grp-title">手动同步（自动同步失效时用）</div>' \
                + '<form method="post" action="/settings/sync"><div class="add-card">' \
                + '<input type="hidden" name="action" value="sync_now">' \
                + '<button type="submit" style="width:100%">立即同步当前空间</button>' \
                + '<p class="hint">正常情况不用点：改完自动上传、空闲自动拉取。'
                  '手动同步会先拉取其它设备的包合并，再推送本机包。</p></div></form>' \
                + '<form method="post" action="/settings/sync" style="margin-top:8px">'
                  '<input type="hidden" name="action" value="sync_all">'
                  '<button type="submit" class="btn-outline" style="width:100%">'
                  '同步所有参与的空间</button></form>' \
                + _conf_file_html
                + '<div class="grp-title">手动同步包</div><div class="list-card">' \
                + '<a class="app-row" href="/sync/export"><span class="mid">'
                  '<span class="nm">导出同步包</span>'
                  '<span class="sub" style="display:block">jsonl.gz，含墓碑，可发到另一台设备导入</span>'
                  '</span><span class="chev">›</span></a>' \
                + '</div><form method="post" action="/sync/import" '
                  'enctype="multipart/form-data"><div class="add-card">' \
                + '<div><label>导入同步包并合并</label>'
                  '<input type="file" name="package" accept=".gz,.jsonl" required></div>' \
                + '<button type="submit" style="width:100%;margin-top:10px">导入合并</button>'
                  '</div></form>' \
                + f'<div class="grp-title">冲突列表（{len(_confs)}）</div>' \
                + ('<div class="list-card">' + _conf_html + '</div>' if _confs
                   else '<p class="grp-note">暂无冲突。本地或线上同步同时改同一笔时，被覆盖的版本会出现在这里，可恢复。</p>') \
                + '<p class="grp-note">一期同步记录数据；账本/账户/类别等结构设置不自动合并，'
                  '新设备可用「复制记账空间」带结构。同步不等于备份，建议保留定期备份。</p>')

        elif section == "other":
            body = head \
                + '<form method="post" action="/settings/other">' \
                  + '<div class="grp-title">记账偏好</div><div class="edit-card">' \
                  + '<h3>默认成员</h3><p class="hint">记一笔时使用人的默认值</p>' \
                + f'<input name="default_member" value="{esc(CONFIG.get("default_member", ""))}" ' \
                  + 'autocomplete="off"></div>' \
                  + '<div class="savebar"><button type="submit">保存</button></div></form>' \
                + '<div class="grp-title">数据</div><div class="list-card">' \
                  + '<a class="app-row" href="/export?page=1&scope=all"><span class="mid">' \
                  + '<span class="nm">导出全部记录</span>' \
                  + '<span class="sub" style="display:block">Excel 文件</span></span>' \
                  + '<span class="chev">›</span></a>' \
                  + '<a class="app-row" href="/accounts"><span class="mid">' \
                  + '<span class="nm">查看账户列表</span></span><span class="chev">›</span></a></div>'

        elif section == "migrate":
            _kind = get("kind", "account")
            if _kind not in ENTITY_KINDS:
                _kind = "account"
            _src = parse_entity(get("src", ""))
            _dst = parse_entity(get("target", ""))
            _ents = all_entities(recs, _kind)
            def _opts(sel):
                out = '<option value="">请选择</option>'
                for x in _ents:
                    v = encode_entity(_kind, x["name"], x["cat_kind"], x["parent"])
                    cur = (sel["name"], sel["cat_kind"], sel["parent"]) == \
                        (x["name"], x["cat_kind"], x["parent"])
                    out += (f'<option value="{esc(v)}"{" selected" if cur else ""}>'
                            f'{esc(entity_label(x))}（{entity_count(recs, x)} 笔）</option>')
                return out
            _kind_opts = "".join(
                f'<option value="{k}"{" selected" if k == _kind else ""}>{v}</option>'
                for k, v in ENTITY_KINDS.items())
            _preview = ""
            if _src["name"] and _src["kind"] == _kind:
                _n = entity_count(recs, _src)
                _preview = (f'<div class="warn-note">「{esc(entity_label(_src))}」下有 '
                            f'<b>{_n} 笔</b>历史记录，迁移会同时改掉这些记录（操作前自动备份，'
                            f'笔数和金额不变）。迁移不删除源，删除请去对应管理页。</div>')
                if _dst["name"]:
                    _preview += (
                        f'<form method="post" action="/settings/migrate">'
                        f'<input type="hidden" name="action" value="migrate_entity">'
f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                        f'<input type="hidden" name="kind" value="{_kind}">'
                        f'<input type="hidden" name="src" value="{esc(encode_entity(_kind, _src["name"], _src["cat_kind"], _src["parent"]))}">'
                        f'<input type="hidden" name="target" value="{esc(encode_entity(_kind, _dst["name"], _dst["cat_kind"], _dst["parent"]))}">'
                        f'<div class="savebar"><button type="submit">确认迁移 {_n} 笔</button></div></form>')
            body = head \
                + '<form method="get" action="/settings/migrate"><div class="add-card mig-form">' \
                + f'<label>迁移类型</label><select name="kind" onchange="this.form.src.value=\'\';this.form.target.value=\'\';this.form.submit()">{_kind_opts}</select>' \
                + f'<label>源（从这里迁出）</label><select name="src" onchange="this.form.submit()">{_opts(_src)}</select>' \
                + f'<label>目标（迁到这里）</label><select name="target" onchange="this.form.submit()">{_opts(_dst)}</select>' \
                + '<p class="hint">选好源和目标后，下面会显示影响笔数并出现确认按钮。</p></div></form>' \
                + _preview

        elif section == "history":
            _q = get("q", "").strip()
            _old_q = get("old", "").strip()
            _new_q = get("new", "").strip()
            _field = get("field", "")
            _start, _end = get("start", ""), get("end", "")
            _all = list(_state.get("by_uuid", {}).values())
            _rows_h = []
            for r in _all:
                for hid, e in history_entries(r):
                    _at = str(e.get("at") or "")
                    if _field and e.get("field") != _field:
                        continue
                    if _start and _at[:10] < _start:
                        continue
                    if _end and _at[:10] > _end:
                        continue
                    # 旧值/新值可分别留空：只填旧值=从该值变走，只填新值=变到该值，
                    # 都填=从旧值变到新值（如从 B 变 A）；按显示值和原始值一起匹配。
                    if _old_q:
                        _ov = (hist_val(e.get("field", ""), e.get("old")) + " "
                               + str(e.get("old")))
                        if _old_q.lower() not in _ov.lower():
                            continue
                    if _new_q:
                        _nv = (hist_val(e.get("field", ""), e.get("new")) + " "
                               + str(e.get("new")))
                        if _new_q.lower() not in _nv.lower():
                            continue
                    if _q:
                        _hay = " ".join([hist_text(e), cat_label(r),
                                         r.get("account") or "",
                                         r.get("account2") or "",
                                         r.get("member") or "",
                                         r.get("merchant") or "",
                                         r.get("note") or "",
                                         r.get("ledger") or "",
                                         str(e.get("old")), str(e.get("new"))])
                        if _q.lower() not in _hay.lower():
                            continue
                    _rows_h.append((r, hid, e))
            _rows_h.sort(key=lambda x: str(x[2].get("at") or ""), reverse=True)
            _total_h = len(_rows_h)
            _rows_h = _rows_h[:300]
            _fopts = '<option value="">全部字段</option>' + "".join(
                f'<option value="{k}"{" selected" if _field == k else ""}>{v}</option>'
                for k, v in list(HISTORY_LABELS.items()) + [("_event", "创建")])
            _items_html = ""
            for r, hid, e in _rows_h:
                _href = (f"/settings/trash?record={quote(r['uuid'])}"
                         if r.get("deleted") else f"/record?id={quote(r['uuid'])}")
                _cb = ""
                if e.get("event") != "create":
                    _cb = (f'<input type="checkbox" name="items" '
                           f'value="{esc(r["uuid"])}|{hid}" '
                           f'style="width:20px;height:20px;flex:none;margin-top:2px">')
                _items_html += (
                    f'<div class="hist-row">{_cb}<div class="hm">'
                    f'<div class="ht">{esc(str(e.get("at") or "")[:16].replace("T", " "))}'
                    f' · <a href="{_href}">{esc(effective_type(r))} {esc(cat_label(r))} '
                    f'¥{money(dec(r["amount"]))} {esc(r["ts"][:10])}</a>'
                    f'{"（已删除）" if r.get("deleted") else ""}</div>'
                    f'{esc(hist_text(e))}</div></div>')
            body = head \
                + '<form method="get" action="/settings/history"><div class="add-card">' \
                + f'<label>关键词（账户/商家/备注等，可留空）</label><input name="q" value="{esc(_q)}" autocomplete="off">' \
                + '<div style="display:flex;gap:8px">' \
                + f'<div style="flex:1"><label>旧值</label><input name="old" value="{esc(_old_q)}" placeholder="例：家庭" autocomplete="off"></div>' \
                + f'<div style="flex:1"><label>新值</label><input name="new" value="{esc(_new_q)}" placeholder="例：自己" autocomplete="off"></div></div>' \
                + f'<label>字段</label><select name="field">{_fopts}</select>' \
                + '<div style="display:flex;gap:8px">' \
                + f'<div style="flex:1"><label>变更日期从</label><input type="date" name="start" value="{esc(_start)}"></div>' \
                + f'<div style="flex:1"><label>变更日期到</label><input type="date" name="end" value="{esc(_end)}"></div></div>' \
                + '<div class="savebar" style="display:flex;gap:8px"><button type="submit" style="flex:1;width:auto">搜索</button>' \
                + '<a class="btn btn-outline" style="display:flex;align-items:center" href="/settings/history">清除</a></div></div></form>' \
                + f'<div class="grp-title">变更记录（{_total_h} 条{"，只显示最近 300 条" if _total_h > 300 else ""}）</div>' \
                + ('<form method="post" action="/settings/history">'
                   '<input type="hidden" name="action" value="history_restore">'
                   '<input type="hidden" name="back" value="/settings/history">'
                   '<div class="card"><label style="display:flex;gap:8px;align-items:center">'
                   '<input type="checkbox" style="width:20px;height:20px" '
                   'onchange="var v=this.checked;document.querySelectorAll(\'input[name=items]\').forEach(function(c){c.checked=v})">'
                   '全选本页</label>' + _items_html + '</div>'
                   '<div class="savebar"><button type="submit">撤销/恢复勾选的变更</button></div></form>'
                   if _rows_h else '<div class="empty">没有符合的变更记录。旧记录从现在起的修改会自动记录。</div>') \
                + '<p class="grp-note">撤销/恢复会把勾选条目的字段改回旧值（最新条是撤销此修改，旧条是恢复到此前的旧值），撤销/恢复本身也会记入变更记录，可再撤销。' \
                  + '同一笔记录勾选多条时，按时间倒序逐条恢复，最终落到最早的旧值；只想恢复某一步，只勾那一条。' \
                  + '旧值对应的账户/类别/商家等已不存在时，会先提示创建或选现有目标，不会直接恢复成不存在的值。</p>'

        elif section == "trash":
            _entries = trash_entries()
            _del_recs = load_deleted_records()
            _kind_name = dict(ENTITY_KINDS)
            _detail_body = None
            _item_id, _rec_id = get("item", ""), get("record", "")
            if _item_id or _rec_id:
                def _drow(k, v):
                    return (f'<div class="trash-detail-row"><span>{esc(k)}</span>'
                            f'<span class="v">{esc(v)}</span></div>') if v not in ("", None) else ""
                def _dops(restore_act, purge_act, field, val):
                    return ('<div class="form-actions" style="display:flex;gap:8px">'
                            f'<form method="post" action="/settings/trash" style="flex:1;display:flex">'
                            f'<input type="hidden" name="action" value="{restore_act}">'
                            f'<input type="hidden" name="{field}" value="{esc(val)}">'
                            '<button type="submit" style="flex:1">恢复</button></form>'
                            f'<form method="post" action="/settings/trash" style="flex:1;display:flex">'
                            f'<input type="hidden" name="action" value="{purge_act}">'
                            f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                            f'<input type="hidden" name="{field}" value="{esc(val)}">'
                            '<button type="submit" class="danger" style="flex:1">彻底删除</button></form>'
                            '<a class="btn btn-ghost btn-sm" style="flex:1" href="/settings/trash">返回回收站</a></div>')
                _back = '<div class="subbar"><a class="back-btn" href="/settings/trash">‹ 回收站</a></div>'
                if _rec_id:
                    r = next((x for x in _del_recs if x["uuid"] == _rec_id), None)
                    if not r:
                        _detail_body = head + _back + '<div class="empty">回收站里找不到这笔记录</div>'
                    else:
                        _cls, _sign = amt_cls_sign(r)
                        _a1, _a2 = ("转出账户", "转入账户") if effective_type(r) in ("转账", "借出", "还款") else (("转入账户", "转出账户") if effective_type(r) in ("借入", "收款") else ("账户", "账户2"))
                        _rows_d = [("类型", effective_type(r)), ("大类", r.get("cat1", "")),
                                   ("小类", r.get("cat2", "")),
                                   ("金额", f"{_sign}¥{money(r['amount'])}"),
                                   ("利息", f"¥{money(r['interest'])}" if r.get("interest") is not None else ""),
                                   ("时间", (r.get("ts") or "")[:16]), ("账本", r.get("ledger", "")),
                                   (_a1, r.get("account", "")), (_a2, r.get("account2") or ""),
                                   ("使用人", r.get("member", "")), ("商家", r.get("merchant", "") or "无商家"),
                                   ("报销", reimburse_label(r) or "非报销"),
                                   ("标签", " ".join(r.get("tags") or [])),
                                   ("备注", r.get("note", "") or "无备注"),
                                   ("退款关联原支出", r.get("refund_of") or ""),
                                   ("报销关联原支出", f"{len(r.get('reimburse_of') or [])} 笔" if r.get("reimburse_of") else ""),
                                   ("删除时间", (r.get("updated_at") or "")[:16].replace("T", " ")),
                                   ("来源", r.get("source", "")), ("记录ID", r["uuid"])]
                        _detail_body = (head + _back
                            + f'<div class="card"><div style="display:flex;justify-content:space-between;align-items:center">'
                              f'<b class="amt-cat-title {_cls}" style="font-size:18px">{esc(cat_label(r))}</b>'
                              f'<b class="amt-{_cls}" style="font-size:26px">{_sign}{money(r["amount"])}</b></div>'
                              '<p class="muted">已删除明细（只读），恢复后回到原账本。</p></div>'
                            + '<div class="card">' + "".join(_drow(k, v) for k, v in _rows_d) + '</div>'
                            + _render_attachments(r.get("attachments", []), detail=True)
                            + history_card(r, f"/settings/trash?record={r['uuid']}")
                            + _dops("record_restore", "record_purge", "record_id", r["uuid"]))
                else:
                    x = next((e for e in _entries if e.get("id") == _item_id), None)
                    if not x:
                        _detail_body = head + _back + '<div class="empty">回收站里找不到这一项</div>'
                    else:
                        d = x.get("data") or {}
                        _rule = d.get("annual_fee_rule") or {}
                        _rule_s = ""
                        if isinstance(_rule, dict) and _rule:
                            _rule_s = "，".join(f"{k}={v}" for k, v in _rule.items() if v not in ("", None))
                        try:
                            _cur_n = entity_count(recs, {"kind": x["kind"], "name": x["name"],
                                                         "cat_kind": d.get("cat_kind", ""),
                                                         "parent": d.get("parent", "")})
                        except Exception:
                            _cur_n = ""
                        _rows_d = [("名称", x["name"]),
                                   ("类型", _kind_name.get(x["kind"], x["kind"])),
                                   ("类别类型", CAT_KINDS.get(d.get("cat_kind"), "")),
                                   ("所属大类", d.get("parent", "")),
                                   ("小类", "、".join(d.get("subs") or [])),
                                   ("分组", d.get("group", "")),
                                   ("隐藏", "是" if d.get("hidden") else "否"),
                                   ("不计入净资产", "是" if d.get("ignore") else "否"),
                                   ("账单日", f"每月{d['statement_day']}号" if d.get("statement_day") else ""),
                                   ("还款方式", {"fixed": "固定日期", "offset": "账单日后天数"}.get(d.get("due_day_mode"), "")),
                                   ("还款日", str(d["due_day"]) if d.get("due_day") is not None else ""),
                                   ("信用额度", f"¥{money(d['credit_limit'])}" if d.get("credit_limit") is not None else ""),
                                   ("年费", f"¥{money(d['annual_fee'])}" if d.get("annual_fee") is not None else ""),
                                   ("免年费规则", _rule_s),
                                   ("当前同名记录", f"{_cur_n} 笔" if _cur_n != "" else ""),
                                   ("删除时间", (x.get("deleted_at") or "")[:16].replace("T", " "))]
                        _detail_body = (head + _back
                            + f'<div class="card"><b style="font-size:18px">{esc(x["name"])}</b>'
                              f'<p class="muted">已删除{_kind_name.get(x["kind"], x["kind"])}（只读）。'
                              '恢复只恢复名称/配置，不会把已迁移走的记录迁回来。</p></div>'
                            + '<div class="card">' + "".join(_drow(k, v) for k, v in _rows_d) + '</div>'
                            + _dops("trash_restore", "trash_purge", "trash_id", x["id"]))
            _rows = ""
            for x in reversed(_entries):
                _rows += (
                    '<div class="app-row trash-row">'
                    f'<a class="mid" href="/settings/trash?item={quote(x["id"])}">'
                    f'<span class="nm">{esc(x["name"])}</span>'
                    f'<span class="sub" style="display:block">{_kind_name.get(x["kind"], x["kind"])}'
                    f' · {esc((x.get("deleted_at") or "")[:16].replace("T", " "))} 删除</span></a>'
                    '<span class="ops">'
                    f'<form method="post" action="/settings/trash" style="display:inline">'
                    f'<input type="hidden" name="action" value="trash_restore">'
                    f'<input type="hidden" name="trash_id" value="{esc(x["id"])}">'
                    f'<button type="submit">恢复</button></form>'
                    f'<form method="post" action="/settings/trash" style="display:inline">'
                    f'<input type="hidden" name="action" value="trash_purge">'
f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    f'<input type="hidden" name="trash_id" value="{esc(x["id"])}">'
                    f'<button type="submit" class="danger">彻底删除</button></form>'
                    '</span></div>')
            _rec_rows = ""
            for r in _del_recs[:100]:
                _rec_rows += (
                    '<div class="app-row trash-row">'
                    f'<a class="mid" href="/settings/trash?record={quote(r["uuid"])}">'
                    f'<span class="nm">{esc(effective_type(r))} {esc(cat_label(r))} ¥{money(dec(r["amount"]))}</span>'
                    f'<span class="sub" style="display:block">{esc(r["ts"][:16])} · {esc(r["ledger"])}'
                    f'{" · " + esc(r["note"]) if r.get("note") else ""}</span></a>'
                    '<span class="ops">'
                    f'<form method="post" action="/settings/trash" style="display:inline">'
                    f'<input type="hidden" name="action" value="record_restore">'
                    f'<input type="hidden" name="record_id" value="{esc(r["uuid"])}">'
                    f'<button type="submit">恢复</button></form>'
                    f'<form method="post" action="/settings/trash" style="display:inline">'
                    f'<input type="hidden" name="action" value="record_purge">'
f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    f'<input type="hidden" name="record_id" value="{esc(r["uuid"])}">'
                    f'<button type="submit" class="danger">彻底删除</button></form>'
                    '</span></div>')
            body = _detail_body if _detail_body is not None else head \
                + f'<div class="grp-title">删除的项目（{len(_entries)}）</div>' \
                + (f'<div class="list-card">{_rows}</div>' if _entries
                   else '<div class="empty">没有删除的项目</div>') \
                + f'<div class="grp-title">删除的明细（{len(_del_recs)}）</div>' \
                + (f'<div class="list-card">{_rec_rows}</div>' if _del_recs
                   else '<div class="empty">没有删除的明细</div>') \
                + ('<p class="grp-note">明细只显示最近删除的 100 笔。</p>'
                   if len(_del_recs) > 100 else '') \
                + '<p class="grp-note">恢复项目只恢复名称/配置，不会把已迁移走的记录迁回来；' \
                  + '彻底删除明细会从数据文件移除该笔及其变更记录（操作前自动备份）。</p>'

        else:  # about
            body = head \
                + f'<div class="set-hero"><div class="big">记账</div>' \
                  + f'<div class="sub">程序版本 v{VERSION}</div></div>' \
                + '<div class="grp-title">数据</div><div class="list-card">' \
                + list_row("记录", "", f'<span class="cnt">{len(recs)} 笔</span>') \
                + list_row("账本", "", f'<span class="cnt">{len(LEDGERS)} 个</span>') \
                + list_row("账户", "", f'<span class="cnt">{len(names)} 个</span>') \
                + '</div>'
            if getattr(sys, "frozen", False):
                body += '<div class="grp-title">运行环境</div><div class="list-card">' \
                    + list_row("app.py", "", f'<code>{esc(APP_PY_LOADED)}</code>') \
                    + list_row("数据目录", "", f'<code>{esc(DATA_FILE)}</code>') \
                    + list_row("同步目录", "",
                                f'<code>{esc(os.path.dirname(os.path.abspath(sys.executable)))}</code>') \
                    + '</div>'
            body += '<p class="grp-note">数据保存在本地文件中，格式开放；' \
                  + '类别、账户、成员、商家区分程序自带与自己添加，' \
                  + '恢复默认只改配置，不动历史记录。</p>'

        self._send(page(title, "", body, tab="settings",
                        ledger_html=_topbar_btn or None))


    # ---- 记一笔 / 改一笔 ----
    def _form_fields(self, recs, r=None, mode="add"):
        r = r or {}
        cats1 = sorted({x["cat1"] for x in recs if x.get("cat1")})
        cats2 = sorted({x["cat2"] for x in recs if x.get("cat2")})
        # 类别数据源：本地配置为准（用户改过什么就显示什么、顺序照配置）；
        # 程序默认只在新用户/新空间预置与恢复默认时用，配置为空才兜底。
        # 记录里出现但配置没有的类别附在末尾，避免编辑旧记录时选不到原类别。
        _cfg_cats = CONFIG.get("categories", {}) or {}
        def _rec_cats(types):
            c1s, c2s = set(), set()
            for x in recs:
                if effective_type(x) in types:
                    if x.get("cat1"): c1s.add(x["cat1"])
                    if x.get("cat2"): c2s.add(x["cat2"])
            return c1s, c2s
        _exp_src = _cfg_cats.get("expense") or DEFAULT_CATEGORIES["expense"]
        cat_map = {}
        for k, v in _exp_src.items():
            cat_map[k] = list(dict.fromkeys(v or []))
        for x in recs:
            if x.get("type") == "支出" and x.get("cat1"):
                subs = cat_map.setdefault(x["cat1"], [])
                if x.get("cat2") and x["cat2"] not in subs:
                    subs.append(x["cat2"])
        def _flat_cats(kind, types):
            _seen, _out = set(), []
            _src = _cfg_cats.get(kind) or DEFAULT_CATEGORIES.get(kind)
            for _subs in cat_dict(kind, _src).values():
                for v in _subs or []:
                    if v and v not in _seen:
                        _seen.add(v); _out.append(v)
            for v in sorted(_rec_cats(types)[1]):
                if v and v not in _seen:
                    _seen.add(v); _out.append(v)
            return _out
        inc_cats = _flat_cats("income", ("收入",))
        tran_cats = cat_dict("transfer", _cfg_cats.get("transfer"))["转账"]
        loan_cats = list(LOAN_TYPES)
        inc_map = cat_dict("income", _cfg_cats.get("income") or DEFAULT_CATEGORIES["income"])
        tran_map = cat_dict("transfer", _cfg_cats.get("transfer"))
        # 商家：按使用次数排（可搜索下拉的数据 + 常用商家 chips），只取已有商家记录
        merch_count = {}
        for x in recs:
            m = x.get("merchant") or ""
            if m:
                merch_count[m] = merch_count.get(m, 0) + 1
        _merch_last = {}
        for x in recs:
            if x.get("merchant"):
                _merch_last[x["merchant"]] = max(_merch_last.get(x["merchant"], ""), x["ts"])
        for _m in CONFIG.get("merchants", []):
            merch_count.setdefault(_m, 0)
        merchants = sorted(merch_count.items(), key=lambda kv: _merch_last.get(kv[0], ""), reverse=True)
        # 已有的标签（标签 chips 的数据）
        all_tags = sorted({t for x in recs for t in (x.get("tags") or [])}
                          | set(CONFIG.get("tags", [])))
        # 账户：只显示未隐藏、未删除的（可搜索下拉 + chips 的数据），按使用次数排
        acct_count = {}
        for x in recs:
            for k in ("account", "account2"):
                a = x.get(k) or ""
                if a:
                    acct_count[a] = acct_count.get(a, 0) + 1
        accts = sorted(visible_accounts(recs), key=lambda a: (-acct_count.get(a, 0), a))
        accts = [[a, acct_count.get(a, 0)] for a in accts]
        # 使用人全集（下拉 / 全部列表用）
        members = sorted({x.get("member", "") for x in recs if x.get("member")}
                         | set(CONFIG.get("members", [])))
        if DEFAULT_MEMBER and DEFAULT_MEMBER not in members:
            members = [DEFAULT_MEMBER] + members
        # 按交易类型分别统计最近使用；借贷/转账的账户按 account / account2 两个位置分开取
        member_recent = {t: [] for t in SEMANTIC_TYPES}
        acct_recent = {t: {"account": [], "account2": []} for t in SEMANTIC_TYPES}
        for _x in sorted(recs, key=lambda z: z.get("ts", ""), reverse=True):
            _t = effective_type(_x)
            _m = _x.get("member") or ""
            if _t in member_recent and _m and _m not in member_recent[_t]:
                member_recent[_t].append(_m)
            if _t in acct_recent:
                for _pos in ("account", "account2"):
                    _a = _x.get(_pos) or ""
                    if _a and _a not in acct_recent[_t][_pos]:
                        acct_recent[_t][_pos].append(_a)
        # 该类型没用过的按全集顺序补齐，保证「全部」里能选到所有项
        for _t in SEMANTIC_TYPES:
            for _m in members:
                if _m not in member_recent[_t]:
                    member_recent[_t].append(_m)
            for _pos in ("account", "account2"):
                for _a, _ in accts:
                    if _a not in acct_recent[_t][_pos]:
                        acct_recent[_t][_pos].append(_a)
        # 服务端预渲染各类型/各账户位置的前 30 个胶囊 HTML，JS 切换类型时直接替换；
        # 面板固定高、fitFixedPanel 按实际尺寸截断放不下的，末尾「全部」开完整弹窗，
        # 给足数量才不会像以前只给 7 个那样面板下半截全空（2026-12-23 用户截图指出）
        def _acct_chips_html(items, all_id):
            return ("".join(f'<button type="button" class="chip cat-cell" data-v="{esc(a)}">{acct_badge(a)}{esc(a)}</button>'
                            for a in items[:30])
                    + f'<button type="button" class="chip cat-cell" id="{all_id}">全部</button>')
        acct_chips_by_type = {}
        for _t in SEMANTIC_TYPES:
            acct_chips_by_type[_t] = {}
            for _pos in ("account", "account2"):
                _ys = [a for a in acct_recent[_t][_pos] if acct_group(a) == "应收应付"]
                _normal = [a for a in acct_recent[_t][_pos] if acct_group(a) != "应收应付"]
                acct_chips_by_type[_t][_pos] = {
                    "ys": _acct_chips_html(_ys, "ysAllBtn"),
                    "normal": _acct_chips_html(_normal, "acctAllBtn"),
                }
        # 最近账户一行：按类型+账户位置分开，近90天次数按新近加权（30天半衰期），
        # 最近常用的往前提；不足10个用该类型该位置全历史常用补，不混其他类型账户
        _vis_accts = {a for a, _ in accts}
        _today = datetime.now().date()
        _ra_score = {t: {"account": {}, "account2": {}} for t in SEMANTIC_TYPES}
        _ra_last = {t: {"account": {}, "account2": {}} for t in SEMANTIC_TYPES}
        _ra_cnt = {t: {"account": {}, "account2": {}} for t in SEMANTIC_TYPES}
        for x in recs:
            _t = effective_type(x)
            if _t not in _ra_score:
                continue
            _ts = x.get("ts") or ""
            try:
                _days = (_today - date.fromisoformat(_ts[:10])).days
            except ValueError:
                continue
            for _pos in ("account", "account2"):
                _a = x.get(_pos) or ""
                if not _a or _a not in _vis_accts:
                    continue
                _ra_cnt[_t][_pos][_a] = _ra_cnt[_t][_pos].get(_a, 0) + 1
                if _ts > _ra_last[_t][_pos].get(_a, ""):
                    _ra_last[_t][_pos][_a] = _ts
                if _days <= 90:
                    _ra_score[_t][_pos][_a] = (_ra_score[_t][_pos].get(_a, 0.0)
                                               + 0.5 ** (max(_days, 0) / 30.0))
        recent_acct_by_type = {}
        for _t in SEMANTIC_TYPES:
            recent_acct_by_type[_t] = {}
            for _pos in ("account", "account2"):
                _ranked = sorted(_ra_score[_t][_pos],
                                 key=lambda a: (_ra_score[_t][_pos][a],
                                                _ra_last[_t][_pos].get(a, "")),
                                 reverse=True)
                if len(_ranked) < 10:
                    _fill = sorted((a for a in _ra_cnt[_t][_pos] if a not in _ranked),
                                   key=lambda a: (_ra_cnt[_t][_pos][a],
                                                  _ra_last[_t][_pos].get(a, "")),
                                   reverse=True)
                    _ranked = (_ranked + _fill)[:10]
                recent_acct_by_type[_t][_pos] = "".join(
                    f'<button type="button" class="chip" data-v="{esc(a)}">{acct_badge(a)}{esc(a)}</button>'
                    for a in _ranked[:10])
        member_chips_by_type = {
            _t: ("".join(f'<button type="button" class="chip cat-cell" data-v="{esc(m)}">{esc(m)}</button>'
                         for m in member_recent[_t][:30])
                 + '<button type="button" class="chip cat-cell" id="memberAllBtn">全部</button>')
            for _t in SEMANTIC_TYPES
        }
        # 成员「全部」Sheet：列表按当前类型的最近使用排序，搜索过滤
        member_all_by_type = {
            _t: "".join(f'<button type="button" class="chip cat-cell" data-v="{esc(m)}">{esc(m)}</button>'
                        for m in member_recent[_t])
            for _t in SEMANTIC_TYPES
        }
        _defaults = {}
        for _t in SEMANTIC_TYPES:
            _recs = [x for x in recs if effective_type(x) == _t]
            _l = max(_recs, key=lambda x: x["ts"], default=None)
            if _l: _defaults[_t] = [_l.get("cat1",""), _l.get("cat2",""), _l.get("account",""), _l.get("account2","") or ""]
            # 最后一笔没填类别时，类别默认回退到最近一笔有类别的记录
            if _l and not _l.get("cat2"):
                _lc = max((x for x in _recs if x.get("cat2")), key=lambda x: x["ts"], default=None)
                if _lc:
                    _defaults[_t][0] = _lc.get("cat1", "")
                    _defaults[_t][1] = _lc.get("cat2", "")
        _remain_map = principal_remaining_map(recs)
        _principals_js = [[x["uuid"], (x.get("ts") or "")[:10], effective_type(x),
                           loan_counterparty(x), float(dec(x.get("amount") or 0)),
                           float(_remain_map.get(x["uuid"], dec(0)))]
                          for x in recs if effective_type(x) in ("借入", "借出")
                          and dec(x.get("amount") or 0) > 0]
        # 选择本金默认最近未还：新建、只还利息的 0 主记录、已有关联时自动选；
        # 编辑历史非零还款/收款不自动挂，避免改别的字段顺带改数据
        _principal_auto = bool(not r.get("uuid") or r.get("principal_of")
                               or is_zero_interest_main(r))
        cat_js = ('<script>var CATDEFAULTS=' + json.dumps(_defaults, ensure_ascii=False) + ';var YSACCTS=' + json.dumps(sorted(a for a, g in CONFIG.get('account_groups', {}).items() if g == '应收应付'), ensure_ascii=False) + ';var INCCATS=' + json.dumps(inc_cats, ensure_ascii=False) + ';var TRANCATS=' + json.dumps(tran_cats, ensure_ascii=False) + ';var LOANCATS=' + json.dumps(loan_cats, ensure_ascii=False) + ';var INCMAP=' + json.dumps(inc_map, ensure_ascii=False) + ';var TRANMAP=' + json.dumps(tran_map, ensure_ascii=False) + ';var CATMAP=' + json.dumps(cat_map, ensure_ascii=False) +
                  ';var ALLCATS2=' + json.dumps(cats2, ensure_ascii=False) +
                  ';var MERCHANTS=' + json.dumps(merchants, ensure_ascii=False) +
                  ';var ACCTS=' + json.dumps(accts, ensure_ascii=False) +
                  ';var ACCT_CHIPS_BY_TYPE=' + json.dumps(acct_chips_by_type, ensure_ascii=False) +
                  ';var RECENT_ACCT_BY_TYPE=' + json.dumps(recent_acct_by_type, ensure_ascii=False) +
                  ';var MEMBER_CHIPS_BY_TYPE=' + json.dumps(member_chips_by_type, ensure_ascii=False) +
                  ';var MEMBER_ALL_BY_TYPE=' + json.dumps(member_all_by_type, ensure_ascii=False) +
                  ';var ACCT_RECENT=' + json.dumps(acct_recent, ensure_ascii=False) +
                  ';var MEMBER_RECENT=' + json.dumps(member_recent, ensure_ascii=False) +
                  ';var PRINCIPALS=' + json.dumps(_principals_js, ensure_ascii=False) +
                  ';var PRINCIPAL_AUTO=' + ('1' if _principal_auto else '0') + ';' +
                  """
var c1=document.getElementById("cat1"),c2=document.getElementById("cat2"),dl=document.getElementById("cats2");
// 商家自动带入只跟上一笔类别绑定：同类别保留、换类别清空；用户手动填/选的商家不自动清。
// 编辑模式商家是原记录的，按手动处理；新增/复制/再记的预填商家记为自动带入。
var _merchAuto=null,_merchManual=false;
(function(){var mi=document.getElementById("merchant"),ts=document.getElementById("typeSel");
if("__FORM_MODE__"!=="edit"&&mi&&mi.value&&ts)_merchAuto={v:mi.value,t:ts.value,c1:c1.value,c2:c2.value};})();
function syncAutoMerchant(){if(!_merchAuto||_merchManual)return;
var mi=document.getElementById("merchant"),ts=document.getElementById("typeSel");if(!mi||!ts)return;
var same=(ts.value===_merchAuto.t&&c1.value===_merchAuto.c1&&c2.value===_merchAuto.c2);
if(same&&!mi.value)mi.value=_merchAuto.v;
else if(!same&&mi.value===_merchAuto.v)mi.value="";
else return;
if(window.syncFieldBtn)syncFieldBtn("商家",mi.value);
markChips(document.getElementById("merchantChips"),mi.value);}
window.syncAutoMerchant=syncAutoMerchant;
document.addEventListener("input",function(e){if(e.target&&e.target.id==="merchant")_merchManual=true;});
document.addEventListener("click",function(e){if(e.target&&e.target.closest&&e.target.closest("#merchantChips .chip,#merchAllList .chip"))_merchManual=true;},true);
function escHtml(v){return v.replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;");}
function fillCat2(list){dl.innerHTML=list.map(function(v){return "<option>"+escHtml(v)+"</option>";}).join("");}
function markChips(box,val){if(!box)return;var bs=box.querySelectorAll(".chip");for(var i=0;i<bs.length;i++){bs[i].classList.toggle("on",bs[i].getAttribute("data-v")===val);}}
function renderCat2Chips(){var list=CATMAP[c1.value]||ALLCATS2;var box=document.getElementById("cats2chips");if(!box)return;box.innerHTML=list.map(function(v){return "<button type='button' class='chip"+(v===c2.value?" on":"")+"' data-v='"+escHtml(v)+"'>"+escHtml(v)+"</button>";}).join("");}
function refreshCat2(clearInvalid){var list=CATMAP[c1.value]||ALLCATS2;fillCat2(list);if(clearInvalid&&c2.value&&list.indexOf(c2.value)===-1){c2.value="";}renderCat2Chips();}
c1.addEventListener("input",function(){refreshCat2(true);markChips(document.getElementById("cats1chips"),c1.value);});
c1.addEventListener("change",function(){refreshCat2(true);markChips(document.getElementById("cats1chips"),c1.value);});
var _c1chips=document.getElementById("cats1chips");if(_c1chips)_c1chips.addEventListener("click",function(ev){var t=ev.target;if(t.classList&&t.classList.contains("chip")){c1.value=t.getAttribute("data-v");markChips(this,c1.value);refreshCat2(true);}});
var _c2chips=document.getElementById("cats2chips");if(_c2chips)_c2chips.addEventListener("click",function(ev){var t=ev.target;if(t.classList&&t.classList.contains("chip")){c2.value=t.getAttribute("data-v");markChips(this,c2.value);}});
// 账户 chips：点哪个账户，就填到最后点过的账户输入框（默认填账户1）
var lastAcct=document.getElementById("account");
["account","account2"].forEach(function(id){var el=document.getElementById(id);if(el){el.addEventListener("focus",function(){if(lastAcct!==el){lastAcct=el;renderChipsForType();}});}});
var acctBox=document.getElementById("acctChips");
if(acctBox){acctBox.addEventListener("click",function(ev){var t=ev.target.closest?ev.target.closest(".chip"):ev.target;
if(t&&(t.id==="acctAllBtn"||t.id==="ysAllBtn")){filterAcctChips();var sh0=document.getElementById("acctSheet");if(sh0)sh0.style.display="block";return;}
if(t&&t.getAttribute("data-v")){lastAcct.value=t.getAttribute("data-v");syncFieldBtn(lastAcct.id==="account2"?"账户2":"账户",lastAcct.value);var sh=document.getElementById("acctSheet");if(sh)sh.style.display="none";markChips(acctBox,lastAcct.value);markChips(document.getElementById("recentAcctChips"),lastAcct.value);if(window.showCatPanel)showCatPanel();}});}
markChips(document.getElementById("cats1chips"),c1.value);
if(acctBox){markChips(acctBox,lastAcct.value);}
refreshCat2(false);
// 最近账户一行随当前类型+账户位置切换（服务端按近90天新近加权排好）
function renderRecentAcct(t,pos){
  var box=document.getElementById("recentAcctChips");if(!box)return;
  if(!t){t=document.getElementById("typeSel").value;
    pos=(t==="支出"||t==="收入")?"account":((lastAcct&&lastAcct.id==="account2")?"account2":"account");}
  var key=t+"/"+pos;
  if(box.dataset.raKey!==key){box.dataset.raKey=key;
    // 划到最后加「全部」（2026-12-28 用户要求）：打开全部账户弹窗
    box.innerHTML=(((RECENT_ACCT_BY_TYPE[t]||{})[pos])||"")
      +"<button type='button' class='chip' id='recentAcctAllBtn'>全部</button>";
    box.scrollLeft=0;}
  markChips(box,lastAcct?lastAcct.value:"");
}
window.renderRecentAcct=renderRecentAcct;
// 最近账户行桌面拖动滚动：按住左右拖（拖过不误选账户）、滚轮竖滚转横滚；
// 手机触摸本来就能滑，不受影响（2026-12-23 用户指出网页版只能选中文字拖）
(function(){
  var row=document.getElementById("recentAcctChips");if(!row)return;
  var down=false,startX=0,startL=0,moved=false;
  row.addEventListener("pointerdown",function(e){
    if(e.pointerType!=="mouse"||e.button>0)return;
    down=true;moved=false;startX=e.clientX;startL=row.scrollLeft;
  });
  document.addEventListener("pointermove",function(e){
    if(!down)return;
    var dx=e.clientX-startX;
    if(Math.abs(dx)>5){moved=true;row.classList.add("dragging");}
    if(moved)row.scrollLeft=startL-dx;
  });
  document.addEventListener("pointerup",function(){
    if(!down)return;down=false;row.classList.remove("dragging");
    if(moved){var sup=function(ev){ev.stopPropagation();ev.preventDefault();
      document.removeEventListener("click",sup,true);};
      document.addEventListener("click",sup,true);
      setTimeout(function(){document.removeEventListener("click",sup,true);},50);}
  });
  row.addEventListener("wheel",function(e){
    if(row.scrollWidth<=row.clientWidth)return;
    var d=Math.abs(e.deltaY)>Math.abs(e.deltaX)?e.deltaY:e.deltaX;
    if(d){row.scrollLeft+=d;e.preventDefault();}
  },{passive:false});
})();
// 保存键带金额（借鉴视频主按钮文案带具体金额，2026-12-24）：
// 输了金额显示「保存 · 支出 ¥35.00」，点之前再确认一次；编辑页保持「保存修改」
(function(){
  var btn=document.querySelector(".kb-save");
  var amt=document.querySelector('input[name="amount"]');
  if(!btn||!amt||btn.id==="editSaveBtn")return;
  var base=btn.textContent.trim();
  function upd(){
    var v=parseFloat(amt.value),t=document.getElementById("typeSel");
    btn.textContent=(v>0&&t)?base+" · "+t.value+" ¥"+v.toFixed(2):base;
  }
  document.addEventListener("input",upd);
  document.addEventListener("click",function(){setTimeout(upd,30);});
  upd();
})();
// 账户/使用人胶囊按「当前交易类型 + 当前账户位置」的最近使用重排
function renderChipsForType(){
  var t=document.getElementById("typeSel").value;
  var single=(t==="支出"||t==="收入");
  if(single){var a0=document.getElementById("account");if(a0)lastAcct=a0;}
  var pos=single?"account":((lastAcct&&lastAcct.id==="account2")?"account2":"account");
  var ad=(ACCT_CHIPS_BY_TYPE[t]||{})[pos]||ACCT_CHIPS_BY_TYPE["支出"][pos];
  var yc=document.getElementById("ysChips"),nc=document.getElementById("normalChips");
  if(yc&&ad)yc.innerHTML=ad.ys;
  if(nc&&ad)nc.innerHTML=ad.normal;
  var mb=document.getElementById("memberChips"),md=MEMBER_CHIPS_BY_TYPE[t]||MEMBER_CHIPS_BY_TYPE["支出"];
  if(mb&&md)mb.innerHTML=md;
  var ml=document.getElementById("memberAllList"),ma=MEMBER_ALL_BY_TYPE[t]||MEMBER_ALL_BY_TYPE["支出"];
  if(ml&&ma)ml.innerHTML=ma;
  renderRecentAcct(t,pos);
  if(window.filterAcctChips)filterAcctChips();
}
function filterAcctChips(){var _t=document.getElementById("typeSel").value;var _isYS=(_t==="借入"||_t==="收款")?1:((_t==="借出"||_t==="还款")?2:0);var _target=(lastAcct&&lastAcct.id==="account2")?2:1;var _showYS=_isYS&&_target===_isYS;var yc=document.getElementById("ysChips"),nc=document.getElementById("normalChips");if(yc)yc.style.display=_showYS?"flex":"none";if(nc)nc.style.display=_showYS?"none":"flex";var t=document.getElementById("typeSel").value;var isYS=(t==="借入"||t==="收款")?1:((t==="借出"||t==="还款")?2:0);var target=(lastAcct&&lastAcct.id==="account2")?2:1;document.querySelectorAll("#acctChips .chip[data-v],#acctAllList .chip[data-v]").forEach(function(b){var v=b.getAttribute("data-v");var show=true;if(isYS&&target===isYS)show=YSACCTS.indexOf(v)!==-1;if(isYS&&target!==isYS)show=YSACCTS.indexOf(v)===-1;b.style.display=show?"":"none";});if(window.fitAcctChips)fitAcctChips();}
// 手机模式：账户快捷胶囊某行右边空白超过行宽30%时，缩小该行和下一个胶囊的字号/内边距/徽标，把下一个塞进同一行；字号保底11px，缩太多（比例<0.78）就不塞，尾号不截断
function fitAcctChips(){
  [document.getElementById("ysChips"),document.getElementById("normalChips")].forEach(function(box){
    if(!box)return;
    var chips=Array.prototype.slice.call(box.querySelectorAll(".chip"));
    chips.forEach(function(c){c.style.fontSize="";c.style.paddingLeft="";c.style.paddingRight="";var bd=c.querySelector(".abadge");if(bd){bd.style.width="";bd.style.height="";bd.style.fontSize="";bd.style.marginRight="";}});
    if(window.innerWidth>599||box.style.display==="none")return;
    var W=box.clientWidth;if(!W)return;
    var gap=9;
    for(var iter=0;iter<8;iter++){
      var vis=chips.filter(function(c){return c.style.display!=="none"&&c.offsetWidth>0;});
      if(vis.length<2)break;
      var rows=[],cur=null,top=null;
      vis.forEach(function(c){if(top===null||Math.abs(c.offsetTop-top)>4){cur=[];rows.push(cur);top=c.offsetTop;}cur.push(c);});
      var did=false;
      for(var r=0;r<rows.length-1;r++){
        var row=rows[r],next=rows[r+1][0];
        var rowW=row.reduce(function(sum,c){return sum+c.offsetWidth;},0)+gap*(row.length-1);
        if((W-rowW)/W<=0.30)continue;
        var scale=W/(rowW+gap+next.offsetWidth);
        if(scale<0.78)continue;
        var targets=row.concat([next]);
        if(targets.every(function(c){return parseFloat(getComputedStyle(c).fontSize)<=11.1;}))continue;
        targets.forEach(function(c){
          var fs=parseFloat(getComputedStyle(c).fontSize);
          c.style.fontSize=(Math.max(11,Math.floor(fs*scale*0.99*10)/10))+"px";
          var pl=parseFloat(getComputedStyle(c).paddingLeft);
          var npl=Math.max(7,Math.floor(pl*scale));
          c.style.paddingLeft=npl+"px";c.style.paddingRight=npl+"px";
          var bd=c.querySelector(".abadge");
          if(bd){var nb=Math.max(16,Math.floor(parseFloat(getComputedStyle(bd).width)*scale));bd.style.width=nb+"px";bd.style.height=nb+"px";bd.style.fontSize=Math.max(9,Math.floor(11.5*scale))+"px";bd.style.marginRight="5px";}
        });
        did=true;break;
      }
      if(!did)break;
    }
  });
}
window.fitAcctChips=fitAcctChips;
var _fitTimer=null;window.addEventListener("resize",function(){clearTimeout(_fitTimer);_fitTimer=setTimeout(fitAcctChips,120);});
// 中间胶囊面板固定大小：按面板实际宽高只显示放得下的胶囊，
// 放不下的隐藏，末尾「全部」保留打开完整弹窗；尺寸变化重算
function fitFixedPanel(){
  var dock=document.getElementById("numKb");if(!dock)return;
  ["fieldCat","fieldAcct","fieldMore","fieldAttach"].forEach(function(id){
    var p=document.getElementById(id);if(!p)return;
    p.classList.add("fixed-panel");
    if(p.style.display==="none")return;
    var rect=p.getBoundingClientRect();if(!rect.width)return;
    var limit;
    if(window.innerWidth>=1000){
      // 桌面：面板高随内容、上限 320。成员只有 8 个、报销 3 个这类面板
      // 固定 320 下半截全空（2026-12-23 用户截图）；分类/账户/商家内容多，
      // 仍截到 320 铺满。手机/平板一屏固定，高度照旧算满剩余空间
      p.style.height="auto";
      if(p.offsetHeight>320)p.style.height="320px";
      limit=p.getBoundingClientRect().top+320-12;
    }else{
      var h=Math.max(100,dock.getBoundingClientRect().top-rect.top-10);
      p.style.height=h+"px";
      limit=p.getBoundingClientRect().bottom-12;
    }
    if(id==="fieldCat"){var _rm=document.getElementById("recentAcctWrap");
      if(_rm&&_rm.style.display!=="none")limit-=_rm.offsetHeight+8;}
    p.querySelectorAll(".chips").forEach(function(box){
      if(box.closest&&box.closest(".sheet"))return;
      if(!box.clientWidth||box.style.display==="none")return;
      var chips=Array.prototype.slice.call(box.querySelectorAll(":scope > .chip"));
      chips.forEach(function(c){if(c.dataset.fitHidden){c.style.display="";delete c.dataset.fitHidden;}});
      var allBtn=null;
      chips.forEach(function(c){if(c.textContent.trim()==="全部")allBtn=c;});
      var hidden=0;
      chips.forEach(function(c){
        if(c===allBtn||c.style.display==="none")return;
        if(c.getBoundingClientRect().bottom>limit){c.style.display="none";c.dataset.fitHidden="1";hidden++;}
      });
      if(hidden&&!allBtn){
        allBtn=document.createElement("button");
        allBtn.type="button";allBtn.className="chip cat-cell fit-all-btn";allBtn.textContent="全部";
        allBtn.addEventListener("click",function(){
          var open=p.style.overflowY==="auto";
          p.style.overflowY=open?"hidden":"auto";
          allBtn.textContent=open?"全部":"收起";
        });
        box.appendChild(allBtn);chips.push(allBtn);
      }
      if(allBtn&&allBtn.textContent.trim()==="全部"){
        var guard=0;
        while(allBtn.getBoundingClientRect().bottom>limit&&guard++<80){
          var vis=chips.filter(function(c){return c!==allBtn&&c.style.display!=="none";});
          if(!vis.length)break;
          var last=vis[vis.length-1];
          last.style.display="none";last.dataset.fitHidden="1";
        }
      }
    });
  });
}
window.fitFixedPanel=fitFixedPanel;
// 切回分类面板（中间区默认常驻）：选完账户/成员/商家/标签/报销、关日期弹层后调用，
// 避免中间区停在半空面板或全藏空白（2026-12-21 bug：选完日期中间空白）
function showCatPanel(){
  ["fieldAcct","fieldMore","fieldAttach"].forEach(function(id){
    var el=document.getElementById(id);if(el)el.style.display="none";});
  var fc=document.getElementById("fieldCat");if(fc)fc.style.display="";
  scheduleFitPanel();
}
window.showCatPanel=showCatPanel;
var _fpTimer=null;
function scheduleFitPanel(){clearTimeout(_fpTimer);_fpTimer=setTimeout(fitFixedPanel,60);}
window.addEventListener("resize",scheduleFitPanel);
window.addEventListener("orientationchange",scheduleFitPanel);
document.addEventListener("click",function(e){
  if(e.target.closest&&e.target.closest(".field-tab,.type-tab,#catPickBtn,#interestModeBtn"))scheduleFitPanel();
},true);
document.addEventListener("focusin",scheduleFitPanel);
document.addEventListener("focusout",scheduleFitPanel);
fitFixedPanel();setTimeout(fitFixedPanel,400);
document.querySelectorAll(".field-tab").forEach(function(b){b.addEventListener("click",function(){setTimeout(renderChipsForType,50);});});
// 日期选择：一层自定义月历弹层（选日+时分步进+快捷），不再叠系统日期选择器
var tsSheet=document.createElement("div");tsSheet.id="tsSheet";tsSheet.className="sheet";tsSheet.style.display="none";tsSheet.style.zIndex="120";
tsSheet.innerHTML='<div class="sheet-box ts-box" style="max-width:420px"><div class="sheet-head"><b>选择日期时间</b></div>'
+'<div class="ts-scroll">'
+'<div style="display:flex;align-items:center;justify-content:space-between;margin:2px 0">'
+'<button type="button" id="tsPrev" class="chip" style="min-width:42px">‹</button>'
+'<b id="tsTitle" style="font-size:15.5px"></b>'
+'<button type="button" id="tsNext" class="chip" style="min-width:42px">›</button></div>'
+'<div style="display:grid;grid-template-columns:repeat(7,1fr);text-align:center;color:var(--muted);font-size:11.5px;margin-bottom:1px">'
+'<span>日</span><span>一</span><span>二</span><span>三</span><span>四</span><span>五</span><span>六</span></div>'
+'<div id="tsGrid" style="display:grid;grid-template-columns:repeat(7,1fr);gap:1px;text-align:center"></div>'
+'<div style="display:flex;gap:6px;margin:8px 0 2px">'
+'<button type="button" class="chip ts-quick" data-q="0">今天</button>'
+'<button type="button" class="chip ts-quick" data-q="-1">昨天</button>'
+'<button type="button" class="chip ts-quick" data-q="-2">前天</button>'
+'<button type="button" class="chip" id="tsNow">现在</button></div>'
+'<div class="ts-wheels">'
+'<div class="ts-wheel-wrap"><div class="ts-wheel-band"></div><div class="ts-wheel" id="tsHourWheel"><div class="ts-wheel-list"></div></div></div><span class="muted">时</span>'
+'<span style="font-size:18px;font-weight:700">:</span>'
+'<div class="ts-wheel-wrap"><div class="ts-wheel-band"></div><div class="ts-wheel" id="tsMinWheel"><div class="ts-wheel-list"></div></div></div><span class="muted">分</span>'
+'</div>'
+'<div style="display:flex;gap:6px;justify-content:center;margin-bottom:2px">'
+'<button type="button" class="chip ts-minq" data-m="0">00分</button>'
+'<button type="button" class="chip ts-minq" data-m="15">15分</button>'
+'<button type="button" class="chip ts-minq" data-m="30">30分</button>'
+'<button type="button" class="chip ts-minq" data-m="45">45分</button></div>'
+'</div>'
+'<div class="ts-foot">'
+'<button type="button" id="tsCancel" class="btn btn-ghost" style="flex:1">取消</button>'
+'<button type="button" id="tsOk" class="btn" style="flex:1.4;background:var(--primary);color:#fff;border-color:var(--primary)">确定</button>'
+'</div></div>';
document.body.appendChild(tsSheet);
var _ts={vy:0,vm:0,sy:0,sm:0,sd:0,h:12,mi:0};
function _pad(n){return (n<10?"0":"")+n;}
// 时分滚轮：填充、吸附居中、滚动停稳回写 _ts，点行直选，桌面可拖
function _wheelFill(id,count){
  var list=document.querySelector("#"+id+" .ts-wheel-list"),html="";
  for(var i=0;i<count;i++)html+='<div class="ts-wheel-item" data-v="'+i+'">'+_pad(i)+'</div>';
  list.innerHTML=html;
}
_wheelFill("tsHourWheel",24);_wheelFill("tsMinWheel",60);
function _wheelItemH(el){var it=el.querySelector(".ts-wheel-item");return it?it.offsetHeight:32;}
function _wheelNearest(el){var max=el.querySelectorAll(".ts-wheel-item").length-1;
  return Math.max(0,Math.min(max,Math.round(el.scrollTop/_wheelItemH(el))));}
function _wheelMark(el,val){el.querySelectorAll(".ts-wheel-item").forEach(function(it){
  it.classList.toggle("on",+it.dataset.v===val);});}
function _wheelTo(el,val,smooth){_wheelMark(el,val);
  el.scrollTo({top:val*_wheelItemH(el),behavior:smooth?"smooth":"auto"});}
function _syncWheels(smooth){
  var hw=document.getElementById("tsHourWheel"),mw=document.getElementById("tsMinWheel");
  if(_wheelNearest(hw)!==_ts.h)_wheelTo(hw,_ts.h,smooth);else _wheelMark(hw,_ts.h);
  if(_wheelNearest(mw)!==_ts.mi)_wheelTo(mw,_ts.mi,smooth);else _wheelMark(mw,_ts.mi);
}
function _wheelBind(id,key){
  var el=document.getElementById(id),timer=null,drag=null;
  el.addEventListener("scroll",function(){
    _wheelMark(el,_wheelNearest(el));
    clearTimeout(timer);
    timer=setTimeout(function(){_ts[key]=_wheelNearest(el);_wheelMark(el,_ts[key]);},90);
  },{passive:true});
  el.addEventListener("click",function(e){
    var it=e.target.closest(".ts-wheel-item");
    if(!it||el._dragMovedAt&&Date.now()-el._dragMovedAt<200)return;
    _ts[key]=+it.dataset.v;_wheelTo(el,_ts[key],true);
  });
  el.addEventListener("pointerdown",function(e){
    if(e.pointerType!=="mouse")return;
    drag={y:e.clientY,top:el.scrollTop,moved:false};
    el.style.scrollSnapType="none";el.setPointerCapture(e.pointerId);
  });
  el.addEventListener("pointermove",function(e){
    if(!drag)return;
    var dy=e.clientY-drag.y;
    if(Math.abs(dy)>3)drag.moved=true;
    el.scrollTop=drag.top-dy;
  });
  function _dragEnd(){
    if(!drag)return;
    var wasMoved=drag.moved;drag=null;
    el.style.scrollSnapType="";
    if(wasMoved){el._dragMovedAt=Date.now();
      _ts[key]=_wheelNearest(el);_wheelTo(el,_ts[key],true);}
  }
  el.addEventListener("pointerup",_dragEnd);
  el.addEventListener("pointercancel",_dragEnd);
}
_wheelBind("tsHourWheel","h");_wheelBind("tsMinWheel","mi");
function _tsRender(){
  document.getElementById("tsTitle").textContent=_ts.vy+"年"+_ts.vm+"月";
  _syncWheels(true);
  var first=new Date(_ts.vy,_ts.vm-1,1),startDow=first.getDay();
  var days=new Date(_ts.vy,_ts.vm,0).getDate(),prevDays=new Date(_ts.vy,_ts.vm-1,0).getDate();
  var today=new Date(),html="";
  for(var i=0;i<42;i++){
    var d=i-startDow+1,y=_ts.vy,m=_ts.vm,dim=false;
    if(d<1){d=prevDays+d;m--;dim=true;if(m<1){m=12;y--;}}
    else if(d>days){d=d-days;m++;dim=true;if(m>12){m=1;y++;}}
    var sel=(y===_ts.sy&&m===_ts.sm&&d===_ts.sd);
    var isToday=(y===today.getFullYear()&&m===today.getMonth()+1&&d===today.getDate());
    html+='<button type="button" class="ts-day" data-y="'+y+'" data-m="'+m+'" data-d="'+d+'" style="border:none;cursor:pointer;'
      +'border-radius:50%;'
      +(sel?'background:var(--primary);color:#fff;font-weight:700;':'background:transparent;color:'+(dim?'var(--muted)':'var(--ink)')+';')
      +(isToday&&!sel?'box-shadow:inset 0 0 0 1.5px var(--primary);':'')
      +'">'+d+'</button>';
  }
  document.getElementById("tsGrid").innerHTML=html;
}
document.getElementById("tsGrid").addEventListener("click",function(e){
  var b=e.target.closest(".ts-day");if(!b)return;
  _ts.sy=+b.dataset.y;_ts.sm=+b.dataset.m;_ts.sd=+b.dataset.d;
  _ts.vy=_ts.sy;_ts.vm=_ts.sm;_tsRender();
});
document.getElementById("tsPrev").addEventListener("click",function(){_ts.vm--;if(_ts.vm<1){_ts.vm=12;_ts.vy--;} _tsRender();});
document.getElementById("tsNext").addEventListener("click",function(){_ts.vm++;if(_ts.vm>12){_ts.vm=1;_ts.vy++;} _tsRender();});
tsSheet.querySelectorAll(".ts-quick").forEach(function(b){b.addEventListener("click",function(){
  var d=new Date();d.setDate(d.getDate()+(+b.dataset.q));
  _ts.sy=d.getFullYear();_ts.sm=d.getMonth()+1;_ts.sd=d.getDate();_ts.vy=_ts.sy;_ts.vm=_ts.sm;_tsRender();
});});
document.getElementById("tsNow").addEventListener("click",function(){
  var d=new Date();_ts.sy=d.getFullYear();_ts.sm=d.getMonth()+1;_ts.sd=d.getDate();
  _ts.vy=_ts.sy;_ts.vm=_ts.sm;_ts.h=d.getHours();_ts.mi=d.getMinutes();_tsRender();
});
tsSheet.querySelectorAll(".ts-minq").forEach(function(b){b.addEventListener("click",function(){_ts.mi=+b.dataset.m;_tsRender();});});
var db=document.querySelector(".field-tab[data-f=日期]");
if(db)db.addEventListener("click",function(){
  var ti=document.getElementById("tsInput"),v=(ti&&ti.value||"").replace("T"," ");
  var mt=v.match(/(\d{4})-(\d{2})-(\d{2})[ ](\d{2}):(\d{2})/),now=new Date();
  if(mt){_ts.sy=+mt[1];_ts.sm=+mt[2];_ts.sd=+mt[3];_ts.h=+mt[4];_ts.mi=+mt[5];}
  else{_ts.sy=now.getFullYear();_ts.sm=now.getMonth()+1;_ts.sd=now.getDate();_ts.h=now.getHours();_ts.mi=now.getMinutes();}
  _ts.vy=_ts.sy;_ts.vm=_ts.sm;tsSheet.style.display="block";
  _tsRender();_syncWheels(false);
  requestAnimationFrame(function(){_syncWheels(false);});
});
tsSheet.addEventListener("click",function(e){if(e.target===tsSheet){tsSheet.style.display="none";showCatPanel();}});
document.getElementById("tsCancel").addEventListener("click",function(){tsSheet.style.display="none";showCatPanel();});
document.getElementById("tsOk").addEventListener("click",function(){
  _ts.h=_wheelNearest(document.getElementById("tsHourWheel"));
  _ts.mi=_wheelNearest(document.getElementById("tsMinWheel"));
  var d=_ts.sy+"-"+_pad(_ts.sm)+"-"+_pad(_ts.sd),hm=_pad(_ts.h)+":"+_pad(_ts.mi);
  var ti=document.getElementById("tsInput");
  if(ti){ti.value=d+"T"+hm;ti.dispatchEvent(new Event("change",{bubbles:true}));ti.dispatchEvent(new Event("input",{bubbles:true}));}
  var _sel=new Date(_ts.sy,_ts.sm-1,_ts.sd,_ts.h,_ts.mi);syncFieldBtn("日期",Math.abs(Date.now()-_sel.getTime())<60000?"现在":(_ts.sm+"/"+_ts.sd+" "+hm));
  tsSheet.style.display="none";showCatPanel();
});
var msh=document.getElementById("merchSheet");if(msh)msh.addEventListener("click",function(e){if(e.target===msh)msh.style.display="none";});
var mal=document.getElementById("merchAllList");if(mal)mal.addEventListener("click",function(e){var t=e.target;if(t.getAttribute&&t.getAttribute("data-v")){var mi=document.getElementById("merchant");mi.value=t.getAttribute("data-v");syncFieldBtn("商家",mi.value);document.getElementById("merchSheet").style.display="none";showCatPanel();}});
var mab=document.getElementById("merchAllBtn");if(mab)mab.addEventListener("click",function(){document.getElementById("merchSheet").style.display="block";});
var msc=document.getElementById("merchSheetClose");if(msc)msc.addEventListener("click",function(){document.getElementById("merchSheet").style.display="none";});
var ms=document.getElementById("merchSearch");if(ms)ms.addEventListener("input",function(){document.querySelectorAll("#merchAllList .chip").forEach(function(b){b.style.display=(b.textContent.indexOf(ms.value)!==-1)?"":"none";});});
var mc=document.getElementById("memberChips");if(mc)mc.addEventListener("click",function(e){var t=e.target;
if(t&&t.id==="memberAllBtn"){var sh=document.getElementById("memberSheet");if(sh)sh.style.display="block";return;}
if(t&&t.getAttribute&&t.getAttribute("data-v")){var sel=document.querySelector("select[name=member]");if(sel){sel.value=t.getAttribute("data-v");syncFieldBtn("成员",sel.value);markChips(mc,sel.value);}var sh2=document.getElementById("memberSheet");if(sh2)sh2.style.display="none";showCatPanel();}});
var mball=document.getElementById("memberAllList");if(mball)mball.addEventListener("click",function(e){var t=e.target;if(t&&t.getAttribute&&t.getAttribute("data-v")){var sel=document.querySelector("select[name=member]");if(sel){sel.value=t.getAttribute("data-v");syncFieldBtn("成员",sel.value);markChips(document.getElementById("memberChips"),sel.value);}var sh=document.getElementById("memberSheet");if(sh)sh.style.display="none";showCatPanel();}});
var msc2=document.getElementById("memberSheetClose");if(msc2)msc2.addEventListener("click",function(){var sh=document.getElementById("memberSheet");if(sh)sh.style.display="none";});
var msh2=document.getElementById("memberSheet");if(msh2)msh2.addEventListener("click",function(e){if(e.target===msh2)msh2.style.display="none";});
var mbs=document.getElementById("memberSearch");if(mbs)mbs.addEventListener("input",function(){document.querySelectorAll("#memberAllList .chip").forEach(function(b){b.style.display=(b.textContent.indexOf(mbs.value)!==-1)?"":"none";});});
function syncFieldBtn(f,val){var b=document.querySelector(".field-tab[data-f="+f+"]");if(b){b.textContent=val||f;b.classList.toggle("on",!!val);}}
var _mer=document.getElementById("merchant");if(_mer)_mer.addEventListener("input",function(){syncFieldBtn("商家",_mer.value);});
var _mem=document.querySelector("select[name=member]");if(_mem)_mem.addEventListener("change",function(){syncFieldBtn("成员",_mem.value);});
var _tag=document.getElementById("tags");if(_tag)_tag.addEventListener("input",function(){syncFieldBtn("标签",_tag.value);});
var _attach=document.querySelector('input[name=attach]');if(_attach)_attach.addEventListener('change',function(){var n=_attach.files&&_attach.files.length||0;syncFieldBtn("附件",n?("附件 "+n):"");var _sl=document.getElementById("attachSelList");if(_sl){if(n){var _names=[];for(var i=0;i<n;i++)_names.push(_attach.files[i].name);_sl.textContent="已选 "+n+" 个："+_names.join("、");}else{_sl.textContent="图片或 PDF，可多选";}}});
document.querySelectorAll(".field-tab").forEach(function(b){b.addEventListener("click",function(){var f=b.getAttribute("data-f");document.getElementById("fieldCat").style.display=(["账户","账户2","成员","商家","标签","报销","附件"].indexOf(f)===-1)?"":"none";document.getElementById("fieldAcct").style.display=(f==="账户"||f==="账户2")?"":"none";var _fa=document.getElementById("fieldAttach");if(_fa)_fa.style.display=(f==="附件")?"":"none";if(f==="账户2")lastAcct=document.getElementById("account2");if(f==="账户")lastAcct=document.getElementById("account");document.getElementById("fieldMore").style.display=(["成员","商家","标签","报销"].indexOf(f)!==-1)?"":"none";
["fieldMember","fieldMerchant","merchantChipsWrap","tagsChipsWrap","fieldReimburse"].forEach(function(id){var el=document.getElementById(id);if(el)el.style.display="none";});
if(f==="成员")document.getElementById("fieldMember").style.display="";
if(f==="商家"){document.getElementById("fieldMerchant").style.display="";document.getElementById("merchantChipsWrap").style.display="";}
if(f==="标签"){document.getElementById("tagsChipsWrap").style.display="";}
if(f==="报销")document.getElementById("fieldReimburse").style.display="";});});
var rbc=document.getElementById("reimburseChips");
if(rbc)rbc.addEventListener("click",function(e){var t=e.target.closest?e.target.closest(".chip"):e.target;
if(!t||!t.getAttribute("data-v"))return;var v=t.getAttribute("data-v");
document.querySelector("select[name=reimburse]").value=v;
rbc.querySelectorAll(".chip").forEach(function(b){b.classList.toggle("on",b===t);});
var rb=document.querySelector(".field-tab[data-f=报销]");
if(rb){rb.textContent=t.textContent;rb.classList.toggle("on",v!=="0");}showCatPanel();});
var ase=document.getElementById("acctSearch");if(ase)ase.addEventListener("input",function(){document.querySelectorAll("#acctAllList .chip").forEach(function(b){var v=b.getAttribute("data-v")||"";b.style.display=(v.indexOf(ase.value)!==-1)?"":"none";});});
var asc=document.getElementById("acctSheetClose");if(asc)asc.addEventListener("click",function(){document.getElementById("acctSheet").style.display="none";});
var asheet=document.getElementById("acctSheet");if(asheet)asheet.addEventListener("click",function(e){if(e.target===asheet)asheet.style.display="none";});
document.querySelectorAll("input,textarea,select").forEach(function(el){el.addEventListener("focus",function(){setTimeout(function(){var _r=el.getBoundingClientRect();if(_r.top<0||_r.bottom>window.innerHeight)el.scrollIntoView({block:"center",behavior:"smooth"});},300);});});
        // 提交防丢：新增支出/收入若类别为空（误触保存条或没点中胶囊），自动回填该类型默认类别，避免静默丢类别
(function(){function _guard(_f){if(!_f)return;_f.addEventListener("submit",function(){if(window._defaultsCleared)return;var _t=document.getElementById("typeSel").value;var _c2=document.getElementById("cat2");if(!_c2.value){var _d=CATDEFAULTS[_t]||[];if(["借入","借出","还款","收款"].indexOf(_t)!==-1){document.getElementById("cat1").value=_t;_c2.value=_t;}else if(_t==="转账"){if(_d[1]&&(TRANCATS||[]).indexOf(_d[1])!==-1){document.getElementById("cat1").value=_d[0]||"";_c2.value=_d[1];}else{document.getElementById("cat1").value="转账";_c2.value=(TRANCATS&&TRANCATS[0])||"转账";}}else if(_d[1]){document.getElementById("cat1").value=_d[0]||"";_c2.value=_d[1];}}});}_guard(document.getElementById("addForm"));_guard(document.getElementById("editForm"));})();
        // 清空默认：把预填的类别、账户、成员、商家、标签、备注、利息都清空（金额也清空）
document.addEventListener("click",function(e){if(!e.target||e.target.id!=="clearDefaultsBtn")return;
window._defaultsCleared=true;_merchManual=true;CATDEFAULTS={};if(typeof catByType!=="undefined")catByType={};
var _amt=document.querySelector("input[name=amount]");if(_amt)_amt.value="";
["cat1","cat2","account","account2","merchant","tags"].forEach(function(id){var el=document.getElementById(id);if(el)el.value="";});
var _ms=document.querySelector("select[name=member]");if(_ms)_ms.value="";
var _rs=document.querySelector("select[name=reimburse]");if(_rs)_rs.value="0";
var _note=document.querySelector("input[name=note]");if(_note)_note.value="";
var _int=document.getElementById("interestIncluded");if(_int)_int.value="0";
var _imb=document.getElementById("interestModeBtn");if(_imb)_imb.textContent="利息";
var _iw=document.getElementById("interestWrap");if(_iw){var _inp=_iw.querySelector("input[name=interest]");if(_inp){_inp.value="";_inp.style.display="none";}}var _ps=document.getElementById("principalSel");if(_ps)_ps.value="";
if(typeof _intShown!=="undefined")_intShown=false;
var _pb=document.getElementById("catPickBtn");if(_pb){_pb.textContent="选择类别";_pb.classList.remove("on");}
["账户","账户2","成员","商家","标签"].forEach(function(f){syncFieldBtn(f,"");});
var _rb=document.querySelector(".field-tab[data-f=报销]");if(_rb){_rb.textContent="非报销";_rb.classList.remove("on");}
document.querySelectorAll(".cat-cell[data-c2],#acctChips .chip,#memberChips .chip,#merchantChips .chip,#tagsChips .chip").forEach(function(b){b.classList.remove("on");});
var _rbc=document.getElementById("reimburseChips");if(_rbc)_rbc.querySelectorAll(".chip").forEach(function(b){b.classList.toggle("on",b.getAttribute("data-v")==="0");});
if(window.renderChipsForType)renderChipsForType();});
var imb=document.getElementById("interestModeBtn");var _intInp=document.querySelector("input[name=interest]");var _intShown=!!(_intInp&&_intInp.value);if(imb)imb.addEventListener("click",function(){var w=document.getElementById("interestWrap");var inp=w.querySelector("input[name=interest]");if(window.bkEvalInput){bkEvalInput(document.querySelector("input[name=amount]"));bkEvalInput(inp);}if(!_intShown){_intShown=true;inp.style.display="";imb.textContent="金额不含利息";return;}var h=document.getElementById("interestIncluded");h.value=(h.value==="1")?"0":"1";imb.textContent=(h.value==="1")?"金额含利息":"金额不含利息";var _amtInp=document.querySelector("input[name=amount]");var _iv=parseFloat(inp.value);if(_amtInp&&isFinite(_iv)&&_iv!==0){var _av=parseFloat(_amtInp.value);if(!isFinite(_av))_av=0;_av+=(h.value==="1")?_iv:-_iv;_amtInp.value=String(Math.round(_av*100)/100);}});
var _pb=document.getElementById("catPickBtn");if(_pb&&document.getElementById("cat2").value)_pb.textContent=document.getElementById("cat2").value;
var sheet=document.createElement("div");sheet.id="catSheet";sheet.style.cssText="display:none;position:fixed;inset:0;background:rgba(0,0,0,.4);z-index:100";
sheet.innerHTML="<div style='position:absolute;left:0;right:0;bottom:0;max-height:75vh;background:var(--card,#fff);border-radius:16px 16px 0 0;padding:12px;overflow:auto'>"
+"<div class='sheet-head'><b>选择类别</b><input id='catSearch' placeholder='搜索'><a class='btn' href='/settings/cats'>管理</a></div>"
+"<div id='catTree'></div></div>";
document.body.appendChild(sheet);
var _catGrp="";
// 分类胶囊淡彩分色：常见大类固定色，其余按名字哈希落 8 色之一，同大类同色
var CAT_COLOR={"餐饮":0,"食品":0,"交通":1,"行车":1,"购物":2,"居住":3,"住房":3,"家居":3,"娱乐":4,"休闲":4,"医疗":5,"健康":5,"教育":6,"学习":6,"人情":7,"社交":7,"金融":7,"投资":7,"收入":3,"工资":3,"转账":1,"借入":4,"借出":4,"还款":6,"收款":6};
function catColorClass(k){if(!k)return "";var n=CAT_COLOR[k];if(n===undefined){n=0;for(var i=0;i<k.length;i++)n=(n*31+k.charCodeAt(i))%8;}return "cc"+n;}
function paintCatChips(root){(root||document).querySelectorAll(".chip[data-c1],.cat-cell[data-c1]").forEach(function(el){var cc=catColorClass(el.getAttribute("data-c1"));if(cc)el.classList.add(cc);});}
paintCatChips(document);
function renderTree(q){var t=document.getElementById("typeSel").value;var box=document.getElementById("catTree");var html="";
var curC1=document.getElementById("cat1").value,curC2=document.getElementById("cat2").value;
function chipHTML(k,c){var on=(k===curC1&&c===curC2)?" on":"";return "<button type='button' class='chip cat-sheet-chip "+catColorClass(k)+on+"' data-c1='"+escHtml(k||"")+"' data-c2='"+escHtml(c)+"'>"+escHtml(c||k)+"</button>";}
var groups={};
if(t==="支出")groups=CATMAP;
else if(t==="收入")groups=INCMAP;
else if(t==="转账"){groups={};groups["转账"]=TRANMAP["转账"]||TRANCATS;}
else{["借入","借出","还款","收款"].forEach(function(k){groups[k]=TRANMAP[k]||[k];});}
var keys=Object.keys(groups);
if(keys.indexOf(_catGrp)===-1)_catGrp=(keys.indexOf(curC1)!==-1)?curC1:keys[0];
var cols=Math.min(keys.length,6);
html+="<div class='cat-top-grid' style='grid-template-columns:repeat("+cols+",1fr)'>"+keys.map(function(k){return "<button type='button' class='cat-grp-tab"+(k===_catGrp&&!q?" on":"")+"' data-grp='"+escHtml(k)+"'>"+escHtml(k)+"</button>";}).join("")+"</div>";
if(q){var hits=[];keys.forEach(function(k){(groups[k]||[]).forEach(function(c){if(c.indexOf(q)!==-1||k.indexOf(q)!==-1)hits.push([k,c]);});});
html+="<div class='cat-sub-title'>搜索结果</div><div class='chips cat-sub-box'>"+(hits.length?hits.map(function(h){return chipHTML(h[0],h[1]);}).join(""):"<span class='muted'>没有匹配类别</span>")+"</div>";}
else{html+="<div class='cat-sub-title'>"+escHtml(_catGrp)+"小类</div><div class='chips cat-sub-box'>"+(groups[_catGrp]||[]).map(function(c){return chipHTML(_catGrp,c);}).join("")+"</div>";}
box.innerHTML=html;
box.querySelectorAll(".cat-grp-tab").forEach(function(el){el.addEventListener("click",function(){_catGrp=el.getAttribute("data-grp");var si=document.getElementById("catSearch");if(si)si.value="";renderTree("");});});
box.querySelectorAll("[data-c2]").forEach(function(el){el.addEventListener("click",function(){var _c1=el.getAttribute("data-c1"),_c2=el.getAttribute("data-c2");
if(["借入","借出","还款","收款"].indexOf(_c1)!==-1)setType(_c1);
document.getElementById("cat1").value=_c1;document.getElementById("cat2").value=_c2;document.getElementById("catPickBtn").textContent=catBtnLabel(_c1,_c2);
if(catByType[document.getElementById("typeSel").value])catByType[document.getElementById("typeSel").value][0]=_c1,catByType[document.getElementById("typeSel").value][1]=_c2;
markCatCells();syncAutoMerchant();sheet.style.display="none";});});}
document.getElementById("catPickBtn").addEventListener("click",function(){var fc=document.getElementById("fieldCat");if(fc.style.display!=="none"){sheet.style.display="block";renderTree("");}else{showCatPanel();}});
document.querySelectorAll("#catAllBtn,.cat-all-btn").forEach(function(cab){cab.addEventListener("click",function(){sheet.style.display="block";renderTree("");});});
var _csc=document.getElementById("catSheetClose");if(_csc)_csc.addEventListener("click",function(){sheet.style.display="none";});
sheet.addEventListener("click",function(e){if(e.target===sheet)sheet.style.display="none";});
document.addEventListener("input",function(e){if(e.target.id==="catSearch")renderTree(e.target.value.trim());});

var catByType={};
var lastLoanType=(["借入","借出","还款","收款"].indexOf(document.getElementById("typeSel").value)!==-1)?document.getElementById("typeSel").value:"借出";
function catBtnLabel(c1,c2){if(["借入","借出","还款","收款"].indexOf(c1)!==-1&&c2&&c2!==c1)return c1+"·"+c2;return c2||c1||"选择类别";}
var IS_EDIT=__IS_EDIT__;
if(IS_EDIT){catByType[document.getElementById("typeSel").value]=[document.getElementById("cat1").value,document.getElementById("cat2").value,document.getElementById("account").value,document.getElementById("account2").value];}
function focusAmount(){var a=document.querySelector('input[name=amount]');if(a&&window.innerWidth>=1000&&window.matchMedia('(pointer:fine)').matches&&!(a.value&&parseFloat(a.value)!==0)){a.focus();}}
function refreshPrincipal(){var w=document.getElementById("principalWrap");var sel=document.getElementById("principalSel");if(!w||!sel)return;var t=document.getElementById("typeSel").value;var show=(t==="还款"||t==="收款");w.style.display=show?"flex":"none";if(!show)return;var want=(t==="还款")?"借入":"借出";var cp=(t==="还款")?document.getElementById("account2").value:document.getElementById("account").value;var tsd=(document.getElementById("tsInput").value||"").slice(0,10);var cur=sel.value;var cands=PRINCIPALS.filter(function(x){return x[2]===want&&x[3]===cp&&(!tsd||x[1]<=tsd);}).sort(function(a,b){return a[1]<b[1]?1:-1;});var html="<option value=''>不关联本金</option>";cands.forEach(function(x){html+="<option value='"+x[0]+"'>"+x[1]+" "+x[2]+" ¥"+x[4].toFixed(2)+" "+escHtml(x[3])+(x[5]>0.005?("（未还 ¥"+x[5].toFixed(2)+"）"):"（已还清）")+"</option>";});sel.innerHTML=html;if(cur&&cands.some(function(x){return x[0]===cur;})){sel.value=cur;}else if(PRINCIPAL_AUTO&&cands.length){var d=cands.filter(function(x){return x[5]>0.005;})[0]||cands[0];sel.value=d[0];}else{sel.value="";}}
["account","account2","tsInput"].forEach(function(id){var el=document.getElementById(id);if(el){el.addEventListener("change",refreshPrincipal);el.addEventListener("blur",refreshPrincipal);}});
document.addEventListener("click",function(e){if(e.target&&e.target.closest&&e.target.closest("#acctChips .chip,#acctAllList .chip"))setTimeout(refreshPrincipal,50);});
function setType(t){var prev=document.getElementById("typeSel").value;
catByType[prev]=[document.getElementById("cat1").value,document.getElementById("cat2").value,document.getElementById("account").value,document.getElementById("account2").value];
document.getElementById("typeSel").value=t;
if(["借入","借出","还款","收款"].indexOf(t)!==-1)lastLoanType=t;
if(window.renderChipsForType)renderChipsForType();
if(!catByType[t]&&CATDEFAULTS[t]&&!window._defaultsCleared)catByType[t]=CATDEFAULTS[t].slice();if(window._defaultsCleared&&!catByType[t]){document.getElementById("cat1").value="";document.getElementById("cat2").value="";document.getElementById("account").value="";document.getElementById("account2").value="";syncFieldBtn("账户","");syncFieldBtn("账户2","");var _pb3=document.getElementById("catPickBtn");if(_pb3){_pb3.textContent="选择类别";_pb3.classList.remove("on");}}if(["借入","借出","还款","收款"].indexOf(t)!==-1&&catByType[t]){catByType[t][0]=t;if(!catByType[t][1])catByType[t][1]=t;}
if(catByType[t]){if(catByType[t][2]){document.getElementById("account").value=catByType[t][2];syncFieldBtn("账户",catByType[t][2]);}if(catByType[t][3]){document.getElementById("account2").value=catByType[t][3];syncFieldBtn("账户2",catByType[t][3]);}document.getElementById("cat1").value=catByType[t][0];document.getElementById("cat2").value=catByType[t][1];var pb=document.getElementById("catPickBtn");if(pb)pb.textContent=catBtnLabel(catByType[t][0],catByType[t][1]);}
if(window._cat2Items!==undefined){var _cl=(t==="收入")?INCCATS:((t==="转账")?TRANCATS:((["借入","借出","还款","收款"].indexOf(t)!==-1)?TRANCATS:ALLCATS2));window._cat2Items=_cl.map(function(k){return [k,0];});}
var rb=document.querySelector(".field-tab[data-f=报销]");if(rb)rb.style.display=(t==="支出")?"":"none";var b2=document.querySelector(".field-tab[data-f=账户2]");if(b2)b2.style.display=(t==="收入"||t==="支出")?"none":"";var ar=document.querySelector(".field-tab[data-f=→]");if(ar){ar.style.display=(t==="收入"||t==="支出")?"none":"";ar.textContent="→";}["成员","商家"].forEach(function(f){var b=document.querySelector(".field-tab[data-f="+f+"]");if(b)b.style.display=(f==="成员"||t==="收入"||t==="支出")?"":"none";});
var iw=document.getElementById("interestWrap");if(iw)iw.style.display=(["借入","借出","还款","收款"].indexOf(t)!==-1)?"flex":"none";if(window.refreshPrincipal)refreshPrincipal();

var aw=document.getElementById("acct2Wrap");var al=document.getElementById("acctLabel");if(al)al.textContent=(t==="收入")?"到账账户":(t==="支出")?"付款账户":(t==="转账"||t==="借出"||t==="还款")?"转出账户":"转入账户";var al2=document.querySelector("#acct2Wrap label");if(al2)al2.textContent=(t==="借入"||t==="收款")?"转出账户":"转入账户";if(aw)aw.style.display="none";
var e=document.getElementById("catGridExp"),i=document.getElementById("catGridInc");
if(e&&i){e.style.display=(t==="支出")?"flex":"none";i.style.display=(t==="收入")?"flex":"none";var tr=document.getElementById("catGridTran");if(tr)tr.style.display=(t==="转账")?"flex":"none";var lo=document.getElementById("catGridLoan");if(lo)lo.style.display=(["借入","借出","还款","收款"].indexOf(t)!==-1)?"flex":"none";}if(window.markCatCells)markCatCells();syncAutoMerchant();if(window.renderRecentAcct)renderRecentAcct();focusAmount();}
document.querySelectorAll(".type-tab:not(.field-tab)").forEach(function(b){b.addEventListener("click",function(){
document.querySelectorAll(".type-tab:not(.field-tab)").forEach(function(x){x.classList.remove("on");});b.classList.add("on");
var t=b.getAttribute("data-t");
setType(t==="借贷"?lastLoanType:t);});});
setType(document.getElementById("typeSel").value);setTimeout(focusAmount,200);
// 中间面板左右滑切换类型：左滑下一个、右滑上一个（收入→支出→转账→借贷，到头停不循环）。
// 只在中间固定面板触发；最近账户横滑行、输入框、弹层内不触发，备注系统键盘状态不触发；
// 滑动成立后吞掉随后的 click，胶囊点选不受影响。触摸与鼠标拖动都走 Pointer Events。
(function(){
var ORDER=["收入","支出","转账","借贷"];
var sx=0,sy=0,tracking=false,swiped=false;
function curIdx(){var t=document.getElementById("typeSel").value;
  if(["借入","借出","还款","收款"].indexOf(t)!==-1)return 3;
  var i=ORDER.indexOf(t);return i===-1?1:i;}
function go(dir){var i=curIdx()+dir;if(i<0||i>=ORDER.length)return;
  var tabs=document.querySelectorAll(".type-tab:not(.field-tab)");
  tabs.forEach(function(x){x.classList.toggle("on",x.getAttribute("data-t")===ORDER[i]);});
  setType(ORDER[i]==="借贷"?lastLoanType:ORDER[i]);
  if(window.showCatPanel)showCatPanel();
  if(window.scheduleFitPanel)scheduleFitPanel();}
["fieldCat","fieldAcct","fieldMore","fieldAttach"].forEach(function(id){
  var p=document.getElementById(id);if(!p)return;
  function excluded(e){return document.body.classList.contains("sys-kb")||
    (e.target.closest&&e.target.closest("#recentAcctChips,.recent-acct-row,input,select,textarea,.sheet"));}
  function start(x,y){sx=x;sy=y;tracking=true;swiped=false;}
  function end(x,y){if(!tracking)return;tracking=false;
    var dx=x-sx,dy=y-sy;
    if(Math.abs(dx)>=45&&Math.abs(dx)>Math.abs(dy)*1.2){swiped=true;go(dx<0?1:-1);}}
  // 手机 WebView 里 Pointer Events 横滑常被滚动接管发 pointercancel、收不到 pointerup，
  // 改 touchstart/touchend 为主（passive 不挡滚动），鼠标拖动走 pointer 双保险。
  p.addEventListener("touchstart",function(e){
    if(excluded(e)||!e.touches.length)return;
    start(e.touches[0].clientX,e.touches[0].clientY);
  },{passive:true});
  p.addEventListener("touchend",function(e){
    if(!e.changedTouches.length)return;
    end(e.changedTouches[0].clientX,e.changedTouches[0].clientY);
  },{passive:true});
  p.addEventListener("touchcancel",function(){tracking=false;},{passive:true});
  p.addEventListener("pointerdown",function(e){
    if(e.pointerType!=="mouse"||excluded(e))return;
    start(e.clientX,e.clientY);
  });
  p.addEventListener("pointerup",function(e){
    if(e.pointerType!=="mouse")return;
    end(e.clientX,e.clientY);
  });
  p.addEventListener("click",function(e){
    if(swiped){swiped=false;e.preventDefault();e.stopPropagation();}
  },true);
});
window._swipeTypeGo=go;
})();
function markCatCells(){document.querySelectorAll(".cat-cell[data-c2]").forEach(function(b){b.classList.toggle("on",b.getAttribute("data-c2")===document.getElementById("cat2").value&&(b.getAttribute("data-c1")||"")===(document.getElementById("cat1").value||""));});}
markCatCells();
document.querySelectorAll(".cat-cell[data-c2]").forEach(function(b){b.addEventListener("click",function(){
var _c1=b.getAttribute("data-c1")||"",_c2=b.getAttribute("data-c2");
if(["借入","借出","还款","收款"].indexOf(_c1)!==-1&&document.getElementById("typeSel").value!==_c1)setType(_c1);
c1.value=_c1;refreshCat2(false);c2.value=_c2;renderCat2Chips();
var _pb2=document.getElementById("catPickBtn");if(_pb2)_pb2.textContent=catBtnLabel(_c1,_c2);
if(catByType[document.getElementById("typeSel").value])catByType[document.getElementById("typeSel").value][0]=_c1,catByType[document.getElementById("typeSel").value][1]=_c2;
markCatCells();syncAutoMerchant();});});
""" + COMBO_JS + """
makeCombo("cat1","cat1List",Object.keys(CATMAP).map(function(k){return [k,0];}),function(v){refreshCat2(true);});

makeCombo("cat2","cat2List",ALLCATS2.map(function(k){return [k,0];}),null);
makeCombo("merchant","merchantList",MERCHANTS,function(v){markChips(document.getElementById("merchantChips"),v);});
makeCombo("account","accountList",ACCTS,function(v){markChips(document.getElementById("acctChips"),v);});
makeCombo("account2","account2List",ACCTS,function(v){markChips(document.getElementById("acctChips"),v);});
var merchInput=document.getElementById("merchant"),merchBox=document.getElementById("merchantChips");
if(merchBox){merchBox.addEventListener("click",function(ev){var t=ev.target;if(t.classList&&t.classList.contains("chip")&&t.getAttribute("data-v")){merchInput.value=t.getAttribute("data-v");markChips(this,merchInput.value);syncFieldBtn("商家",merchInput.value);if(window.showCatPanel)showCatPanel();}});markChips(merchBox,merchInput.value);}
var recentAcctBox=document.getElementById("recentAcctChips");
if(recentAcctBox){markChips(recentAcctBox,lastAcct?lastAcct.value:"");recentAcctBox.addEventListener("click",function(ev){var t=ev.target.closest?ev.target.closest(".chip"):ev.target;if(t&&t.id==="recentAcctAllBtn"){if(window.filterAcctChips)filterAcctChips();var _sh=document.getElementById("acctSheet");if(_sh)_sh.style.display="block";return;}if(t&&t.getAttribute("data-v")){var _tgt=lastAcct||document.getElementById("account");_tgt.value=t.getAttribute("data-v");markChips(recentAcctBox,_tgt.value);markChips(acctBox,_tgt.value);syncFieldBtn(_tgt.id==="account2"?"账户2":"账户",_tgt.value);_tgt.dispatchEvent(new Event("change",{bubbles:true}));}});}
// 标签 chips：点一下追加一个标签（已有的不再重复加）
var tagsInput=document.getElementById("tags"),tagsBox=document.getElementById("tagsChips");
function markTagChips(){if(!tagsBox)return;var cur=tagsInput.value.split(/\\s+/).filter(Boolean);tagsBox.querySelectorAll(".chip").forEach(function(b){b.classList.toggle("on",cur.indexOf(b.getAttribute("data-v"))!==-1);});}
if(tagsBox){markTagChips();tagsBox.addEventListener("click",function(ev){var t=ev.target;if(t.classList&&t.classList.contains("chip")){var v=t.getAttribute("data-v");var cur=tagsInput.value.split(/\\s+/).filter(Boolean);var _i=cur.indexOf(v);if(_i===-1)cur.push(v);else cur.splice(_i,1);tagsInput.value=cur.join(" ");syncFieldBtn("标签",tagsInput.value);markTagChips();}});}
// ===== 常驻数字键盘（挖财式固定底部，不弹出）：点金额/利息框切换输入目标，
// 窄屏金额框只读不弹系统键盘，宽屏可物理键盘打算式、回车/失焦求值 =====
(function(){
var kb=document.getElementById("numKb");if(!kb)return;
var amtInp=document.querySelector("input[name=amount]");
var intInp=document.querySelector("input[name=interest]");
var target=amtInp;
var wideMq=window.matchMedia("(min-width:1000px)");
function evalExpr(str){
  var txt=String(str||"").replace(/×/g,"*").replace(/÷/g,"/").replace(/−/g,"-").replace(/\\s+/g,"");
  if(!txt)return null;
  var toks=txt.match(/\\d+(?:\\.\\d*)?|\\.\\d+|[+\\-*/()]/g);
  if(!toks||toks.join("")!==txt)return null;
  var pos=0;
  function peek(){return pos<toks.length?toks[pos]:null;}
  function take(){return toks[pos++];}
  function parseExpr(){var v=parseTerm();while(peek()==="+"||peek()==="-"){var op=take();var r=parseTerm();if(v===null||r===null)return null;v=(op==="+")?v+r:v-r;}return v;}
  function parseTerm(){var v=parseFactor();while(peek()==="*"||peek()==="/"){var op=take();var r=parseFactor();if(v===null||r===null)return null;if(op==="*"){v=v*r;}else{if(r===0)return null;v=v/r;}}return v;}
  function parseFactor(){var t=take();if(t===undefined)return null;
    if(t==="-"){var v=parseFactor();return v===null?null:-v;}
    if(t==="+")return parseFactor();
    if(t==="("){var v2=parseExpr();if(take()!==")")return null;return v2;}
    var n=parseFloat(t);return isFinite(n)?n:null;}
  var out=parseExpr();
  if(out===null||pos!==toks.length||!isFinite(out))return null;
  return out;
}
window.bkEvalExpr=evalExpr;
function hint(msg){var h=document.getElementById("kbHint");if(h)h.textContent=msg||"";}
function evalInput(inp){
  if(!inp)return true;
  var v=String(inp.value||"").trim();
  if(!v){inp.classList.remove("kb-err");return true;}
  var n=evalExpr(v);
  if(n===null){inp.classList.add("kb-err");hint("算式不对，检查一下");return false;}
  inp.classList.remove("kb-err");hint("");
  inp.value=n.toFixed(2);
  inp.dispatchEvent(new Event("input",{bubbles:true}));
  return true;
}
window.bkEvalInput=evalInput;
function applyReadonly(){
  var ro=!wideMq.matches||window.matchMedia("(pointer:coarse)").matches;
  [amtInp,intInp].forEach(function(i){if(i)i.readOnly=ro;});
}
function setTarget(inp){
  if(!inp)return;
  target=inp;
  [amtInp,intInp].forEach(function(i){if(i)i.classList.toggle("kb-target",i===inp);});
  var lb=document.getElementById("kbTargetLabel");
  if(lb)lb.innerHTML="正在输入：<b>"+(inp.getAttribute("data-kb-input")||"金额")+"</b>";
}
function measureDock(){
  document.documentElement.style.setProperty("--kb-dock-h",kb.offsetHeight+"px");
}
document.body.classList.add("has-kb-dock");
[amtInp,intInp].forEach(function(inp){
  if(!inp)return;
  inp.addEventListener("click",function(){setTarget(inp);});
  inp.addEventListener("focus",function(){setTarget(inp);});
  inp.addEventListener("keydown",function(e){
    if(e.key==="Enter"){e.preventDefault();evalInput(inp);}
  });
  inp.addEventListener("blur",function(){if(wideMq.matches)evalInput(inp);});
});
kb.addEventListener("mousedown",function(e){
  if(e.target.closest&&e.target.closest("input,.field-tab"))return;
  e.preventDefault();});
kb.addEventListener("click",function(e){
  var b=e.target.closest?e.target.closest("button[data-k]"):null;
  if(!b||!target)return;
  var k=b.getAttribute("data-k");
  var v=String(target.value||"");
  if(k==="clear"){target.value="";hint("");target.classList.remove("kb-err");}
  else if(k==="="){evalInput(target);}
  else if(k==="⌫"){target.value=v.slice(0,-1);}
  else if("+-×÷".indexOf(k)!==-1){
    if(!v&&k!=="-")return;
    if(/[+\-×÷]$/.test(v))v=v.slice(0,-1);
    target.value=v+k;
  }
  else if(k==="."){
    var seg=v.split(/[+\-×÷]/).pop();
    if(seg.indexOf(".")!==-1)return;
    target.value=v+(seg===""?"0.":".");
  }
  else{target.value=v+k;}
  target.classList.remove("kb-err");hint("");
  target.dispatchEvent(new Event("input",{bubbles:true}));
});
// 宽屏把备注+字段胶囊搬回主表单列，窄屏搬回键盘坞吸底（断点与 CSS 同步 1000）
var _noteRow=kb.querySelector(".note-inline"),_fieldTabs=document.getElementById("fieldTabs"),
    _noteHome=document.getElementById("noteTabsHome"),_sysBar=document.getElementById("sysKbBar");
function placeNoteTabs(){
  if(!_noteRow||!_fieldTabs||!_noteHome)return;
  if(wideMq.matches){
    _noteHome.appendChild(_noteRow);_noteHome.appendChild(_fieldTabs);
    _noteHome.style.display="";
  }else{
    kb.insertBefore(_noteRow,_sysBar);kb.insertBefore(_fieldTabs,_sysBar);
    _noteHome.style.display="none";
  }
  measureDock();if(window.scheduleFitPanel)scheduleFitPanel();
}
placeNoteTabs();
if(window.fitFixedPanel)fitFixedPanel();
if(wideMq.addEventListener)wideMq.addEventListener("change",placeNoteTabs);
// 桌面小键盘拖动：抓顶部条拖到任意位置，位置存 localStorage（本机浏览器），
// 双击顶部条复位右下角；窄屏不拖、恢复吸底，拖过的位置拉回宽屏仍在
var _kbHead=kb.querySelector(".numkb-head");
function clampKbPos(x,y){
  return [Math.max(0,Math.min(x,window.innerWidth-kb.offsetWidth)),
          Math.max(0,Math.min(y,window.innerHeight-kb.offsetHeight))];
}
function applyKbPos(){
  if(!wideMq.matches){kb.style.left="";kb.style.top="";kb.style.right="";kb.style.bottom="";return;}
  var p=null;
  try{p=JSON.parse(localStorage.getItem("bkKbPos")||"null");}catch(e){}
  if(p&&isFinite(p.x)&&isFinite(p.y)){
    var c=clampKbPos(p.x,p.y);
    kb.style.left=c[0]+"px";kb.style.top=c[1]+"px";kb.style.right="auto";kb.style.bottom="auto";
  }else{kb.style.left="";kb.style.top="";kb.style.right="";kb.style.bottom="";}
}
if(_kbHead){
  _kbHead.title="拖动小键盘，双击复位";
  _kbHead.addEventListener("pointerdown",function(e){
    if(!wideMq.matches||e.button>0)return;
    var r=kb.getBoundingClientRect(),dx=e.clientX-r.left,dy=e.clientY-r.top;
    kb.classList.add("dragging");
    function mv(ev){
      var c=clampKbPos(ev.clientX-dx,ev.clientY-dy);
      kb.style.left=c[0]+"px";kb.style.top=c[1]+"px";kb.style.right="auto";kb.style.bottom="auto";
    }
    function up(){
      document.removeEventListener("pointermove",mv);
      document.removeEventListener("pointerup",up);
      kb.classList.remove("dragging");
      var r2=kb.getBoundingClientRect();
      try{localStorage.setItem("bkKbPos",JSON.stringify({x:r2.left,y:r2.top}));}catch(e){}
    }
    document.addEventListener("pointermove",mv);
    document.addEventListener("pointerup",up);
    e.preventDefault();
  });
  _kbHead.addEventListener("dblclick",function(){
    if(!wideMq.matches)return;
    try{localStorage.removeItem("bkKbPos");}catch(e){}
    applyKbPos();
  });
}
applyKbPos();
if(wideMq.addEventListener)wideMq.addEventListener("change",applyKbPos);
window.addEventListener("resize",applyKbPos);
window.addEventListener("resize",function(){applyReadonly();measureDock();});
if(window.ResizeObserver)new ResizeObserver(measureDock).observe(kb);
// 点备注/商家等需要打字的框（窄屏）：隐藏数字键盘格，系统键盘升起替代，
 // 备注行+字段胶囊+再记/完成/保存操作条吸底保留在系统键盘上方；
 // 失焦或点完成恢复数字键盘。宽屏物理键盘无遮挡，不隐藏。
function isTextInp(el){
  if(!el||(el.tagName!=="INPUT"&&el.tagName!=="TEXTAREA"))return false;
  if(el===amtInp||el===intInp||el.readOnly)return false;
  var t=(el.getAttribute("type")||"text").toLowerCase();
  return t==="text"||t==="search"||t==="";
}
function syncSysBar(){
  var sv=kb.querySelector(".kb-save"),ag=kb.querySelector(".kb-again");
  var ssv=document.getElementById("sysKbSave"),sag=document.getElementById("sysKbAgain");
  if(ssv&&sv)ssv.disabled=!!sv.disabled;
  if(sag&&ag)sag.disabled=!!ag.disabled;
}
document.addEventListener("focusin",function(e){
  if(wideMq.matches||!isTextInp(e.target))return;
  document.body.classList.add("sys-kb");syncSysBar();measureDock();
  if(!kb.contains(e.target))setTimeout(function(){
    e.target.scrollIntoView({block:"center",behavior:"smooth"});},80);
});
document.addEventListener("focusout",function(){
  setTimeout(function(){
    if(!isTextInp(document.activeElement)){
      document.body.classList.remove("sys-kb");measureDock();}
  },60);
});
var _done=document.getElementById("sysKbDone");
if(_done)_done.addEventListener("mousedown",function(e){e.preventDefault();});
if(_done)_done.addEventListener("click",function(){
  if(document.activeElement)document.activeElement.blur();
  document.body.classList.remove("sys-kb");measureDock();});
var _ssv=document.getElementById("sysKbSave");
if(_ssv)_ssv.addEventListener("click",function(){
  var sv=kb.querySelector(".kb-save");if(sv&&!sv.disabled)sv.click();});
var _sag=document.getElementById("sysKbAgain");
if(_sag)_sag.addEventListener("click",function(){
  var ag=kb.querySelector(".kb-again");if(ag&&!ag.disabled)ag.click();});
var _note=document.querySelector("input[name=note]");
if(_note)_note.addEventListener("keydown",function(e){
  if(e.key==="Enter"){e.preventDefault();_note.blur();}});
applyReadonly();setTarget(amtInp);measureDock();
[document.getElementById("addForm"),document.getElementById("editForm")].forEach(function(f){
  if(!f)return;
  f.addEventListener("submit",function(e){
    var _ti=document.getElementById("tsInput");
    if(_ti&&!_ti.value){var _n=new Date(),_p=function(x){return (x<10?"0":"")+x;};
      _ti.value=_n.getFullYear()+"-"+_p(_n.getMonth()+1)+"-"+_p(_n.getDate())+"T"+_p(_n.getHours())+":"+_p(_n.getMinutes());}
    var _acct=document.getElementById("account");
    if(_acct&&!_acct.value.trim()){e.preventDefault();hint("请选择账户");
      var _ab=document.querySelector('.field-tab[data-f="账户"]');
      if(_ab){_ab.click();if(window.bkShake)bkShake(_ab);}return;}
    if(amtInp&&!amtInp.value.trim()&&!(intInp&&intInp.value.trim())){
      e.preventDefault();hint("请填金额");setTarget(amtInp);
      if(window.bkShake)bkShake(amtInp);return;}
    var okA=evalInput(amtInp);
    var okI=evalInput(intInp);
    if(!okA||!okI){
      e.preventDefault();
      var bad=!okA?amtInp:intInp;
      setTarget(bad);if(window.bkShake)bkShake(bad);
      bad.scrollIntoView({block:"center",behavior:"smooth"});
    }
  });
});
})();
// ===== 编辑变更标记：改过的字段胶囊加红点，底部摘要旧→新，无改动保存置灰 =====
(function(){
if("__FORM_MODE__"!=="edit")return;
var saveBtn=document.getElementById("editSaveBtn");
var summary=document.getElementById("editChangeSummary");
if(!saveBtn)return;
function val(id){var el=document.getElementById(id);return el?String(el.value||""):"";}
function qv(sel){var el=document.querySelector(sel);return el?String(el.value||""):"";}
function num(s){var n=parseFloat(s);return isFinite(n)?n:0;}
function fmtNum(s){return "¥"+num(s).toFixed(2);}
function snap(){
  var rem=document.querySelectorAll("input[name=remove_att]:checked").length;
  var att=document.querySelector("input[name=attach]");
  return {
    type:val("typeSel"),cat1:val("cat1"),cat2:val("cat2"),
    amount:qv("input[name=amount]"),interest:qv("input[name=interest]"),
    interestIncluded:val("interestIncluded"),principal:val("principalSel"),
    account:val("account"),account2:val("account2"),
    member:qv("select[name=member]"),ts:val("tsInput"),
    merchant:val("merchant"),tags:val("tags"),note:qv("input[name=note]"),
    reimburse:qv("select[name=reimburse]"),ledger:qv("select[name=ledger]"),
    attChange:rem+((att&&att.files)?att.files.length:0)
  };
}
var orig=snap();
function setDot(el,on){
  if(!el)return;
  var d=el.querySelector(".changed-dot");
  if(on&&!d){d=document.createElement("span");d.className="changed-dot";el.appendChild(d);}
  if(!on&&d)d.remove();
}
function tabDot(f,on){setDot(document.querySelector('.field-tab[data-f="'+f+'"]'),on);}
var RB={"0":"非报销","1":"待报销","2":"已报销"};
function check(){
  var cur=snap();var parts=[];
  function diff(key,label,fmt,dotFn){
    var changed=(key==="amount"||key==="interest")
      ? Math.abs(num(cur[key])-num(orig[key]))>0.004
      : cur[key]!==orig[key];
    if(dotFn)dotFn(changed);
    if(changed){
      var o=fmt?fmt(orig[key]):(orig[key]||"空");
      var n=fmt?fmt(cur[key]):(cur[key]||"空");
      parts.push(label+" "+o+" → "+n);
    }
    return changed;
  }
  diff("type","类型");
  var catChanged=(cur.cat1!==orig.cat1||cur.cat2!==orig.cat2);
  setDot(document.getElementById("catPickBtn"),catChanged);
  if(catChanged)parts.push("类别 "+(orig.cat2||orig.cat1||"空")+" → "+(cur.cat2||cur.cat1||"空"));
  var amtChanged=diff("amount","金额",fmtNum);
  var dot=document.getElementById("amtDot");
  if(dot)dot.style.display=amtChanged?"":"none";
  diff("interest","利息",function(s){return s?fmtNum(s):"无";});
  if(cur.interestIncluded!==orig.interestIncluded&&!amtChanged)parts.push("利息含/不含已切换");
  diff("principal","关联本金",function(s){return s?"已关联":"不关联";});
  diff("account","账户",null,function(on){tabDot("账户",on);});
  diff("account2","账户2",null,function(on){tabDot("账户2",on);});
  diff("member","成员",null,function(on){tabDot("成员",on);});
  diff("ts","日期",function(s){return s.replace("T"," ");},function(on){tabDot("日期",on);});
  diff("merchant","商家",null,function(on){tabDot("商家",on);});
  diff("tags","标签",null,function(on){tabDot("标签",on);});
  diff("note","备注");
  diff("reimburse","报销",function(s){return RB[s]||s;},function(on){tabDot("报销",on);});
  diff("ledger","账本");
  var attChanged=cur.attChange!==orig.attChange;
  tabDot("附件",attChanged);
  if(attChanged)parts.push("附件有增删");
  var has=parts.length>0;
  saveBtn.disabled=!has;
  if(summary){
    summary.textContent=has?("已改动："+parts.join("；")):"";
    summary.classList.toggle("show",has);
  }
}
check();
setInterval(check,400);
document.addEventListener("click",function(){setTimeout(check,60);});
document.addEventListener("input",function(){setTimeout(check,30);});
document.addEventListener("change",function(){setTimeout(check,30);});
})();
</script>""")
        cat_js = cat_js.replace("__IS_EDIT__", "true" if mode == "edit" else "false")
        cat_js = cat_js.replace("__FORM_MODE__", mode)
        # 大类 chips（服务端直接渲染）
        chips1 = "".join(f'<button type="button" class="chip" data-v="{esc(c)}">{esc(c)}</button>' for c in cats1)
        from collections import Counter as _Counter
        _cut = (datetime.now() - timedelta(days=90)).strftime("%Y-%m-%d")
        def _quick(_t, _n):
            _recent = _Counter((x.get("cat1", ""), x.get("cat2", "")) for x in recs
                               if effective_type(x) == _t and x.get("cat2") and x["ts"][:10] >= _cut)
            _all = _Counter((x.get("cat1", ""), x.get("cat2", "")) for x in recs
                            if effective_type(x) == _t and x.get("cat2"))
            _out = [k for k, _ in _recent.most_common(_n)]
            for k, _ in _all.most_common():
                if len(_out) >= _n:
                    break
                if k not in _out:
                    _out.append(k)
            return [(k, 0) for k in _out]
        _top = _quick("支出", 40)
        _top_inc = _quick("收入", 40)
        _on = lambda c1, c2: " on" if (c1, c2) == (r.get("cat1", ""), r.get("cat2", "")) else ""
        cat_grid_loan = '<div class="chips" id="catGridLoan" style="display:none">' + "".join(
            f'<button type="button" class="chip cat-cell{_on(_g, c)}" data-c1="{esc(_g)}" data-c2="{esc(c)}">{esc(c if c == _g else _g + "·" + c)}</button>'
            for _g in LOAN_TYPES for c in (tran_map.get(_g) or [_g])) + '<button type="button" class="chip cat-cell cat-all-btn">全部</button></div>'
        cat_grid_tran = '<div class="chips" id="catGridTran" style="display:none">' + "".join(
            f'<button type="button" class="chip cat-cell{_on("转账", c)}" data-c1="转账" data-c2="{esc(c)}">{esc(c)}</button>'
            for c in tran_cats) + '<button type="button" class="chip cat-cell cat-all-btn">全部</button></div>'
        cat_grid_inc = '<div class="chips" id="catGridInc" style="display:none">' + "".join(
            f'<button type="button" class="chip cat-cell{_on(c1, c2)}" data-c1="{esc(c1)}" data-c2="{esc(c2)}">{esc(c2)}</button>'
            for (c1, c2), _ in _top_inc) + '<button type="button" class="chip cat-cell cat-all-btn">全部</button></div>'
        cat_grid = '<div class="chips" id="catGridExp">' + "".join(
            f'<button type="button" class="chip cat-cell{_on(c1, c2)}" data-c1="{esc(c1)}" data-c2="{esc(c2)}">{esc(c2)}</button>'
            for (c1, c2), _ in _top) + '<button type="button" class="chip cat-cell" id="catAllBtn">全部</button></div>'
        # 常用商家 chips（前 12 个，点选填入）
        merch_chips = "".join(f'<button type="button" class="chip" data-v="{esc(m)}">{esc(m)}</button>'
                              for m, _ in merchants[:40]) + '<button type="button" class="chip cat-cell" id="merchAllBtn">全部</button>'
        # 最近账户一行常驻分类面板底部横向滑动，内容由 JS 按当前类型+账户位置填充
        # （recent_acct_by_type，近90天新近加权；见上方计算）
        recent_acct = ('<div id="recentAcctWrap"><h3>最近账户</h3>'
                       '<div class="recent-acct-row" id="recentAcctChips"></div></div>')
        merch_sheet = ('<div id="merchSheet" class="sheet" style="display:none"><div class="sheet-box">'
            '<div class="sheet-head"><b>选择商家</b>'
            '<input id="merchSearch" placeholder="搜索"><a class="btn" href="/settings/merchants">管理</a></div><div class="chips" id="merchAllList">'
            + "".join(f'<button type="button" class="chip cat-cell" data-v="{esc(m)}">{esc(m)}</button>' for m, _ in merchants)
            + '</div></div></div>')
        # 标签 chips（点一下追加一个标签）
        tags_chips = "".join(f'<button type="button" class="chip" data-v="{esc(t)}">{esc(t)}</button>'
                            for t in all_tags)
        # 账户分组：现金 / 银行卡 / 信用卡 / 花呗白条 / 其他，组内按使用次数排
        acct_groups = ACCOUNT_GROUPS
        grouped = {g: [] for g in acct_groups}
        for a, _ in accts:
            grouped[acct_group(a)].append(a)
        for g in grouped:
            grouped[g] = sort_accounts(grouped[g], recs)
        _recent_accts = []
        for x in sorted(recs, key=lambda z: z["ts"], reverse=True):
            for _a in (x.get("account"), x.get("account2")):
                if _a and _a not in _recent_accts:
                    _recent_accts.append(_a)
            if len(_recent_accts) >= 7:
                break
        _ys_recent = [a for a in _recent_accts if acct_group(a) == "应收应付"]
        for x in sorted(recs, key=lambda z: z["ts"], reverse=True):
            for _a in (x.get("account"), x.get("account2")):
                if _a and acct_group(_a) == "应收应付" and _a not in _ys_recent:
                    _ys_recent.append(_a)
            if len(_ys_recent) >= 7:
                break
        acct_chips = ('<div class="chips" id="ysChips" style="display:none"></div>'
            '<div class="chips" id="normalChips"></div>'
            + '<div id="acctSheet" class="sheet" style="display:none"><div class="sheet-box"><div class="sheet-head"><b>选择账户</b><input id="acctSearch" placeholder="搜索"><a class="btn" href="/settings/accounts">管理</a></div><div id="acctAllList">' + "".join(
            f'<div class="acct-group"><div class="acct-group-name">{g}</div><div class="chips">'
            + "".join(f'<button type="button" class="chip" data-v="{esc(a)}">{acct_badge(a)}{esc(a)}</button>' for a in grouped[g])
            + "</div></div>" for g in acct_groups if grouped[g]) + '</div></div></div>')
        dl = lambda name, vals: ('<datalist id="%s">%s</datalist>' %
                                 (name, "".join(f"<option>{esc(v)}</option>" for v in vals)))
        _sem = effective_type(r) if r.get("type") else "支出"
        topts = "".join(f'<option{" selected" if t == _sem else ""}>{t}</option>'
                        for t in SEMANTIC_TYPES)
        mopts = "".join(f'<option{" selected" if m == r.get("member", DEFAULT_MEMBER) else ""}>{esc(m)}</option>'
                        for m in members)
        ts = (r.get("ts", "") or "").replace(" ", "T")[:16]
        if not ts:
            ts = datetime.now().strftime("%Y-%m-%dT%H:%M")
        _rv = r.get("reimburse")
        _rv = 2 if _rv is True else (_rv if _rv in (0, 1, 2) else 0)
        ropts = "".join(f'<option value="{v}"{" selected" if v == _rv else ""}>{lbl}</option>'
                        for v, lbl in ((0, "不报销"), (1, "待报销"), (2, "已报销")))
        _rf_of = r.get("refund_of") or ""
        _rf_orig = next((x for x in recs if x["uuid"] == _rf_of), None) if _rf_of else None
        _rf_note = ""
        if _rf_orig:
            _rf_note = (f'<p class="muted">原支出：{_rf_orig["ts"][:10]} {esc(cat_label(_rf_orig))} '
                        f'¥{money(_rf_orig["amount"])}（{esc(_rf_orig.get("account", ""))}）</p>')
        refund_card = ('<style>.type-tabs{display:none!important}</style><div class="card"><h3>退款</h3>'
                       f'<div><label>退款原支出（仅这笔是退款时填）</label>'
                       f'<input name="refund_of" value="{esc(_rf_of)}" placeholder="原支出的记录编号，留空=不是退款" autocomplete="off"></div>'
                       + _rf_note +
                       '<p class="muted">记退款：先到原支出的编辑页点“记退款”，这里会自动填好分类和账户；退款金额填正数，账户填实际收到退款的账户（可以和原付款账户不同）。</p></div>')
        # 编辑已有利息的借贷记录：利息框直接展开带出金额（原来值在隐藏框里，
        # 按钮只写「利息」，看起来像没带出；保存不点开也会把利息带上）。
        # 金额框显示总付/总收（本金+利息，如本金 0+利息 350 显示 350），
        # 模式为「金额含利息」，保存时服务端减利息还原落库本金；
        # 切到「金额不含利息」时前端把金额框换算回本金，拆分等价、总额不变。
        _has_int = r.get("interest") not in (None, "", 0)
        _form_amount = (fnum(dec(r.get("amount") or 0) + dec(r.get("interest") or 0))
                        if _has_int else r.get("amount", ""))
        _prin_cands = principal_candidates(recs, r)
        _prin_sel = r.get("principal_of") or ""
        if not _prin_sel and _principal_auto:
            _dp = default_principal(recs, r)
            _prin_sel = _dp["uuid"] if _dp else ""
        _prin_opts = '<option value="">不关联本金</option>' + "".join(
            f'<option value="{esc(x["uuid"])}"{" selected" if x["uuid"] == _prin_sel else ""}>'
            f'{esc((x.get("ts") or "")[:10])} {esc(effective_type(x))} '
            f'¥{money(x["amount"])} {esc(loan_counterparty(x))}'
            f'{"（未还 ¥" + money(_remain_map.get(x["uuid"], dec(0))) + "）" if _remain_map.get(x["uuid"], dec(0)) > dec("0.005") else "（已还清）"}</option>'
            for x in _prin_cands)
        # 常驻数字键盘坞：挖财式 5 列 4 行贴页面最底部（导航栏隐藏），
        # 再记=保存并继续（编辑为返回详情，退款禁用），保存键占右列两行、主题色；
        # 备注行与字段胶囊吸在键盘上方常驻可见
        if mode == "edit":
            _kb_again = (f'<a class="kb-key kb-txt kb-again" style="font-size:15px" '
                         f'href="/record?id={esc(r.get("uuid", ""))}">返回详情</a>')
            _kb_save = '<button type="submit" id="editSaveBtn" class="kb-save">保存修改</button>'
            _kb_summary = '<div id="editChangeSummary"></div>'
        elif _rf_of:
            _kb_again = '<button type="button" class="kb-txt kb-again" disabled>再记</button>'
            _kb_save = '<button type="submit" class="kb-save">保存</button>'
            _kb_summary = ""
        else:
            _kb_again = ('<button type="submit" name="save_continue" value="1" '
                         'class="kb-txt kb-again">再记</button>')
            _kb_save = (f'<button type="submit" class="kb-save">'
                        f'{"保存副本" if mode == "copy" else "保存"}</button>')
            _kb_summary = ""
        # 日期胶囊：新增/复制默认当前时间显示「现在」，编辑旧记录显示具体 M/D HH:mm
        if mode != "edit":
            _date_lbl = "现在"
        else:
            try:
                _dt = datetime.strptime(ts[:16], "%Y-%m-%dT%H:%M")
                _date_lbl = f"{_dt.month}/{_dt.day} {_dt:%H:%M}"
            except Exception:
                _date_lbl = ts[:16]
        _field_tabs = ('<div class="chips" id="fieldTabs">' + "".join(
            f'<button type="button" class="chip cat-cell field-tab{" on" if v and not (x == "报销" and v == "非报销") else ""}" data-f="{x}">{esc(v) if v else x}</button>'
            for x, v in (("日期", _date_lbl), ("账户", r.get("account", "")), ("→", ""),
                         ("账户2", r.get("account2", "") or ""),
                         ("成员", r.get("member", DEFAULT_MEMBER)),
                         ("商家", r.get("merchant", "")), ("标签", " ".join(r.get("tags") or [])),
                         ("报销", {0: "非报销", 1: "待报销", 2: "已报销"}[_rv]),
                         ("附件", ""))) + '</div>')
        _note_row = (f'<div class="note-inline"><input name="note" '
                     f'value="{esc(r.get("note", ""))}" placeholder="输入备注…"></div>')
        def _key(k, cls=""):
            return f'<button type="button" data-k="{k}" class="{cls}">{k}</button>'
        _again_lbl = "返回详情" if mode == "edit" else "再记"
        _save_lbl = "保存修改" if mode == "edit" else ("保存副本" if mode == "copy" else "保存")
        _sys_bar = ('<div id="sysKbBar">'
                    f'<button type="button" id="sysKbAgain">{_again_lbl}</button>'
                    '<button type="button" id="sysKbDone">完成</button>'
                    f'<button type="button" id="sysKbSave">{_save_lbl}</button></div>')
        _kb_dock = ('<div class="kb-dock" id="numKb">' + _kb_summary + _note_row + _field_tabs + _sys_bar
                    + '<div class="numkb-head"><span id="kbTargetLabel">正在输入：<b>金额</b></span>'
                    '<span id="kbHint"></span></div>'
                    '<div class="numkb-grid">'
                    + _key("1") + _key("2") + _key("3") + _key("+", "op") + _key("⌫")
                    + _key("4") + _key("5") + _key("6") + _key("-", "op") + _kb_again
                    + _key("7") + _key("8") + _key("9")
                    + '<div class="kb-muldiv">' + _key("×", "op") + _key("÷", "op") + '</div>'
                    + _kb_save
                    + '<button type="button" data-k="clear">C</button>'
                    + _key("0") + _key(".") + _key("=", "op")
                    + '</div></div>')
        return (dl("cats1", cats1) + dl("cats2", cats2) +
                '<div class="card">'
                '<div class="grid2">'
                '<div class="full"><div class="type-tabs">' + "".join(
                    f'<button type="button" class="type-tab{" on" if t == ("借贷" if _sem in LOAN_TYPES else _sem) else ""}" data-t="{t}">{t}</button>'
                    for t in ("收入","支出","转账","借贷")) + '</div>'
                '<select name="type" id="typeSel" style="display:none">' + topts + '</select></div>'
                f'<div style="display:none"><label>日期时间</label><input type="datetime-local" id="tsInput" name="ts" value="{esc(ts)}"></div>'
                f'<div class="full amount-field" style="display:flex;align-items:center;gap:10px"><button type="button" id="catPickBtn" class="chip{" on" if (r.get("cat2") or _sem in LOAN_TYPES) else ""}" style="flex:0 0 auto">{esc((r.get("cat1") + "·" + r.get("cat2")) if (_sem in LOAN_TYPES and r.get("cat2") and r.get("cat2") != r.get("cat1")) else (r.get("cat2") or (_sem if _sem in LOAN_TYPES else "选择类别")))}</button><div class="amount-wrap" style="flex:1"><span class="yen">¥</span>'
                f'<input type="text" inputmode="decimal" name="amount" data-kb-input="金额" autocomplete="off" value="{esc(_form_amount)}" placeholder="0.00"><span class="changed-dot" id="amtDot" style="display:none"></span></div>'
                '</div>'
                f'<div class="full" id="interestWrap" style="display:none;align-items:center;gap:10px"><button type="button" id="interestModeBtn" class="chip" style="flex:0 0 auto;color:var(--ink)">{"金额含利息" if _has_int else "利息"}</button>'
                f'<input type="text" inputmode="decimal" name="interest" data-kb-input="利息" autocomplete="off" placeholder="利息" value="{esc(r.get("interest", "") if r.get("interest") is not None else "")}" style="{"display:none;" if not _has_int else ""}flex:1">'
                '</div>'
                f'<input type="hidden" name="interest_included" id="interestIncluded" value="{"1" if _has_int else "0"}">'
                f'<div class="full" id="principalWrap" style="display:none;align-items:center;gap:10px"><span class="chip" style="flex:0 0 auto;color:var(--ink)">关联本金</span><select name="principal_of" id="principalSel" style="flex:1;min-width:0">{_prin_opts}</select></div>'
                '</div></div>'
                + (refund_card if _rf_of else '<input type="hidden" name="refund_of" value="">') +
                '<div class="card" id="fieldCat"><h3>分类</h3>' + cat_grid + cat_grid_inc + cat_grid_tran + cat_grid_loan + recent_acct +
                f'<div id="cat1Wrap" style="display:none"><label>大类</label><div class="combo"><input id="cat1" name="cat1" value="{esc(r.get("cat1", ""))}" placeholder="点选大类" autocomplete="off"><div class="combo-list" id="cat1List"></div></div></div>'
                f'<div style="display:none"><label>小类</label><div class="combo"><input id="cat2" name="cat2" value="{esc(r.get("cat2", ""))}" placeholder="点选小类" autocomplete="off"><div class="combo-list" id="cat2List"></div></div></div>'
                '</div>'
                '<div class="card" id="fieldAcct" style="display:none"><h3>账户</h3><div class="grid2">'
                f'<div style="display:none"><label id="acctLabel">账户</label><div class="combo"><input id="account" name="account" value="{esc(r.get("account", ""))}" autocomplete="off" placeholder="输入搜账户"><div class="combo-list" id="accountList"></div></div></div>'
                f'<div id="acct2Wrap" style="display:none"><label>转入账户</label><div class="combo"><input id="account2" name="account2" value="{esc(r.get("account2", "") or "")}" autocomplete="off" placeholder="输入搜账户"><div class="combo-list" id="account2List"></div></div></div>'

                '<div class="full"><div id="acctChips">' + acct_chips + '</div></div>'
                '</div></div>'
                '<details class="card" id="fieldMore" open style="display:none"><summary style="display:none"></summary><div class="grid2">'
                f'<div id="fieldMerchant" style="display:none"><label>商家</label><div class="combo"><input id="merchant" name="merchant" value="{esc(r.get("merchant", ""))}" autocomplete="off" placeholder="输入搜以前的商家，或直接填新的"><div class="combo-list" id="merchantList"></div></div></div>'
                f'<div id="fieldMember" style="display:none"><select name="member" style="display:none">{mopts}</select><div class="chips" id="memberChips"></div>'
                '<div id="memberSheet" class="sheet" style="display:none"><div class="sheet-box"><div class="sheet-head"><b>选择使用人</b><input id="memberSearch" placeholder="搜索"><a class="btn" href="/settings/members">管理</a></div><div class="chips" id="memberAllList"></div></div></div></div>'
                f'<div class="full" id="merchantChipsWrap" style="display:none"><div class="chips" id="merchantChips">{merch_chips}</div>{merch_sheet}</div>'
                f'<input type="hidden" id="tags" name="tags" value="{esc(" ".join(r.get("tags") or []))}">'
                f'<div class="full" id="tagsChipsWrap" style="display:none"><div class="chips" id="tagsChips">{tags_chips}</div></div>'
                '</div>'
                f'<div class="full" id="fieldReimburse" style="display:none"><div class="chips" id="reimburseChips">'
                + "".join(f'<button type="button" class="chip cat-cell{" on" if v == _rv else ""}" data-v="{v}">{lbl}</button>'
                          for v, lbl in ((0, "非报销"), (1, "待报销"), (2, "已报销")))
                + f'</div></div><div style="display:none"><label>报销状态</label><select name="reimburse">{ropts}</select></div></div></details>'
                + _attach_add_block()
                + '<div class="card" id="noteTabsHome" style="display:none"></div>'
                + _kb_dock + cat_js)

    def _add_form(self, recs, get):
        ledger = get("ledger", default_ledger())
        if ledger == ALL_LEDGERS:
            ledger = default_ledger()
        pre = {}
        _cont = get("cont", "") == "1"  # 保存并继续回来：只保留 URL 带的类型/账户/成员/类别
        _last = None if _cont else max((x for x in recs if x["type"] == "支出"), key=lambda x: x["ts"], default=None)
        if _last:
            pre = {"cat1": _last.get("cat1", ""), "cat2": _last.get("cat2", ""), "account": _last.get("account", ""), "member": _last.get("member", DEFAULT_MEMBER), "merchant": _last.get("merchant", "")}
            # 上一笔没填类别时，类别预填回退到最近一笔有类别的支出，避免"选择类别"与空类别传染
            if not pre["cat2"]:
                _lc = max((x for x in recs if x["type"] == "支出" and x.get("cat2")), key=lambda x: x["ts"], default=None)
                if _lc:
                    pre["cat1"] = _lc.get("cat1", "")
                    pre["cat2"] = _lc.get("cat2", "")
        _rf = get("refund_of", "")
        _is_refund = False
        if _rf:
            _orig = next((x for x in recs if x["uuid"] == _rf), None)
            if _orig and _orig["type"] == "支出" and not is_refund(_orig):
                _is_refund = True
                ledger = _orig.get("ledger", ledger) or default_ledger()
                _note = _orig.get("note", "")
                _amount = _orig.get("amount", "")
                pre = {"type": "支出", "refund_of": _rf,
                       "amount": "",
                       "cat1": _orig.get("cat1", ""), "cat2": _orig.get("cat2", ""),
                       "account": _orig.get("account", ""), "member": _orig.get("member", DEFAULT_MEMBER),
                       "merchant": _orig.get("merchant", ""), "tags": _orig.get("tags") or [],
                       "note": ("退款：" + _note) if _note else "退款"}
            else:
                # 退款只针对支出；收入/转账等点了不套用最近支出默认值，避免误记
                pre = {"type": "支出"}
        else:
            # URL 预填：type/account/account2/amount/cat1/cat2（信用卡看板「还款」跳转账页、默认转账类别）
            for _k in ("type", "account", "account2", "amount", "cat1", "cat2", "member", "merchant"):
                _v = get(_k, "")
                if _v:
                    pre[_k] = _v  # URL 显式指定优先（如账户页「记一笔」带账户）
            # URL 指定了与上一笔不同的类别/类型且没带商家：上一笔商家不跟过来
            if not get("merchant", "") and (get("cat2", "") or get("type", "")):
                _lc1 = (_last or {}).get("cat1", "")
                _lc2 = (_last or {}).get("cat2", "")
                if get("type", "支出") != "支出" or (get("cat2", "") and (pre.get("cat1", "") != _lc1 or pre.get("cat2", "") != _lc2)):
                    pre["merchant"] = ""
        body = (saved_toast(recs, get("saved", ""))
                + '<form method="post" action="/add" id="addForm" enctype="multipart/form-data">'
                + self._form_fields(recs, pre, mode="add") +
                '<div style="text-align:right;margin-top:8px">'
                '<button type="button" id="clearDefaultsBtn" class="btn btn-ghost btn-sm" style="width:auto;padding:6px 14px">清空默认</button></div>'
                '</form>')
        self._send(page("记退款" if _is_refund else "记一笔", "", body, tab="add",
                        ledger_html=ledger_select(recs, ledger, attrs=' form="addForm"')))

    def _record_detail(self, recs, get):
        uid = get("id", "")
        r = next((x for x in recs if x["uuid"] == uid), None)
        if not r:
            self._send(page("明细", "", '<div class="empty">找不到这笔记录</div>'))
            return
        _cls, sign = amt_cls_sign(r)
        _a1, _a2 = ("转出账户", "转入账户") if effective_type(r) in ("转账","借出","还款") else (("转入账户", "转出账户") if effective_type(r) in ("借入","收款") else ("账户", "账户2"))
        rows = [("时间", r["ts"][:16]), ("账本", r.get("ledger","")), (_a1, r.get("account","")), (_a2, r.get("account2") or ""),
                ("使用人", r.get("member","")), ("商家", r.get("merchant","") or "无商家"),
                ("报销", reimburse_label(r) or "非报销"),
                ("标签", " ".join(r.get("tags") or [])), ("备注", r.get("note","") or "无备注")]
        # 利息关联标明：利息行显示关联主记录，主记录显示关联利息行（移类别也认）
        _int_html = ""
        _imain = interest_main(recs, r)
        if r.get("interest_of"):
            if _imain:
                _main_amt = (f'本金 ¥0.00 利息 ¥{money(abs(_imain.get("interest") or 0))}'
                             if is_zero_interest_main(_imain)
                             else f'¥{money(_imain["amount"])}')
                _int_html = ('<div class="card"><b>利息</b> <span class="muted">关联主记录：</span>'
                             f'<a href="/record?id={quote(_imain["uuid"])}">'
                             f'{esc(effective_type(_imain))} {esc(cat_label(_imain))} '
                             f'{_main_amt} {esc(_imain["ts"][:10])}</a></div>')
            else:
                _int_html = ('<div class="card"><b>利息</b> '
                             '<span class="muted">关联的原借贷记录已迁移/删除，这笔利息独立保留</span></div>')
        _ilinked = linked_interest(recs, r)
        if _ilinked:
            _int_html += ('<div class="card"><b>关联利息</b> ' + "；".join(
                f'<a href="/record?id={quote(x["uuid"])}">{esc(x["ts"][:10])} '
                f'{esc(cat_label(x))} ¥{money(x["amount"])}</a>'
                for x in _ilinked) + '</div>')
        # 关联本金双向互看：0 主记录/还款/收款 -> 原借入/借出；
        # 利息行经 0 主记录 -> 原本金；本金 -> 挂着的还款/只还利息记录
        _prin = principal_record(recs, r)
        if _prin is None and _imain is not None:
            _prin = principal_record(recs, _imain)
        if _prin is not None:
            _int_html += ('<div class="card"><b>关联本金</b> '
                          f'<a href="/record?id={quote(_prin["uuid"])}">'
                          f'{esc(effective_type(_prin))} ¥{money(_prin["amount"])} '
                          f'{esc(_prin["ts"][:10])} {esc(loan_counterparty(_prin))}</a></div>')
        _plinked = linked_principal_records(recs, r)
        if _plinked:
            def _plabel(x):
                if is_zero_interest_main(x):
                    return (f'{esc(x["ts"][:10])} {esc(effective_type(x))} '
                            f'利息 ¥{money(abs(x.get("interest") or 0))}')
                _s = f'{esc(x["ts"][:10])} {esc(effective_type(x))} ¥{money(x["amount"])}'
                if x.get("interest"):
                    _s += f' 利息 ¥{money(abs(x["interest"]))}'
                return _s
            _int_html += ('<div class="card"><b>关联还款/利息</b> ' + "；".join(
                f'<a href="/record?id={quote(x["uuid"])}">{_plabel(x)}</a>'
                for x in _plinked) + '</div>')
        if r.get("interest") is not None:
            rows.insert(2, ("利息", f"¥{money(r['interest'])}"))
        _disp_amt = abs(r.get("interest") or 0) if is_zero_interest_main(r) else r["amount"]
        if is_zero_interest_main(r):
            rows.insert(2, ("本金", "¥0.00"))
        body = (f'<div class="card"><div style="display:flex;justify-content:space-between;align-items:center">'
                f'<b class="amt-cat-title {_cls}" style="font-size:18px">{esc(cat_label(r))}</b>'
                f'<b class="amt-{_cls}" style="font-size:26px">{sign}{money(_disp_amt)}</b></div></div>'
                '<div class="card">' + "".join(
                    f'<div style="display:flex;justify-content:space-between;padding:10px 0;border-bottom:1px solid var(--line)">'
                    f'<span>{k}</span><span class="muted">{esc(v)}</span></div>' for k, v in rows if v) + '</div>'
                + _int_html
                + _render_attachments(r.get("attachments", []), detail=True)
                + history_card(r, f"/record?id={uid}")
                + '<div class="detail-actions-spacer"></div>'
                + f'<div class="form-actions detail-actions">'
                f'<a class="btn btn-danger btn-sm" style="flex:1" href="/delete?id={uid}">删除</a>'
                + (f'<a class="btn btn-ghost btn-sm" style="flex:1" href="/add?refund_of={uid}&ledger={quote(r["ledger"])}">退款</a>' if r["type"] == "支出" and not is_refund(r) else '')
                + '<button type="button" class="btn btn-ghost btn-sm" style="flex:1" '
                  'onclick="document.getElementById(\'migSheet\').style.display=\'block\'">迁移</button>'
                + f'<a class="btn btn-sm" style="flex:1;text-align:center" href="/edit?id={uid}">编辑</a>'
                + f'<a class="btn btn-ghost btn-sm" style="flex:1;text-align:center" href="/edit?id={uid}&copy=1">复制</a>'
                f'<a class="btn btn-ghost btn-sm" style="flex:1" href="javascript:history.back()">返回</a></div>')
        # 迁移小窗：只选新账本，点选即迁移（改账户直接编辑，不在这里）
        _mig_rows = ""
        for _l in all_ledger_names(recs):
            if _l == r.get("ledger", ""):
                _mig_rows += (f'<div class="hist-row"><div class="hm">{esc(_l)}'
                              '<span class="muted">（当前账本）</span></div></div>')
            else:
                _mig_rows += ('<form method="post" action="/record/migrate">'
                              f'<input type="hidden" name="id" value="{esc(uid)}">'
                              f'<input type="hidden" name="ledger" value="{esc(_l)}">'
                              '<button type="submit" class="btn-outline" '
                              f'style="width:100%;text-align:left;margin:4px 0">{esc(_l)}</button></form>')
        body += ('<div id="migSheet" class="sheet" style="display:none" '
                 'onclick="if(event.target===this)this.style.display=\'none\'">'
                 '<div class="sheet-box"><div class="sheet-head"><b>迁移到账本</b>'
                 '<button type="button" class="btn btn-ghost btn-sm" style="margin-left:auto" '
                 'onclick="document.getElementById(\'migSheet\').style.display=\'none\'">取消</button></div>'
                 + _mig_rows + '</div></div>')
        self._send(page(effective_type(r), r["ledger"], body, tab="month"))

    def _record_migrate(self, recs, get):
        """迁移这笔（直达链接兜底）：只选新账本，点选即迁移。"""
        uid = get("id", "")
        r = next((x for x in recs if x["uuid"] == uid), None)
        if not r:
            self._send(page("迁移", "", '<div class="empty">找不到这笔记录</div>'))
            return
        rows = ""
        for _l in all_ledger_names(recs):
            if _l == r.get("ledger", ""):
                rows += (f'<div class="hist-row"><div class="hm">{esc(_l)}'
                         '<span class="muted">（当前账本）</span></div></div>')
            else:
                rows += ('<form method="post" action="/record/migrate">'
                         f'<input type="hidden" name="id" value="{esc(uid)}">'
                         f'<input type="hidden" name="ledger" value="{esc(_l)}">'
                         '<button type="submit" class="btn-outline" '
                         f'style="width:100%;text-align:left;margin:4px 0">{esc(_l)}</button></form>')
        body = (f'<div class="card"><b>{esc(cat_label(r))}</b> '
                f'<span class="muted">{r["ts"][:16]} · ¥{money(r["amount"])}</span></div>'
                '<div class="card"><h3>迁移到账本</h3>' + rows + '</div>'
                f'<div class="form-actions"><a class="btn btn-ghost btn-sm" '
                f'style="flex:1;text-align:center" href="/record?id={esc(uid)}">返回详情</a></div>')
        self._send(page("迁移这笔", "", body, tab="month"))

    def _record_migrate_post(self, recs, get):
        """只迁账本（改账户直接编辑）；变更记入 history。"""
        uid = get("id", "")
        r = next((x for x in recs if x["uuid"] == uid), None)
        if not r:
            self._redirect("/month")
            return
        _led = get("ledger")
        if _led and _led in all_ledger_names(recs) and _led != r.get("ledger", ""):
            new = dict(r, ledger=_led, updated_at=now_str())
            append_record(new)
            # 0 本金+利息成对迁移账本，不拆对
            _pair = linked_interest(recs, r)
            _im = interest_main(recs, r)
            if _im and is_zero_interest_main(_im):
                _pair = _pair + [_im]
            for _x in _pair:
                if _x.get("ledger") != _led:
                    append_record(dict(_x, ledger=_led, updated_at=now_str()))
        self._redirect("/record?id=" + quote(uid))

    def _edit_form(self, recs, get):
        uid = get("id", "")
        r = next((x for x in recs if x["uuid"] == uid), None)
        if not r:
            self._send(page("改一笔", "", '<div class="empty">找不到这笔记录</div>'))
            return
        # 0 本金+利息成对操作：编辑利息行进借贷页改主记录（本金+利息）
        _imain0 = interest_main(recs, r)
        if _imain0 and is_zero_interest_main(_imain0):
            _cp = "&copy=1" if get("copy", "") == "1" else ""
            self._redirect(f"/edit?id={quote(_imain0['uuid'])}{_cp}")
            return
        _is_copy = get("copy", "") == "1"
        extra = ""
        # 复制模式：完整复用编辑表单，保存时走 /add 新建副本；不显示退款入口
        if not _is_copy and r["type"] == "支出" and not is_refund(r):
            extra = (f'<p><a class="btn" href="/add?refund_of={esc(r["uuid"])}'
                     f'&ledger={quote(r["ledger"])}">为这笔记一笔退款</a></p>')
        att = "" if _is_copy else _render_attachments(r.get("attachments", []), detail=False, with_remove=True)
        # 修改保存后回到来时的页面（列表/搜索/详情）；拿不到就回记录详情
        back = get("back", "")
        if not back:
            _ref = self.headers.get("Referer") or ""
            if _ref:
                try:
                    _sp = urlparse(_ref)
                    if _sp.path.startswith("/"):
                        back = _sp.path + (("?" + _sp.query) if _sp.query else "")
                except Exception:
                    back = ""
        _act = "/add" if _is_copy else "/edit"
        _id_field = "" if _is_copy else f'<input type="hidden" name="id" value="{esc(uid)}">'
        _title = "复制一笔" if _is_copy else "改一笔"
        _btn = "保存副本" if _is_copy else "保存修改"
        _src = ""
        if _is_copy:
            _ts = r.get("ts", "")
            _md = f"{int(_ts[5:7])}月{int(_ts[8:10])}日" if len(_ts) >= 10 else ""
            _cat = r.get("cat2") or r.get("cat1") or ""
            if r.get("cat1") and r.get("cat2") and r["cat1"] != r["cat2"]:
                _cat = r["cat1"] + "·" + r["cat2"]
            _src = (f'<div class="copy-src">复制自 {_md} {esc(_cat)} '
                    f'¥{money(r["amount"])} · 日期已改现在 · 附件不带 · 报销已重置</div>')
            _foot = ""
        else:
            _foot = ('<div style="text-align:center;margin-top:10px">'
                     f'<a class="btn btn-danger btn-sm" href="/delete?id={esc(uid)}">删除这笔</a></div>')
        # 复制：字段预填原笔，日期改当前时间、报销重置非报销、附件不带，保存走 /add 新建不改原笔
        _form_r = dict(r, ts="", reimburse=0) if _is_copy else r
        body = (f'<form method="post" action="{_act}" id="editForm" enctype="multipart/form-data">'
                f'{_id_field}'
                f'<input type="hidden" name="back" value="{esc(back)}">'
                + _src + extra
                + self._form_fields(recs, _form_r, mode="copy" if _is_copy else "edit")
                + att
                + _foot + '</form>')
        self._send(page(_title, "", body, tab="add",
                        ledger_html=ledger_select(recs, r["ledger"], attrs=' form="editForm"')))

    def _delete(self, recs, get):
        """删除确认页。不能用 JS confirm()：APK 的 WebView 没接 onJsConfirm，
        confirm() 会直接返回 false 且不弹窗，点删除就没反应。改服务端确认页，
        确认后 POST /delete 才真正删除（进回收站可恢复）。"""
        uid = get("id", "")
        r = next((x for x in recs if x["uuid"] == uid), None)
        if not r:
            self._redirect("/month")
            return
        sign = "−" if effective_type(r) in ("支出", "借出", "还款") and not is_refund(r) else \
            ("+" if effective_type(r) in ("收入", "收款", "借入") or is_refund(r) else "")
        acct = r.get("account", "") + ((" → " + r["account2"]) if r.get("account2") else "")
        rows = [("类别", cat_label(r)), ("金额", f"{sign}¥{money(r['amount'])}"),
                ("时间", r["ts"][:16]), ("账户", acct), ("账本", r["ledger"]),
                ("商家", r.get("merchant", "")), ("备注", r.get("note", ""))]
        # 报销款收入带 reimburse_of 关联时，删除前问是否把原支出恢复为待报销
        linked = reimburse_linked(recs, r)
        _ilinked = linked_interest(recs, r)
        _imain = interest_main(recs, r)
        detail = "".join(
            f'<div style="display:flex;justify-content:space-between;padding:10px 0;'
            f'border-bottom:1px solid var(--line)"><span>{k}</span>'
            f'<span class="muted">{esc(v)}</span></div>'
            for k, v in rows if v)
        _zero_pair = is_zero_interest_main(r) or \
            bool(_imain and is_zero_interest_main(_imain))
        if _zero_pair and (_ilinked or _imain):
            _q = ("这笔是 0 本金 + 利息成对记录"
                  f"（本金 ¥0.00、利息 ¥{money(abs((r if is_zero_interest_main(r) else _imain).get('interest') or 0))}），"
                  "删除时两条一起删除。")
            body = ('<div class="card"><h3>删掉这笔？</h3>'
                    f'<p>{_q}</p>'
                    '<p class="muted">删除后进回收站，可在设置→回收站恢复（成对恢复）。</p>'
                    + detail + '</div>'
                    f'<form method="post" action="/delete">'
                    f'<input type="hidden" name="id" value="{esc(uid)}">'
                    f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    '<div class="form-actions" style="display:flex;gap:8px;flex-wrap:wrap">'
                    '<button type="submit" name="interest_action" value="both" '
                    'class="danger" style="flex:1">成对一起删除</button>'
                    f'<a class="btn btn-ghost btn-sm" style="flex:1" '
                    f'href="/record?id={esc(uid)}">取消删除</a>'
                    '</div></form>')
        elif _ilinked or _imain:
            if _ilinked:
                _q = (f"这笔是借贷主记录，关联 {len(_ilinked)} 笔利息"
                      f"（合计 ¥{money(sum(dec(x['amount']) for x in _ilinked))}）。"
                      "只删主记录的话利息保留并解除关联；也可以一起删除。")
                _keep_label, _both_label = "只删主记录，保留利息", "主记录和利息一起删"
            else:
                _paired = r.get("ts") == _imain.get("ts")
                _q = (f"这笔是利息，关联主记录 {effective_type(_imain)} "
                      f"¥{money(_imain['amount'])} {esc(_imain['ts'][:10])}。"
                      + ("只删利息的话解除关联、主记录利息清零；也可以一起删除。"
                         if _paired else
                         "只删利息的话解除关联，本金记录保留；也可以一起删除。"))
                _keep_label, _both_label = "只删利息，保留主记录", "利息和主记录一起删"
            body = ('<div class="card"><h3>删掉这笔？</h3>'
                    f'<p>{_q}</p>'
                    '<p class="muted">删除后进回收站，可在设置→回收站恢复。</p>'
                    + detail + '</div>'
                    f'<form method="post" action="/delete">'
                    f'<input type="hidden" name="id" value="{esc(uid)}">'
                    f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    '<div class="form-actions" style="display:flex;gap:8px;flex-wrap:wrap">'
                    '<button type="submit" name="interest_action" value="keep" '
                    f'style="flex:1">{_keep_label}</button>'
                    '<button type="submit" name="interest_action" value="both" '
                    f'class="danger" style="flex:1">{_both_label}</button>'
                    f'<a class="btn btn-ghost btn-sm" style="flex:1" '
                    f'href="/record?id={esc(uid)}">取消删除</a>'
                    '</div></form>')
        elif linked:
            total = sum(dec(x["amount"]) for x in linked)
            body = ('<div class="card"><h3>删掉这笔报销收入？</h3>'
                    f'<p>删除这笔报销收入后，原来已报销的 {len(linked)} 笔支出'
                    f'（合计 ¥{money(total)}）要恢复为待报销吗？'
                    '不恢复的话，它们会保持已报销状态，待报销列表里不会再出现。</p>'
                    '<p class="muted">删除后进回收站，可在设置→回收站恢复。</p>'
                    + detail + '</div>'
                    f'<form method="post" action="/delete">'
                    f'<input type="hidden" name="id" value="{esc(uid)}">'
                    f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    '<div class="form-actions" style="display:flex;gap:8px;flex-wrap:wrap">'
                    '<button type="submit" name="restore_reimburse" value="1" '
                    'style="flex:1">恢复为待报销</button>'
                    '<button type="submit" name="restore_reimburse" value="0" '
                    'class="danger" style="flex:1">保持已报销</button>'
                    f'<a class="btn btn-ghost btn-sm" style="flex:1" '
                    f'href="/record?id={esc(uid)}">取消删除</a>'
                    '</div></form>')
        else:
            body = ('<div class="card"><h3>删掉这笔？</h3>'
                    '<p class="muted">删除后进回收站，可在设置→回收站恢复。</p>'
                    + detail + '</div>'
                    f'<form method="post" action="/delete">'
                    f'<input type="hidden" name="id" value="{esc(uid)}">'
                    f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                    '<div class="form-actions" style="display:flex;gap:8px">'
                    f'<a class="btn btn-ghost btn-sm" style="flex:1" '
                    f'href="/record?id={esc(uid)}">取消</a>'
                    '<button type="submit" class="danger" style="flex:1">确认删除</button>'
                    '</div></form>')
        self._send(page("删除确认", r["ledger"], body, tab="month"))

    def _delete_post(self, recs, get):
        try:
            check_confirm_token(get("confirm_token"))
        except ValueError as _ex:
            self._bad_request(str(_ex))
            return
        uid = get("id", "")
        r = next((x for x in recs if x["uuid"] == uid), None)
        if r:
            # 选「恢复为待报销」：关联原支出 reimburse 2→1，再删收入；
            # 选「保持已报销」只删收入。旧报销收入无关联，不受影响。
            # 利息关联删除：both 一起删；keep 保留对方并解除关联
            # （删主保留利息行清 interest_of；删利息主记录 interest 清零）
            _ia = get("interest_action", "keep")
            _ilinked = linked_interest(recs, r)
            _imain = interest_main(recs, r)
            if is_zero_interest_main(r) or (_imain and is_zero_interest_main(_imain)):
                _ia = "both"  # 0 本金+利息成对删除，不单独留一条
            if _ia == "both":
                for x in _ilinked:
                    append_record(dict(x, deleted=True, updated_at=now_str()))
                if _imain:
                    append_record(dict(_imain, deleted=True, updated_at=now_str()))
            else:
                for x in _ilinked:
                    append_record(dict(x, interest_of=None, updated_at=now_str()))
                if _imain and r.get("ts") == _imain.get("ts"):
                    # 同时间配对利息删掉才清主记录镜像；分期历史利息只解除关联
                    append_record(dict(_imain, interest=None, updated_at=now_str()))
            if get("restore_reimburse", "") == "1":
                for x in reimburse_linked(recs, r):
                    nr = dict(x)
                    nr["reimburse"] = 1
                    nr["updated_at"] = now_str()
                    append_record(nr)
            tomb = dict(r)
            tomb["deleted"] = True
            tomb["updated_at"] = now_str()
            append_record(tomb)
            audit_log("delete", f"删除记录 {uid}（进回收站）")
            self._redirect(f"/month?ledger={quote(r['ledger'])}&ym={r['ts'][:7]}")
        else:
            self._redirect("/month")

    def _space_export(self, get):
        sid = get("space_id", CURRENT_SPACE_ID)
        try:
            data, name = export_space_bytes(sid)
        except Exception as _ex:
            self._redirect("/settings/spaces?err=" + quote("导出失败：" + str(_ex)))
            return
        fname = f"记账空间_{_safe_filename(name)}_{datetime.now().strftime('%Y%m%d')}.zip"
        q = "space_id=" + quote(sid)
        if get("save"):
            out_dir = os.path.join(HERE, "exports")
            os.makedirs(out_dir, exist_ok=True)
            out_path = os.path.join(out_dir, fname)
            with open(out_path, "wb") as f:
                f.write(data)
            body = (f'<div class="hero"><div class="k">空间导出完成</div>'
                    f'<div class="big" style="font-size:20px">{esc(fname)}</div>'
                    f'<div class="sub">已保存到同步文件夹 exports 目录，手机同步后在记账文件夹的 exports 里找。'
                    f'包里含 config 和全部记录，同步密码不进包。</div>'
                    f'<div class="note">{esc(out_path)}</div></div>'
                    f'<p><a class="btn" href="/settings/spaces/export?{q}">直接下载</a> '
                    f'<a class="btn" href="/settings/spaces">返回记账空间管理</a></p>')
            self._send(page("导出记账空间", "", body, tab="settings"))
            return
        if get("page"):
            body = (f'<div class="hero"><div class="k">导出记账空间</div>'
                    f'<div class="big" style="font-size:20px">{esc(fname)}</div>'
                    f'<div class="sub">整套空间打包（config + 全部记录），可在另一台设备导入为新空间。</div>'
                    f'<div class="note">App 内点直接下载没反应时，用保存到同步文件夹。</div></div>'
                    f'<p><a class="btn" href="/settings/spaces/export?{q}">直接下载</a> '
                    f'<a class="btn" href="/settings/spaces/export?save=1&{q}">保存到同步文件夹</a></p>'
                    f'<p><a class="btn" href="/settings/spaces">返回记账空间管理</a></p>')
            self._send(page("导出记账空间", "", body, tab="settings"))
            return
        self._send(data, "application/zip", fname)

    def _export(self, recs, get):
        scope = get("scope", "month")
        ledger = get("ledger", "")
        ym = get("ym", "")
        if scope == "search":
            rows, _sp = search_filter(recs, get)
            rows = sorted(rows, key=lambda r: r["ts"])
            by_uuid = {r["uuid"]: r for r in recs}
            data = write_xlsx([EXPORT_HEADERS] + [record_to_row(r, by_uuid) for r in rows], EXPORT_HEADERS)
            _tag = _sp["q"] or "搜索结果"
            name = f"记账导出_{_tag}.xlsx"
            _qs = "&".join(f"{k}={quote(str(v))}" for k, v in
                           (("q", _sp["q"]), ("type", _sp["type"]), ("start", _sp["start"]),
                            ("end", _sp["end"]), ("ledger", _sp["ledger"]), ("rb", _sp["rb"]),
                            ("cat", _sp["cat_raw"]), ("ent", _sp["ent_raw"])) if v)
            if _sp["refund_only"]: _qs += "&refund=1"
            if _sp["no_refund"]: _qs += "&norefund=1"
            if _sp["stats_excl"]: _qs += "&statsexcl=1"
            if _sp["attach_only"]: _qs += "&attach=1"
            q = f"scope=search&{_qs}"
            return self._export_page(data, name, len(rows), q, get)
        rows = recs
        if ledger:
            rows = [r for r in rows if r["ledger"] == ledger]
        _rs, _re = get("start", ""), get("end", "")
        if scope == "month" and ym:
            rows = [r for r in rows if r["ts"].startswith(ym)]
        elif scope == "range" and _rs and _re:
            rows = [r for r in rows if _rs <= r["ts"][:10] <= _re]
        rows = sorted(rows, key=lambda r: r["ts"])
        by_uuid = {r["uuid"]: r for r in recs}
        data = write_xlsx([EXPORT_HEADERS] + [record_to_row(r, by_uuid) for r in rows], EXPORT_HEADERS)
        _tag = f"{_rs}~{_re}" if scope == "range" and _rs else (ym or "全部")
        name = f"记账导出_{ledger or '全部'}_{_tag}.xlsx"
        q = f"scope={scope}&ledger={quote(ledger)}&ym={ym}&start={_rs}&end={_re}"
        return self._export_page(data, name, len(rows), q, get)

    def _export_page(self, data, name, nrows, q, get):
        if get("save"):
            out_dir = os.path.join(HERE, "exports")
            os.makedirs(out_dir, exist_ok=True)
            out_path = os.path.join(out_dir, name)
            with open(out_path, "wb") as f:
                f.write(data)
            body = (f'<div class="hero"><div class="k">导出完成</div>'
                    f'<div class="big" style="font-size:20px">{esc(name)}</div>'
                    f'<div class="sub">{nrows} 笔，已保存到同步文件夹 exports 目录，'
                    f'手机同步后在记账文件夹的 exports 里找。</div>'
                    f'<div class="note">{esc(out_path)}</div></div>'
                    f'<div class="top-actions export-actions"><a class="btn" href="/export?{q}">直接下载</a>'
                    f'<a class="btn btn-outline" href="/month">返回明细</a></div>')
            self._send(page("导出 Excel", "", body, tab="month"))
            return
        if get("page"):
            body = (f'<div class="hero"><div class="k">导出 Excel</div>'
                    f'<div class="big" style="font-size:20px">{esc(name)}</div>'
                    f'<div class="sub">{nrows} 笔</div>'
                    f'<div class="note">App 内点直接下载没反应时，用保存到同步文件夹，'
                    f'同步后到记账文件夹 exports 里打开。</div></div>'
                    f'<div class="top-actions export-actions"><a class="btn" href="/export?{q}">直接下载</a>'
                    f'<a class="btn" href="/export?save=1&{q}">保存到同步文件夹</a>'
                    f'<a class="btn btn-outline" href="/month">返回明细</a></div>')
            self._send(page("导出 Excel", "", body, tab="month"))
            return
        self._send(data, "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet", name)

    def _read_upload(self):
        """只取第一个文件字段的 bytes（导入空间/同步包用），复用精确切分与 body 上限。"""
        ctype = self.headers.get("Content-Type") or ""
        raw = self._read_body()
        if "multipart/form-data" not in ctype:
            return raw
        boundary = _multipart_boundary(ctype)
        if not boundary:
            self._bad_request("multipart 缺少 boundary")
        for _nm, _fn, _ct, body in _iter_multipart(raw, boundary):
            if _fn is not None:
                if not _fn:
                    continue  # 没选文件时浏览器发空文件名，不算上传
                if not _safe_upload_name(_fn):
                    self._bad_request("上传文件名不合法")
                return body
        return b""

    def _read_multipart(self):
        """完整 multipart 解析：返回 (form_fields_dict, list_of_file_dicts)。
        每个 file dict: {name, filename, content_type, bytes}。"""
        ctype = self.headers.get("Content-Type") or ""
        raw = self._read_body()
        fields, files = {}, []
        if "multipart/form-data" not in ctype:
            # 普通 form
            for k, v in parse_qs(raw.decode("utf-8", errors="replace")).items():
                fields[k] = v[0]
            return fields, files
        boundary = _multipart_boundary(ctype)
        if not boundary:
            self._bad_request("multipart 缺少 boundary")
        for nm, fn, ct, body in _iter_multipart(raw, boundary):
            if fn is None:
                fields[nm] = body.decode("utf-8", errors="replace")
            elif not fn:
                continue  # 没选附件时浏览器发空文件名，跳过不报错
            elif not _safe_upload_name(fn):
                self._bad_request("上传文件名不合法")
            elif len(body) > MAX_BODY:
                self._bad_request("单个附件过大")
            else:
                files.append({"name": nm, "filename": fn,
                              "content_type": ct, "bytes": body})
        return fields, files


    def _history_restore_confirm_page(self, form, get, recs, cid=""):
        """变更撤销/恢复的确认页（GET /settings/confirm?cid=…）。
        第一次 POST 只暂存表单并 303 跳到这里，确认页是 GET；
        执行完按返回落到这里时 pending 已 done，GET 处理会跳回来源页，
        不会回到 POST 页面报 ERR_CACHE_MISS。缺失实体选择页同理。"""
        _items = form.get("items", [])
        _back = get("back", "/settings/history")
        if not _back.startswith("/") or _back.startswith("//"):
            _back = "/settings/history"
        _pend = pending_confirm(cid)
        if _pend is not None:
            _pend["back"] = _back
        _mode = get("hist_mode", "old")
        if _mode not in ("old", "undo", "to_new", "to_create"):
            _mode = "old"
        _plan, _missing = plan_history_restore(_items, _mode)
        if not _plan:
            self._redirect(_back + ("&" if "?" in _back else "?")
                           + "err=" + quote("所选变更记录已不存在，未撤销/恢复"))
            return
        _cid_input = (f'<input type="hidden" name="cid" value="{esc(cid)}">'
                      if cid else "")
        _hidden_items = "".join(
            f'<input type="hidden" name="items" value="{esc(x)}">'
            for x in _items)
        if _missing and get("confirmed") == "1":
            # 旧值实体已不存在：提示创建或选现有目标，不直接恢复
            _rows_m = ""
            for _i, _ent in enumerate(_missing):
                _kind, _ck, _parent, _name = _ent
                _label = entity_label({"kind": _kind, "cat_kind": _ck,
                                       "parent": _parent, "name": _name})
                _opts_m = ""
                if not (_kind == "category" and _ck == "transfer1"):
                    _opts_m += (f'<option value="{esc(json.dumps(["create"], ensure_ascii=False))}" selected>'
                                f'创建「{esc(_name)}」</option>')
                for _x in all_entities(recs, _kind):
                    if _kind == "category" and _x["cat_kind"] != _ck:
                        continue
                    _v = json.dumps(["use", _kind, _x["cat_kind"],
                                     _x["parent"], _x["name"]],
                                    ensure_ascii=False)
                    _opts_m += (f'<option value="{esc(_v)}">'
                                f'改用现有：{esc(entity_label(_x))}</option>')
                _opts_m += (f'<option value="{esc(json.dumps(["skip"], ensure_ascii=False))}">'
                            '跳过这条，不撤销/恢复</option>')
                _rows_m += (
                    f'<div class="hist-row"><div class="hm">'
                    f'<b>{esc(_label)}</b> 已不存在'
                    f'<input type="hidden" name="res_key_{_i}" '
                    f'value="{esc(json.dumps(list(_ent), ensure_ascii=False))}">'
                    f'<select name="res_val_{_i}" style="margin-top:6px">{_opts_m}</select>'
                    '</div></div>')
            _body_m = ('<div class="subbar"><a class="back-btn" '
                       'href="/settings/history">‹ 变更记录</a></div>'
                       '<form method="post" action="/settings/history">'
                       '<input type="hidden" name="action" value="history_restore">'
                       '<input type="hidden" name="confirmed" value="1">'
                       f'<input type="hidden" name="hist_mode" value="{esc(_mode)}">'
                       f'<input type="hidden" name="back" value="{esc(_back)}">'
                       + _cid_input + _hidden_items
                       + '<div class="card"><h3>要撤销/恢复的值已不存在</h3>'
                       '<p class="muted">下面这些账户/类别/商家等已被删除或改名，'
                       '不能直接撤销/恢复成不存在的值。请选择创建它、改用现有目标，'
                       '或跳过这条。</p>' + _rows_m + '</div>'
                       + '<div class="savebar"><button type="submit">按上面选择撤销/恢复</button></div></form>')
            self._send(page("变更记录撤销/恢复", "", _body_m, tab="settings"))
            return
        # 撤销/恢复前先确认：列清每条要撤销/恢复到的值，
        # 当前已是该值的标明不会改动
        _rows_c = ""
        for _r, _e in _plan:
            _f = _e.get("field", "")
            _cur = _r.get(_f)
            _tgt = _hist_target(_e, _mode)
            _same = "（当前已是这个值，不会改动）" if _cur == _tgt else ""
            _verb = "撤销到" if _mode == "undo" else "恢复到"
            _rows_c += (
                f'<div class="hist-row"><div class="hm">'
                f'<div class="ht">{esc(effective_type(_r))} {esc(cat_label(_r))} '
                f'¥{money(dec(_r["amount"]))} {esc(_r["ts"][:10])}</div>'
                f'{esc(HISTORY_LABELS.get(_f, _f))}：当前 '
                f'{esc(hist_val(_f, _cur))} → {_verb} '
                f'<b>{esc(hist_val(_f, _tgt))}</b>{_same}</div></div>')
        _ask = {"undo": "是否撤销此修改，回到修改前的值？",
                "to_new": "是否恢复到此值？",
                "to_create": "是否恢复到刚创建时的值？"}.get(
                    _mode, "是否撤销/恢复到所选的旧值？")
        _title_c = "确认撤销" if _mode == "undo" else "确认恢复"
        _body_c = (f'<div class="card"><h3>{_title_c}</h3>'
                   f'<p class="muted">{_ask}共 {len(_plan)} 条，'
                   '撤销/恢复本身也会记入变更记录，可再撤销。</p>'
                   + _rows_c + '</div>'
                   '<form method="post" action="/settings/history">'
                   '<input type="hidden" name="action" value="history_restore">'
                   '<input type="hidden" name="confirmed" value="1">'
                   f'<input type="hidden" name="hist_mode" value="{esc(_mode)}">'
                   f'<input type="hidden" name="back" value="{esc(_back)}">'
                   + _cid_input + _hidden_items
                   + '<div class="form-actions" style="display:flex;gap:8px">'
                   f'<a class="btn btn-ghost btn-sm" style="flex:1;text-align:center" href="{esc(_back)}">取消</a>'
                   f'<button type="submit" style="flex:1">{_title_c}</button></div></form>')
        self._send(page(_title_c, "", _body_c, tab="settings"))

    def _confirm_action_page(self, u, form, get, recs, cid=""):
        """破坏性操作的服务端确认页（GET /settings/confirm?cid=…）。
        不能用 JS confirm()：APK 的 WebView 没接 onJsConfirm，
        confirm() 直接返回 false 且不弹窗，点删除没反应。
        第一次 POST 只暂存表单并跳到这里，确认后带 confirmed=1 提交才执行；
        确认页是 GET，执行完按返回不会重提 POST（ERR_CACHE_MISS）。"""
        act = get("action")
        title, desc, btn = "确认操作", "确定要继续吗？", "确认"
        back = u.path if u.path.startswith("/settings/") else "/settings"
        try:
            if act in ("delete_entity", "rename_entity", "migrate_entity"):
                src = parse_entity(get("src", ""))
                n = entity_count(recs, src)
                back = "/settings/" + (ENTITY_SECTION.get(src["kind"]) or "other")
                _hist = (f"修改会影响所有之前的历史数据：「{src['name']}」下有 {n} 笔历史记录，"
                         f"会同时改掉这些记录（操作前自动备份）。" if n else "")
                if act == "delete_entity":
                    title, btn = "确认删除", "确认删除"
                    if n and get("target") == "__empty__":
                        desc = _hist + "将先留空再删除并放入回收站（可恢复），确定吗？"
                    elif n:
                        tgt = parse_entity(get("target", ""))
                        desc = _hist + f"将先迁移到「{tgt['name']}」再删除并放入回收站（可恢复），确定吗？"
                    else:
                        desc = f"删除「{src['name']}」并放入回收站（可恢复），确定吗？"
                elif act == "rename_entity":
                    title, btn = "确认改名", "确认改名"
                    desc = (_hist or f"「{src['name']}」下没有历史记录。") + \
                        f"改名为「{get('new_name','').strip()}」，确定吗？"
                else:
                    tgt = parse_entity(get("target", ""))
                    title, btn = "确认迁移", "确认迁移"
                    desc = _hist + f"将把 {n} 笔历史记录从「{src['name']}」迁移到「{tgt['name']}」，确定吗？"
                    back = get("return_to", "") if get("return_to", "").startswith("/settings/") else "/settings/migrate"
            elif act == "delete_space":
                sp = next((x for x in spaces_registry()["spaces"]
                           if x["id"] == get("space_id")), None)
                title, btn = "确认删除记账空间", "确认删除"
                desc = f"删除记账空间「{sp['name'] if sp else ''}」？数据目录会移到备份区，不会真删。"
                back = "/settings/spaces"
            elif act == "trash_purge":
                title, btn = "确认彻底删除", "确认彻底删除"
                desc = "彻底删除回收站里这一项？恢复不了。"
                back = "/settings/trash"
            elif act == "record_purge":
                title, btn = "确认彻底删除", "确认彻底删除"
                desc = "彻底删除这笔记录？这笔的变更记录也会一起彻底删除，恢复不了（操作前自动备份）。"
                back = "/settings/trash"
            elif act == "record_restore":
                title, btn = "确认恢复", "确认恢复"
                _r = next((x for x in load_deleted_records()
                           if x["uuid"] == get("record_id", "")), None)
                _linked = reimburse_linked(recs, _r, status=1) if _r else []
                _total = sum(dec(x["amount"]) for x in _linked)
                desc = (f"恢复这笔报销收入后，原来待报销的 {len(_linked)} 笔支出"
                        f"（合计 ¥{money(_total)}）会变回已报销，确定吗？")
                back = "/settings/trash"
            elif act == "restore_defaults":
                title, btn = "恢复默认类别", "确认恢复"
                desc = "恢复默认类别？只改类别配置，不动历史记录。"
                back = "/settings/cats"
            elif act == "clear_custom":
                title, btn = "清除自加类别", "确认清除"
                desc = "清除自加类别？只保留自带类别，不动历史记录。"
                back = "/settings/cats"
            elif act == "clean_orphan_attach":
                _st = attachment_stats(recs)
                title, btn = "确认清理孤儿附件", "确认清理"
                desc = (f"删除 {len(_st['orphans'])} 个没有记录引用的附件文件"
                        f"（释放 {_fmt_bytes(_st['orphan_size'])}）？只删文件，不动记录，删了恢复不了。")
                back = "/settings/attach"
        except Exception:
            pass
        _pend = pending_confirm(cid)
        if _pend is not None:
            _pend["back"] = back
        hidden = "".join(
            f'<input type="hidden" name="{esc(k)}" value="{esc(v)}">'
            for k, vals in form.items() if k not in ("confirm_token", "confirmed")
            for v in vals)
        body = ('<div class="card"><h3>' + esc(title) + '</h3>'
                '<p class="muted">' + esc(desc) + '</p></div>'
                f'<form method="post" action="{esc(u.path)}">{hidden}'
                + (f'<input type="hidden" name="cid" value="{esc(cid)}">' if cid else "")
                + f'<input type="hidden" name="confirm_token" value="{new_confirm_token()}">'
                '<input type="hidden" name="confirmed" value="1">'
                '<div class="form-actions" style="display:flex;gap:8px">'
                f'<a class="btn btn-ghost btn-sm" style="flex:1" href="{esc(back)}">取消</a>'
                f'<button type="submit" class="danger" style="flex:1">{esc(btn)}</button>'
                '</div></form>')
        self._send(page(title, "", body, tab="settings"))

    @_serialized
    def do_POST(self):
        maybe_reload_config()
        recs = load_records()
        u = urlparse(self.path)
        if u.path == "/settings/spaces/import":
            try:
                _sid, _name, _cnt, _note = import_space_bytes(self._read_upload())
                _msg = f"已导入记账空间「{_name}」（{_cnt} 笔，未切换）"
                if _note:
                    _msg += "。" + _note
                self._redirect("/settings/spaces?msg=" + quote(_msg))
            except Exception as _ex:
                self._redirect("/settings/spaces?err=" + quote("导入失败：" + str(_ex)))
            return
        if u.path == "/sync/import":
            try:
                meta, incoming = parse_package(self._read_upload())
                if meta.get("space_id") not in (None, CURRENT_SPACE_ID):
                    raise ValueError("这个同步包属于其他记账空间（"
                                     + str(meta.get("space_name") or meta.get("space_id"))
                                     + "），先切换到那个空间再导入")
                st = merge_records(incoming, source="手动导入")
                _msg = (f"导入合并完成：新增 {st['added']}、更新 {st['updated']}、"
                        f"删除 {st['deleted']}、忽略 {st['ignored']}、冲突 {st['conflicts']}")
                self._redirect("/settings/sync?msg=" + quote(_msg))
            except Exception as _ex:
                self._redirect("/settings/sync?err=" + quote("导入失败：" + str(_ex)))
            return
        # /add /edit 是 multipart（带附件），表单体只能读一次：
        # 这里先读掉的话后面 _read_multipart 读不到数据会挂住，保存不了。
        form = {} if u.path in ("/add", "/edit") else self._read_form()
        get = lambda k, d="": form.get(k, [d])[0]
        if u.path == "/delete":
            self._delete_post(recs, get)
            return
        if u.path == "/record/migrate":
            self._record_migrate_post(recs, get)
            return
        # 破坏性操作先走服务端确认页（JS confirm 在 APK WebView 里没反应）
        # 回收站恢复报销收入且有关联待报销支出时，也先确认（会变回已报销）
        _rb_restore = False
        if get("action") == "record_restore" and get("confirmed") != "1":
            _dr = next((x for x in load_deleted_records()
                        if x["uuid"] == get("record_id", "")), None)
            _rb_restore = bool(_dr and reimburse_linked(recs, _dr, status=1))
        if (u.path == "/settings" or u.path.startswith("/settings/")) \
                and (get("action") in ("delete_entity", "rename_entity",
                                      "migrate_entity", "trash_purge",
                                      "record_purge", "delete_space",
                                      "restore_defaults", "clear_custom",
                                      "clean_orphan_attach")
                     or _rb_restore) \
                and get("confirmed") != "1":
            # PRG：暂存表单后 303 跳 GET 确认页，历史里不留 POST 页面，
            # 执行完按返回不会重提 POST（WebView ERR_CACHE_MISS）
            _cid = new_pending_confirm(u.path, form)
            self._redirect("/settings/confirm?cid=" + quote(_cid))
            return
        if get("confirmed") == "1" and get("cid"):
            _pend = pending_confirm(get("cid"))
            if _pend is not None:
                if _pend["done"]:
                    self._redirect(_pend.get("back") or "/settings/trash")
                    return
                _pend["done"] = True
        if (u.path == "/settings" or u.path.startswith("/settings/")) \
                and get("action") == "history_restore":
            _items = form.get("items", [])
            _back = get("back", "/settings/history")
            if not _back.startswith("/") or _back.startswith("//"):
                _back = "/settings/history"
            if not _items:
                self._redirect(_back + ("&" if "?" in _back else "?")
                               + "err=" + quote("请先勾选要撤销/恢复的变更记录"))
                return
            # 已提交缺失实体处理方式？
            _resolutions = {}
            _has_res = False
            for _k in list(form):
                if _k.startswith("res_key_"):
                    _has_res = True
                    _i = _k[len("res_key_"):]
                    try:
                        _ent = tuple(json.loads(get(_k)))
                        _val = json.loads(get("res_val_" + _i, '["skip"]'))
                    except ValueError:
                        continue
                    if _val and _val[0] == "use" and len(_val) == 5:
                        _resolutions[_ent] = ("use", {"kind": _val[1],
                            "cat_kind": _val[2], "parent": _val[3],
                            "name": _val[4]})
                    elif _val and _val[0] == "create":
                        _resolutions[_ent] = ("create",)
                    else:
                        _resolutions[_ent] = ("skip",)
            _mode = get("hist_mode", "old")
            if _mode not in ("old", "undo", "to_new", "to_create"):
                _mode = "old"
            _plan, _missing = plan_history_restore(_items, _mode)
            if not _plan:
                self._redirect(_back + ("&" if "?" in _back else "?")
                               + "err=" + quote("所选变更记录已不存在，未撤销/恢复"))
                return
            if get("confirmed") != "1" and not _has_res:
                # PRG：暂存表单后 303 跳 GET 确认页，历史里不留 POST 页面，
                # 执行完回详情再后退不会重提 POST（WebView ERR_CACHE_MISS）
                _cid = new_pending_confirm(u.path, form)
                _pend = pending_confirm(_cid)
                if _pend is not None:
                    _pend["back"] = _back
                self._redirect("/settings/confirm?cid=" + quote(_cid))
                return
            if _missing and not _has_res:
                # 缺失实体选择页同样 PRG：暂存后 303 跳 GET 页渲染，
                # 不直接返回 POST 页面
                _cid = new_pending_confirm(u.path, form)
                _pend = pending_confirm(_cid)
                if _pend is not None:
                    _pend["back"] = _back
                self._redirect("/settings/confirm?cid=" + quote(_cid))
                return
            try:
                _applied, _changed, _skipped = apply_history_restore(
                    _items, _resolutions, _mode)
                _done = "已撤销" if _mode == "undo" else "已恢复"
                _msg = (f"{_done} {_applied} 条变更（{_changed} 笔记录）"
                        if _changed else "所选值与当前相同，内容未改动")
                if _skipped:
                    _msg += f"，跳过 {_skipped} 条"
                audit_log("history_restore", _msg)
                self._redirect(_back + ("&" if "?" in _back else "?")
                               + "msg=" + quote(_msg))
            except Exception as _ex:
                self._redirect(_back + ("&" if "?" in _back else "?")
                               + "err=" + quote("撤销/恢复失败：" + str(_ex)))
            return
        if (u.path == "/settings" or u.path.startswith("/settings/")) and get("action") in (
                "add_entity", "rename_entity", "delete_entity", "migrate_entity",
                "trash_restore", "trash_purge", "record_restore", "record_purge",
                "toggle_ledger_hidden", "update_account", "toggle_account_flags",
                "add_space", "rename_space", "delete_space", "switch_space", "merge_space",
                "save_sync", "sync_now", "test_sync", "save_sync_spaces", "sync_all",
                "restore_conflict", "toggle_sync",
                "check_conflicts", "toggle_auto_conflict", "conflict_file", "conflict_batch",
                "toggle_auto_uncertain"):
            _sec = u.path[len("/settings/"):].strip("/") or "other"
            _kind = get("kind", "")
            _back = "/settings/" + (ENTITY_SECTION.get(_kind) or _sec)
            try:
                _act = get("action")
                if _act in ("delete_entity", "migrate_entity", "trash_purge",
                            "record_purge", "delete_space", "merge_space",
                            "conflict_batch"):
                    check_confirm_token(get("confirm_token"))
                if _act == "add_entity":
                    _e = add_entity(recs, _kind, get("name", ""), group=get("group", ""),
                                    cat_kind=get("cat_kind", ""), parent=get("parent", ""))
                    _msg = f"已新增{ENTITY_KINDS[_kind]}「{_e['name']}」"
                elif _act == "rename_entity":
                    _src = parse_entity(get("src", ""))
                    _n = rename_entity(recs, _src, get("new_name", ""))
                    _msg = (f"已改名为「{get('new_name', '').strip()}」，"
                            f"同时修改了 {_n} 笔历史记录")
                elif _act == "delete_entity":
                    _src = parse_entity(get("src", ""))
                    if get("target") == "__empty__":
                        _tgt = {"kind": _kind, "cat_kind": "", "parent": "", "name": ""}
                    elif get("target"):
                        _tgt = parse_entity(get("target", ""))
                    else:
                        _tgt = None
                    _n = delete_entity(recs, _src, _tgt)
                    _msg = (f"已删除「{_src['name']}」并放入回收站"
                            + (f"，{_n} 笔记录已留空" if _n and _tgt is not None
                               and not _tgt.get("name")
                               else f"，{_n} 笔记录已迁移到「{_tgt['name']}」" if _n else ""))
                    _back = "/settings/" + (ENTITY_SECTION.get(_kind) or _sec)
                elif _act == "add_space":
                    create_space(get("name", ""), source_id=get("source_id", ""),
                                 include_records=get("include_records") == "1")
                    _how = ("复制结构" + ("并带记录" if get("include_records") == "1" else "")
                            if get("source_id", "") else "全新创建")
                    _msg = f"已新建记账空间「{get('name', '').strip()}」（{_how}，未切换）"
                    _back = "/settings/spaces"
                elif _act == "rename_space":
                    _sn = rename_space(get("space_id", ""), get("new_name", ""))
                    _msg = f"记账空间已改名为「{_sn}」"
                    _back = "/settings/spaces"
                elif _act == "delete_space":
                    _sn = delete_space(get("space_id", ""))
                    _msg = f"已删除记账空间「{_sn}」，数据已移到备份区"
                    _back = "/settings/spaces"
                elif _act == "merge_space":
                    if get("confirm_merge") != "1":
                        raise ValueError("请先勾选确认合并")
                    _st, _sn2, _tn2, _bk = merge_spaces(
                        get("source_id", ""), get("target_id", ""))
                    _msg = (f"已把「{_sn2}」合并进「{_tn2}」：新增 {_st['added']}、"
                            f"更新 {_st['updated']}、删除 {_st['deleted']}、"
                            f"忽略 {_st['ignored']}、冲突 {_st['conflicts']}。"
                            f"来源空间已保留，合并前备份在 {_bk}")
                    _back = "/settings/spaces"
                elif _act == "switch_space":
                    _e2 = switch_space(get("space_id", ""))
                    _msg = f"已切换到记账空间「{_e2['name']}」"
                    if "_auto_sync" in globals():
                        # 换空间后当作有新改动，让自动同步补一次
                        _auto_sync["sig"] = None
                    _back = get("back", "") if get("back", "") in (
                        "/month", "/stats", "/search") else "/settings/spaces"
                elif _act == "save_sync":
                    _url = get("webdav_url", "").strip()
                    _user = get("webdav_user", "").strip()
                    _pass = get("webdav_pass", "")
                    _clear = get("clear_pass") == "1"
                    for _sp in spaces_registry()["spaces"]:
                        def _apply(s, _sp_id=_sp["id"]):
                            s.pop("folder", None)  # 旧版本写同步包的文件夹通道，已取消
                            s["webdav_url"] = _url
                            s["webdav_user"] = _user
                            if _pass:
                                s["webdav_pass"] = _pass
                            if _clear:
                                s["webdav_pass"] = ""
                            if s.get("enabled"):
                                _ensure_sync_id(s)
                        _update_space_sync(_sp["id"], _apply)
                    _msg = "WebDAV 已保存，所有空间共用"
                    if _url and _sync_cfg().get("enabled"):
                        try:
                            _msg += "；首次同步：" + sync_now()
                        except Exception as _ex:
                            _msg += "；首次同步失败：" + str(_ex)
                    _back = "/settings/sync"
                elif _act == "save_sync_spaces":
                    _sel = set(form.get("spaces", []))
                    for _sp in spaces_registry()["spaces"]:
                        _want = _sp["id"] in _sel
                        def _apply(s, _want=_want):
                            s["enabled"] = _want
                            if _want:
                                _ensure_sync_id(s)
                        _update_space_sync(_sp["id"], _apply)
                    _msg = f"已保存：{len(_sel)} 个空间参与同步"
                    _back = "/settings/sync"
                elif _act == "sync_all":
                    _msg = "同步完成：" + sync_all()
                    _back = "/settings/sync"
                elif _act == "toggle_sync":
                    _msg = toggle_sync(get("enabled") == "1")
                    _back = "/settings/sync"
                elif _act == "test_sync":
                    _cfg = _sync_cfg()
                    _u = (_cfg.get("webdav_url") or "").strip().rstrip("/")
                    if _u:
                        try:
                            _webdav_req("PROPFIND", _u + "/",
                                        _cfg.get("webdav_user", ""),
                                        _cfg.get("webdav_pass", ""))
                            _msg = "WebDAV 连接成功"
                        except Exception as _ex:
                            _msg = "WebDAV 连接失败：" + str(_ex)
                    else:
                        _msg = "还没有配置 WebDAV，先填写地址/账号/密码并保存"
                    _back = "/settings/sync"
                elif _act == "sync_now":
                    _msg = "同步完成：" + sync_now()
                    _back = "/settings/sync"
                elif _act == "check_conflicts":
                    _msg = check_sync_conflicts(manual=True) or "没有发现冲突副本"
                    _back = "/settings/sync"
                elif _act == "conflict_batch":
                    _names = form.get("names", [])
                    if get("op") == "delete" and get("confirm") != "1":
                        if not _names:
                            raise ValueError("请先勾选冲突文件")
                        self._redirect("/settings/sync?confirm_batch_delete="
                                       + quote("\n".join(_names)))
                        return
                    _msg = conflict_batch_action(_names, get("op", ""))
                    _back = "/settings/sync"
                elif _act == "conflict_file":
                    _msg = conflict_file_action(get("name", ""), get("op", ""))
                    _back = "/settings/sync"
                elif _act == "toggle_auto_conflict":
                    _sync_cfg()["auto_conflict"] = get("enabled") == "1"
                    save_config()
                    _msg = ("已开启冲突自动处理（启动/打开明细/同步页时自动合并）"
                            if get("enabled") == "1"
                            else "已关闭冲突自动处理，可在同步页手动检查合并")
                    _back = "/settings/sync"
                elif _act == "toggle_auto_uncertain":
                    _sync_cfg()["auto_uncertain"] = get("enabled") == "1"
                    save_config()
                    _msg = ("已开启不确定副本自动合并（(1)/副本/设备名等副本也会自动合并）"
                            if get("enabled") == "1"
                            else "已关闭不确定副本自动合并（只提示，手动检查才合并）")
                    _back = "/settings/sync"
                elif _act == "restore_conflict":
                    _idx = int(get("idx", "-1"))
                    _confs = _sync_cfg().get("conflicts", [])
                    if not 0 <= _idx < len(_confs):
                        raise ValueError("冲突记录不存在")
                    _loser = dict(_confs[_idx]["loser"])
                    _loser["updated_at"] = now_str()
                    append_record(_loser)
                    del _confs[_idx]
                    save_config()
                    _msg = "已恢复冲突中的旧版本（作为最新版本）"
                    _back = "/settings/sync"
                elif _act == "toggle_ledger_hidden":
                    _now_hidden = toggle_ledger_hidden(get("name", ""))
                    _msg = (f"已隐藏账本「{get('name', '')}」，账本选择里不再显示"
                            if _now_hidden else f"已取消隐藏账本「{get('name', '')}」")
                    _back = "/settings/ledgers"
                elif _act == "toggle_account_flags":
                    _nm = get("name", "")
                    for _key, _on in (("hidden_accounts", get("hide") == "1"),
                                      ("ignore_balance", get("ignore") == "1")):
                        _lst = [x for x in _cfg_list(_key) if x != _nm]
                        if _on:
                            _lst.append(_nm)
                        CONFIG[_key] = _lst
                    save_config()
                    _msg = f"已保存账户「{_nm}」的设置"
                    _back = "/settings/accounts?edit=" + quote(encode_entity(
                        "account", _nm, "", ""))
                    self._redirect(_back + "&msg=" + quote(_msg))
                    return
                elif _act == "update_account":
                    # 开关不在这个表单里（已提到改名上方单独保存），传 None 保留原状态
                    _has_flags = "hide" in form or "ignore" in form
                    update_account_settings(
                        get("name", ""), get("group", ""),
                        (get("hide") == "1") if _has_flags else None,
                        (get("ignore") == "1") if _has_flags else None,
                        get("statement_day", ""),
                        get("due_day", ""), get("due_day_mode", "fixed"),
                        get("credit_limit", ""), get("annual_fee", ""),
                        get("fee_mode", ""), get("fee_need", ""), get("fee_month", "") or get("fee_due_ym", ""),
                        get("expiry", ""))
                    _msg = f"已保存账户「{get('name', '')}」的设置"
                    _back = "/settings/accounts?edit=" + quote(encode_entity(
                        "account", get("name", ""), "", ""))
                    self._redirect(_back + "&msg=" + quote(_msg))
                    return
                elif _act == "migrate_entity":
                    _src = parse_entity(get("src", ""))
                    _tgt = parse_entity(get("target", ""))
                    _n = migrate_entity(recs, _src, _tgt)
                    _msg = f"已把 {_n} 笔记录从「{_src['name']}」迁移到「{_tgt['name']}」"
                    _back = get("return_to", "") if get("return_to", "").startswith("/settings/") else "/settings/migrate"
                elif _act == "trash_restore":
                    _e = restore_trash(get("trash_id", ""))
                    _msg = f"已恢复「{_e['name']}」"
                    _back = "/settings/trash"
                elif _act == "trash_purge":
                    purge_trash(get("trash_id", ""))
                    _msg = "已彻底删除"
                    _back = "/settings/trash"
                elif _act == "record_restore":
                    restore_record(get("record_id", ""))
                    _msg = "已恢复这笔记录"
                    _back = "/settings/trash"
                else:  # record_purge
                    purge_record(get("record_id", ""))
                    _msg = "已彻底删除这笔记录（已备份）"
                    _back = "/settings/trash"
                audit_log(_act, _msg)
                self._redirect(_back + "?msg=" + quote(_msg))
            except ValueError as _ex:
                self._redirect(_back + "?err=" + quote(str(_ex)))
            return
        if (u.path == "/settings" or u.path.startswith("/settings/")) \
                and get("action") == "clean_orphan_attach":
            try:
                check_confirm_token(get("confirm_token"))
                _n, _size = clean_orphan_attachments(recs)
                _msg = f"已清理 {_n} 个孤儿附件，释放 {_fmt_bytes(_size)}"
                audit_log("clean_orphan_attach", _msg)
                self._redirect("/settings/attach?msg=" + quote(_msg))
            except Exception as _ex:
                self._redirect("/settings/attach?err=" + quote("清理失败：" + str(_ex)))
            return
        if (u.path == "/settings" or u.path.startswith("/settings/")) \
                and get("action") in ("reorder_accounts", "reorder_cats"):
            # 拖拽排序（2026-12-24）：前端 POST 新顺序 JSON，只改 config 顺序不动数据
            try:
                _names = [str(x) for x in json.loads(get("names", "[]"))]
            except (ValueError, TypeError):
                _names = []
            if get("action") == "reorder_accounts":
                _valid = set(settings_accounts(recs))
                _cur = [a for a in CONFIG.get("account_order", []) if a in _valid]
                _new = [a for a in _names if a in _valid]
                CONFIG["account_order"] = _new + [a for a in _cur if a not in _new]
                save_config()
                self._redirect("/settings/accounts?saved=1")
            else:
                _kind = get("kind", "")
                if _kind in ("expense", "income"):
                    _cats = CONFIG.setdefault("categories", {})
                    _d = cat_dict(_kind, _cats.get(_kind))
                    # 配置表为空（走程序默认）或名字对不上时不写，避免把默认类别写没
                    if _d and all(k in _d for k in _names):
                        _cats[_kind] = {k: _d[k] for k in _names} | \
                                       {k: v for k, v in _d.items() if k not in _names}
                        save_config()
                self._redirect("/settings/cats?saved=1")
            return
        if u.path == "/settings/cats" and get("action") in ("orphan_add_back", "orphan_migrate"):
            _kind, _big, _sub = get("kind"), get("big"), get("sub")
            try:
                if _kind not in ("expense", "income", "transfer") or not _big:
                    raise ValueError("参数不对")
                if get("action") == "orphan_add_back":
                    _cats = CONFIG.setdefault("categories", {})
                    if _kind == "expense":
                        _d = _cats.setdefault("expense", {})
                    else:
                        _d = cat_dict(_kind, _cats.get(_kind))
                        _cats[_kind] = _d
                    _subs = _d.setdefault(_big, [])
                    if _sub and _sub not in _subs:
                        _subs.append(_sub)
                    save_config()
                else:
                    _tbig, _, _tsub = get("target").partition("|")
                    if not _tbig or not _tsub:
                        raise ValueError("请选择迁移目标")
                    migrate_entity(recs,
                        {"kind": "category", "cat_kind": _kind + "2",
                         "parent": _big, "name": _sub},
                        {"kind": "category", "cat_kind": _kind + "2",
                         "parent": _tbig, "name": _tsub})
                self._redirect("/settings/cats?saved=1")
            except Exception as _ex:
                self._redirect("/settings/cats?err=" + quote(str(_ex)))
            return
        if (u.path == "/settings" or u.path.startswith("/settings/")) and get("action") in ("restore_defaults", "clear_custom"):
            import copy as _copy
            if get("action") == "restore_defaults":
                CONFIG["categories"] = _copy.deepcopy(DEFAULT_CATEGORIES)
            else:
                _cur = CONFIG.get("categories", {})
                _kept = {"expense": {}}
                for _k, _subs in _cur.get("expense", {}).items():
                    if _k in DEFAULT_CATEGORIES["expense"]:
                        _kept["expense"][_k] = [x for x in _subs
                                                 if x in DEFAULT_CATEGORIES["expense"][_k]]
                for _kind in ("income", "transfer"):
                    _kept[_kind] = {g: [x for x in subs
                                        if x in DEFAULT_CATEGORIES[_kind].get(g, [])]
                                    for g, subs in cat_dict(_kind, _cur.get(_kind)).items()}
                CONFIG["categories"] = _kept
            CONFIG["default_member"] = DEFAULT_MEMBERS[0]
            globals()["DEFAULT_MEMBER"] = DEFAULT_MEMBERS[0]
            save_config()
            self._redirect("/settings/cats?saved=1")
            return
        if u.path == "/settings" or u.path.startswith("/settings/"):
            _sec = u.path[len("/settings/"):].strip("/")
            # 只更新本次表单提交的字段，避免子页保存误清其他设置
            if "_accounts" in form or "hide" in form or "ignore" in form:
                valid = set(settings_accounts(recs))
                # 保留不在设置列表里的旧条目（如已删除账户），避免保存时被误清
                CONFIG["hidden_accounts"] = sorted(
                    {h for h in form.get("hide", []) if h in valid}
                    | {h for h in CONFIG.get("hidden_accounts", []) if h not in valid})
                CONFIG["ignore_balance"] = sorted(
                    {h for h in form.get("ignore", []) if h in valid}
                    | {h for h in CONFIG.get("ignore_balance", []) if h not in valid})
            _cats = CONFIG.setdefault("categories", {})
            def _parse_cat_txt(_txt):
                _out = {}
                for _line in (_txt or "").splitlines():
                    _line = _line.strip()
                    if not _line:
                        continue
                    for _sep in ("：", ":"):
                        if _sep in _line:
                            _k, _rest = _line.split(_sep, 1)
                            break
                    else:
                        _k, _rest = _line, ""
                    _subs = [x.strip() for x in re.split(r"[、,，\s]+", _rest) if x.strip()]
                    if _k.strip():
                        _out[_k.strip()] = _subs
                return _out
            if get("income_cats", "").strip():
                # 收入大类可改：整表原样保存（新增/改名大类都生效）
                _cats["income"] = _parse_cat_txt(get("income_cats", ""))
            if get("transfer_cats", "").strip():
                _parsed = _parse_cat_txt(get("transfer_cats", ""))
                # 转账大类固定：只取固定大类下的小类，改名/新增大类一律还原
                _cats["transfer"] = cat_dict("transfer", {g: _parsed.get(g, [])
                                              for g in FIXED_CAT1["transfer"]})
            _exp = {}
            for _line in get("expense_cats", "").splitlines():
                _line = _line.strip()
                if not _line:
                    continue
                for _sep in ("：", ":"):
                    if _sep in _line:
                        _k, _rest = _line.split(_sep, 1)
                        break
                else:
                    _k, _rest = _line, ""
                _subs = [x.strip() for x in re.split(r"[、,，\s]+", _rest) if x.strip()]
                if _k.strip():
                    _exp[_k.strip()] = _subs
            if _exp:
                _cats["expense"] = _exp
            _dm = get("default_member", "").strip()
            if _dm:
                CONFIG["default_member"] = _dm
                globals()["DEFAULT_MEMBER"] = _dm
            _nl = get("new_ledger", "").strip()
            if _nl and _nl not in CONFIG.get("ledgers", []):
                CONFIG.setdefault("ledgers", []).append(_nl)
                if _nl not in LEDGERS:
                    LEDGERS.append(_nl)
            save_config()
            self._redirect(("/settings/" + _sec if _sec else "/settings") + "?saved=1")
            return
        if u.path == "/reimburse":
            ids = form.get("ids", [])
            pend = {r["uuid"]: r for r in recs if r["type"] == "支出" and reimburse_status(r) == 1}
            sel = [pend[i] for i in ids if i in pend]
            if not sel:
                self._redirect("/reimburse")
                return
            try:
                amt = fnum(get("amount", "0") or 0)
            except ValueError:
                amt = 0.0
            if amt <= 0:
                amt = fnum(sum(dec(r["amount"]) for r in sel))
            d = get("date", "") or datetime.now().strftime("%Y-%m-%d")
            try:
                datetime.strptime(d, "%Y-%m-%d")
                ts = d + " 12:00:00"
            except ValueError:
                ts = now_str()
            ledger = get("ledger", default_ledger())
            account = get("account", "现金") or "现金"
            user_note = get("note", "")
            parts = [f"{r['ts'][:10]} {cat_label(r)} ¥{money(dec(r['amount']))}"
                     for r in sorted(sel, key=lambda x: x["ts"])]
            auto = f"报销 {len(sel)} 笔：" + "；".join(parts)
            note = (user_note + " " + auto).strip() if user_note else auto
            import uuid as _uuid
            inc = {
                "uuid": str(_uuid.uuid4()),
                "ts": ts,
                "ledger": ledger,
                "type": "收入",
                "cat1": "往来收入",
                "cat2": "报销款",
                "amount": amt,
                "interest": None,
                "account": account,
                "account2": None,
                "merchant": "",
                "tags": [],
                "note": note,
                "member": DEFAULT_MEMBER,
                "reimburse": True,
                # 关联原支出：删除这笔报销收入时可提示恢复为待报销
                "reimburse_of": [x["uuid"] for x in sel],
                "source": "manual",
                "updated_at": now_str(),
                "deleted": False,
            }
            append_record(inc)
            for r in sel:
                nr = dict(r)
                nr["reimburse"] = 2
                nr["updated_at"] = now_str()
                append_record(nr)
            self._redirect("/reimburse?done=1")
            return
        if u.path not in ("/add", "/edit"):
            self.send_response(404)
            self.end_headers()
            return
        # /add /edit 用 multipart（带附件）；先读出来
        form, upload_files = self._read_multipart()
        def _g(k, d=""):
            v = form.get(k)
            if isinstance(v, list): v = v[0] if v else d
            return v if v not in (None, "") else d
        uid = _g("id", "") if u.path == "/edit" else ""
        old = next((x for x in recs if x["uuid"] == uid), None) if uid else None
        if u.path == "/edit" and not old:
            self._redirect("/month")
            return
        import uuid as _uuid
        _rf_of = _g("refund_of", "") or None
        if _rf_of:
            _orig = next((x for x in recs if x["uuid"] == _rf_of), None)
            if not _orig or _orig["type"] != "支出" or is_refund(_orig):
                _rf_of = None
        try:
            _amt_d = strict_amount(_g("amount", "0") or 0, "金额")
            if _g("interest_included") == "1" and _g("interest"):
                _amt_d -= strict_amount(_g("interest"), "利息")
        except ValueError as _ex:
            self._bad_request(str(_ex))
            return
        _amt = fnum(_amt_d)
        if _rf_of and _amt < 0:
            _amt = -_amt
        rec = {
            "uuid": uid or str(_uuid.uuid4()),
            "ts": parse_dt(_g("ts")),
            "ledger": _g("ledger", default_ledger()),
            "type": _g("type", "支出"),
            "cat1": _g("cat1", ""),
            "cat2": _g("cat2", ""),
            "amount": _amt,
            "interest": (fnum(strict_amount(_g("interest"), "利息"))
                         if _g("interest") else None),
            "account": _g("account", ""),
            "account2": _g("account2") or None,
            "merchant": _g("merchant", ""),
            "tags": parse_tags(_g("tags", "")),
            "note": _g("note", ""),
            # 成员（使用人）：所有交易类型（含借贷、转账）都可在界面选择并保存
            "member": _g("member", DEFAULT_MEMBER),
            "reimburse": int(_g("reimburse", "0") or 0),
            "refund_of": _rf_of,
            # 编辑报销收入保留原支出关联（复制走 /add，old 为空不带关联）
            "reimburse_of": old.get("reimburse_of") if old else None,
            # 编辑利息行保留关联主记录（复制走 /add 不带关联，成独立一笔）
            "interest_of": old.get("interest_of") if old else None,
            # 关联本金：表单选择（默认最近未还）；非还款/收款不挂
            "principal_of": (_g("principal_of", "") or None),
            "source": old.get("source", "manual") if old else "manual",
            "updated_at": now_str(),
            "deleted": False,
        }
        # 借贷并入转账：表单语义类型借入/借出/还款/收款落库为 type=转账+cat1
        normalize_record_type(rec)
        if effective_type(rec) in ("还款", "收款"):
            _pid = rec.get("principal_of")
            _prec = next((x for x in recs if x["uuid"] == _pid), None) if _pid else None
            if _pid and (not _prec or _prec["uuid"] not in
                         {x["uuid"] for x in principal_candidates(recs, rec)}):
                # 选的本金与对方账户/方向对不上：编辑未改对方时保留旧关联，否则清掉不乱挂
                rec["principal_of"] = (old.get("principal_of")
                                       if old and loan_counterparty(old) == loan_counterparty(rec)
                                       else None)
        else:
            rec["principal_of"] = None
        # 类别兜底：cat2 为空补默认小类（小类必填，借贷默认同名）
        if not rec.get("cat2"):
            _tc = CONFIG.get("categories", {})
            _t = rec.get("type")
            if effective_type(rec) in LOAN_TYPES:
                rec["cat2"] = effective_type(rec)
            elif _t == "转账":
                rec["cat1"] = "转账"
                rec["cat2"] = (cat_dict("transfer", _tc.get("transfer"))["转账"] or ["转账"])[0]
            elif _t == "收入":
                rec["cat2"] = "其他收入"
                rec["cat1"] = income_group(rec["cat2"])
            elif _t == "支出":
                # 支出取默认大类下的第一个小类；大类也空则补一个兜底大类
                _big = next(iter((_tc.get("expense") or DEFAULT_CATEGORIES["expense"])), "其他")
                rec["cat1"] = rec.get("cat1") or _big
                rec["cat2"] = ((_tc.get("expense") or DEFAULT_CATEGORIES["expense"])[_big] or ["其他支出"])[0]
        # 空记录校验（bug：空表单连点曾产生 21 笔无时间/无账户/金额 0 的垃圾记录）
        try:
            datetime.strptime(rec["ts"], "%Y-%m-%d %H:%M:%S")
        except (ValueError, TypeError):
            self._bad_request("请选择时间")
        if not rec.get("account"):
            self._bad_request("请选择账户")
        if effective_type(rec) in LOAN_TYPES and not rec.get("account2"):
            self._bad_request("借贷请选择对方账户")
        # 借贷对方只能是往来（应收应付）账户：信用卡还款是普通转账，
        # 不能记成借贷还款（看板入口曾误跳借贷还款）。编辑历史记录且
        # 类型/对方未变时放行，不卡旧数据。
        if effective_type(rec) in LOAN_TYPES:
            _cp = rec.get("account") if effective_type(rec) in ("借入", "收款") else rec.get("account2")
            _old_cp = None
            if old and effective_type(old) == effective_type(rec):
                _old_cp = old.get("account") if effective_type(old) in ("借入", "收款") else old.get("account2")
            if _cp and _cp != _old_cp and acct_group(_cp) != "应收应付":
                self._bad_request(
                    f"借贷对方只能是往来账户，「{_cp}」是{acct_group(_cp)}；"
                    "信用卡还款请用转账")
        if not rec.get("amount") and not rec.get("interest"):
            self._bad_request("金额不能为 0")
        # 附件处理：新上传文件 + 保留原有 + 减去勾选删除的
        _uuid = rec["uuid"]
        _existing = list(old.get("attachments", []) or []) if old else []
        _remove_list = form.get("remove_att") or []
        if isinstance(_remove_list, str): _remove_list = [_remove_list]
        _keep = [a for a in _existing if a not in _remove_list and _attach_path(a)]
        # 保存新上传
        _save = []
        for _f in upload_files:
            if not _f.get("filename") or not _f.get("bytes"): continue
            if len(_f["bytes"]) > 20 * 1024 * 1024: continue  # 20MB 上限
            import hashlib as _hl
            _h = _hl.md5(_f["bytes"]).hexdigest()[:8]
            _base = os.path.basename(_f["filename"])
            _safe = re.sub(r'[^\w.\-\u4e00-\u9fff]', '_', _base) or "file"
            _safe = f"{_uuid}_{_h}_{_safe}"
            _tgt = os.path.join(_attach_dir(), _safe)
            with open(_tgt, "wb") as _w:
                _w.write(_f["bytes"])
            _save.append(_safe)
        rec["attachments"] = _keep + _save
        append_record(rec)
        # 利息关联同步：编辑/新建主记录带利息行；单独编辑利息行同步主记录镜像
        if rec.get("interest_of"):
            sync_main_for_interest(rec, recs)
        else:
            sync_interest_for_main(rec, recs)
        if u.path == "/edit":
            _bk = _g("back", "")
            if _bk.startswith("/") and not _bk.startswith("//"):
                from urllib.parse import unquote as _uq2
                # 去掉 #片段 再安全编码，保证 Location 头是纯 ASCII
                _bk = _bk.split("#", 1)[0]
                self._redirect(quote(_uq2(_bk), safe="/?&=%:"))
            else:
                self._redirect(f"/record?id={quote(rec['uuid'])}")
        elif _g("save_continue", "") == "1":
            # 保存并继续：回记一笔，保留类型/账户/成员/账本/类别/商家（类别不变商家保留，换类别前端自动清），金额备注标签附件清空、日期现在
            _q = (f"/add?cont=1&ledger={quote(rec['ledger'])}"
                  f"&type={quote(effective_type(rec))}"
                  f"&account={quote(rec.get('account') or '')}"
                  f"&account2={quote(rec.get('account2') or '')}"
                  f"&member={quote(rec.get('member') or '')}"
                  f"&merchant={quote(rec.get('merchant') or '')}"
                  f"&cat1={quote(rec.get('cat1') or '')}"
                  f"&cat2={quote(rec.get('cat2') or '')}"
                  f"&saved={quote(rec['uuid'])}")
            self._redirect(_q)
        else:
            self._redirect(f"/month?ledger={quote(rec['ledger'])}&ym={rec['ts'][:7]}"
                           f"&saved={quote(rec['uuid'])}")


def main():
    try:
        _cr = check_sync_conflicts()
        if _cr:
            print("冲突处理：" + _cr)
    except Exception as _ex:
        print(f"冲突自动处理失败：{_ex}（可到同步页手动检查）")
    recs = load_records(force=True)
    print(f"记账 v1：{len(recs)} 笔记录，数据文件 {DATA_FILE}")
    print(f"账本：{sorted({r['ledger'] for r in recs})}")
    print(f"打开 http://{HOST}:{PORT}/ （局域网 / Tailscale / VNT 地址均可）")
    try:
        server = ThreadingHTTPServer((HOST, PORT), Handler)
    except OSError:
        # 已有一个实例在跑：打开浏览器到现有实例后退出，不重复启动
        import webbrowser
        webbrowser.open(f"http://127.0.0.1:{PORT}/")
        return
    threading.Thread(target=auto_sync_loop, daemon=True).start()
    if getattr(sys, "frozen", False):
        import webbrowser
        threading.Timer(1.0, lambda: webbrowser.open(f"http://127.0.0.1:{PORT}/")).start()
        threading.Thread(target=server.serve_forever, daemon=True).start()
        run_tray(server)
    else:
        server.serve_forever()


def run_tray(server):
    """exe 托盘图标：打开 / 退出。没有 pystray 时退回普通运行。"""
    try:
        import pystray
        from PIL import Image, ImageDraw
    except Exception:
        server.serve_forever()
        return
    import webbrowser
    img = Image.new("RGB", (64, 64), (245, 124, 0))
    d = ImageDraw.Draw(img)
    d.ellipse((14, 14, 50, 50), fill=(255, 255, 255))
    d.ellipse((24, 24, 40, 40), fill=(245, 124, 0))

    def on_open(icon, item):
        webbrowser.open(f"http://127.0.0.1:{PORT}/")

    def on_exit(icon, item):
        icon.stop()
        server.shutdown()
        os._exit(0)

    menu = pystray.Menu(
        pystray.MenuItem("打开记账", on_open, default=True),
        pystray.MenuItem("退出", on_exit),
    )
    pystray.Icon("bookkeeping", img, "记账", menu).run()


if __name__ == "__main__":
    main()
