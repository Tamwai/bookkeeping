"""记账 App 启动器（打进 APK 的 Python 代码）。

职责：
1. 优先读取手机记账文件夹里的 app.py；文件夹里没有时，用 APK 内置的
   app.py 兜底。
2. 把选中的 app.py 复制到 App 内部目录，并配一份手机版 config.json，
   然后用 runpy 以 __main__ 身份运行它，启动本地 HTTP 服务。
3. 数据文件是记账文件夹里默认空间的 spaces/default/records.jsonl，
   直接读写，不复制、不改格式。

注意：本文件不含记账业务逻辑，业务逻辑在 app.py 里。
更新 app.py 不用重装 App：把新文件放进记账文件夹，重启 App 即可。
"""

import json
import os
import runpy
import shutil
import socket
import threading
import urllib.request
import traceback

# 手机上的默认记账文件夹（英文路径）。两端路径可以不同，
# 由用户选择，或按自己的习惯放在本机存储里。
DEFAULT_DIR = "/storage/emulated/0/bookkeeping"
# 自动选端口：先试 8899，被其他服务占用（如 VNT 模块管理面板固定用 8899）
# 就依次换 18899、28899、38899，避免和别的服务撞端口打不开。
CANDIDATE_PORTS = (8899, 18899, 28899, 38899)
PORT = CANDIDATE_PORTS[0]

_state = {"dir": DEFAULT_DIR, "thread": None, "error": None, "bundled_app": "",
          "port": None}
_lock = threading.Lock()


def set_dir(path):
    if path:
        _state["dir"] = path


def set_bundled_app(path):
    """APK 内置 app.py 的落地路径，用作记账文件夹里缺少 app.py 时的兜底。"""
    if path:
        _state["bundled_app"] = path


def get_dir():
    return _state["dir"]


def last_error():
    return _state.get("error") or ""


def error_summary():
    """给界面显示的一行错误原因（取报错的最后一行）。"""
    err = _state.get("error") or ""
    if not err:
        return ""
    lines = [line for line in err.strip().splitlines() if line.strip()]
    return lines[-1] if lines else err


def get_port():
    """实际选定的服务端口（未启动时返回首选端口）。"""
    return _state.get("port") or PORT


def _is_bookkeeping(port):
    """探活识别：/month 返回 200 且页面带记账标记，才算记账服务本身。"""
    try:
        with urllib.request.urlopen(
                "http://127.0.0.1:%d/month" % port, timeout=1) as r:
            if r.status != 200:
                return False
            body = r.read(65536).decode("utf-8", "ignore")
            return "bk-mode" in body or "记账" in body
    except Exception:
        return False


def _pick_port():
    """依次试候选端口：空闲的直接用；被记账服务本身占的也用；
    被其他服务占的跳过。全部被占则报错说明。"""
    for port in CANDIDATE_PORTS:
        sock = socket.socket()
        try:
            sock.bind(("127.0.0.1", port))
            return port
        except OSError:
            if _is_bookkeeping(port):
                return port
        finally:
            sock.close()
    raise OSError("候选端口 %s 都被其他服务占用，记账服务无法启动"
                  % "/".join(str(p) for p in CANDIDATE_PORTS))


def is_running():
    t = _state.get("thread")
    return bool(t and t.is_alive())


def _bundled_config():
    """App 内置默认配置。直接写在代码里，避免 Chaquopy 从 app.zip 导入时
    无法用 open() 读取同目录的 JSON 文件。"""
    return {
        "data_file": "records.jsonl",
        "historical_ledgers": [],
        "host": "0.0.0.0",
        "ledgers": ["日常账本"],
        "port": PORT,
        "statement_day": {},
    }


def _prepare():
    """把选中的 app.py + 配置准备到内部工作目录，返回内部 app.py 路径。"""
    ext_dir = _state["dir"]
    ext_app = os.path.join(ext_dir, "app.py")
    if not os.path.isdir(ext_dir):
        raise FileNotFoundError(
            "找不到记账文件夹 %s：请点“选择记账文件夹”指定一个存在的文件夹。"
            % ext_dir
        )
    if not os.access(ext_dir, os.R_OK):
        raise PermissionError(
            "没有权限读取 %s：请在设置里给记账 App 打开“允许访问所有文件”。"
            % ext_dir
        )
    bundled_app = _state.get("bundled_app") or ""
    app_src = ext_app if os.path.isfile(ext_app) else bundled_app
    if not app_src or not os.path.isfile(app_src):
        raise FileNotFoundError(
            "找不到 app.py：记账文件夹里没有，APK 内置版本也读取失败。"
        )
    # 默认记账空间的数据文件；直接读写这个文件，不复制。
    space_dir = os.path.join(ext_dir, "spaces", "default")
    ext_records = os.path.join(space_dir, "records.jsonl")
    if not os.path.isfile(ext_records):
        raise FileNotFoundError(
            "记账文件夹里还没有数据文件（%s）：把数据文件放进去后再打开 App。"
            % ext_records)
    home = os.environ.get("HOME")
    if not home or not os.access(home, os.W_OK):
        # Chaquopy 正常情况下会设置可写的 HOME，这里只是兜底。
        home = os.path.dirname(os.path.abspath(__file__))
    work = os.path.join(home, "bookkeeping")
    os.makedirs(work, exist_ok=True)
    # 每次启动都用最新的 app.py 覆盖内部副本：更新网页版不用重装 App。
    shutil.copyfile(app_src, os.path.join(work, "app.py"))
    # 配置：优先用记账文件夹里默认空间的 config.json，其次根目录 config.json
    # （改账单日等配置不用重装），都没有就用 App 内置的默认配置。
    # host 和数据文件路径强制按手机版改写。
    space_cfg = os.path.join(space_dir, "config.json")
    ext_cfg = os.path.join(ext_dir, "config.json")
    if os.path.isfile(space_cfg):
        cfg_path = space_cfg
    elif os.path.isfile(ext_cfg):
        cfg_path = ext_cfg
    else:
        cfg_path = ""
    if cfg_path:
        with open(cfg_path, encoding="utf-8") as f:
            cfg = json.load(f)
    else:
        cfg = _bundled_config()
    cfg["host"] = "127.0.0.1"
    cfg["port"] = get_port()
    cfg["data_file"] = ext_records
    with open(os.path.join(work, "config.json"), "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=1)
    os.environ["BOOKKEEP_DATA"] = ext_records
    os.environ["BOOKKEEP_PORT"] = str(get_port())
    os.environ["BOOKKEEP_HOME"] = ext_dir  # 让 app.py 用外部目录算 spaces/attachments 路径
    return os.path.join(work, "app.py")


def _run():
    try:
        path = _prepare()
        runpy.run_path(path, run_name="__main__")
    except Exception:
        _state["error"] = traceback.format_exc()


def start_server():
    """启动记账 HTTP 服务（后台线程）。已在运行则什么都不做。"""
    with _lock:
        if is_running():
            return True
        _state["error"] = None
        try:
            _state["port"] = _pick_port()
        except Exception:
            _state["error"] = traceback.format_exc()
            return False
        t = threading.Thread(target=_run, daemon=True, name="bookkeeping-server")
        # 先记录线程再启动，避免并发的第二次调用误判为“未运行”。
        _state["thread"] = t
        t.start()
        return True
