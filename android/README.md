# 记账 App（Android 包装）

把单文件 Python 标准库 Web 服务包成 Android APK，装上就能跑：App 启动时在手机本地启动 Python 服务（127.0.0.1:8899），再用 WebView 打开。

## 架构：壳 + 内置业务代码

- **APK 里是启动器加一份内置 app.py**：Java 的 MainActivity + 前台服务 + WebView，Python 启动器 `app/src/main/python/loader.py`，再加一份打包时从 `server/app.py` 生成的 `assets/app.py` 作为兜底。
- **优先用记账文件夹里的 app.py**：文件夹里有 `app.py` 就用它，替换后重启 App 生效；没有就用 APK 内置版本。启动器本身改了才需要重装 App。
- **数据**：默认空间的 `spaces/default/records.jsonl`，App 直接读写这个文件，不复制、不转换格式。想多设备共用时，把整个记账文件夹放进网盘/同步盘即可。

## 路径

- 手机端默认：`/storage/emulated/0/bookkeeping`（英文路径）。
- 首次打开时可以在 App 里点“选择记账文件夹”，自动列出检测到的目录，也可以手动输入实际路径。
- 电脑端和手机端路径可以不同，两边各用各的本地文件夹即可。

## 权限

- “允许访问所有文件”（MANAGE_EXTERNAL_STORAGE）：读记账文件夹里的 `app.py` 和数据文件必须有这个权限。首次打开 App 时会有按钮跳去设置里开。Android 11+ 的分区存储不给这个权限就读不到外部文件夹，这是官方限制，不是 App 的 bug。
- 前台服务通知：保活用的，服务在后台跑时会常驻一条“记账服务正在运行”通知。
- 通知权限（Android 13+）：首次打开时会问，拒绝也不影响记账，只是不显示通知。

## 构建

需要 JDK 17、Android SDK（platform-tools、platforms;android-34、build-tools;34.0.0）、Gradle 8.7、Python 3.12（与 Chaquopy 里用的一致）。打包时会自动把仓库里的 `server/app.py` 复制成 `assets/app.py`，改了 app.py 重新打包，内置兜底版本会一起更新。

每次打包前修改 `app/build.gradle.kts` 里的 `versionName` 和 `versionCode`：`versionCode` 必须递增，`versionName` 会显示在启动页和常驻通知里，标为“安装包版本”。设置页“关于”里显示的是 `app.py` 的程序版本，两者各自递增。当前是 `0.1.1` / `2`。

```bash
export JAVA_HOME=/path/to/jdk-17
export ANDROID_HOME=/path/to/android-sdk
export PATH=$ANDROID_HOME/platform-tools:$PATH
gradle :app:assembleDebug --no-daemon --max-workers=1
# APK 在 app/build/outputs/apk/debug/app-debug.apk
```

安装到手机：

```bash
adb install -r app-debug.apk
# 测试时指定测试文件夹（不要污染真实数据）：
adb shell am start -n com.tamwai.bookkeeping/.MainActivity \
  --es bookkeeping_dir /storage/emulated/0/bookkeeping-test
```

## 找不到文件时的提示

- 没有“所有文件”权限 → 提示去设置里打开，App 里有按钮跳转。
- 文件夹不存在 → 提示点“选择记账文件夹”改。
- 文件夹里没有数据文件 `spaces/default/records.jsonl` → 提示把数据文件放进去，避免在空文件夹里新建数据造成分叉。
- `app.py` 缺失不用管，App 会用内置版本。

## 已知限制

- Chaquopy 免费版：个人自用、自己装机没问题；如果以后要公开发布到应用市场，需要确认 Chaquopy 的授权（开源免费，闭源分发要买授权）。
- 后台保活靠前台服务 + 开机自启；个别国产 ROM（如 MIUI/HyperOS）可能还要在系统设置里给 App 开“自启动”和“省电策略：无限制”，否则锁屏后服务可能被杀。被杀后重新打开 App 会自动重起服务，数据不会丢。
- 只打了 arm64-v8a，别的架构的手机装不上。
- 首次启动要等 Python 环境初始化，几秒钟是正常的。
