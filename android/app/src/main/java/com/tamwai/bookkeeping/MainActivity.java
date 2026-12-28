package com.tamwai.bookkeeping;

import android.Manifest;
import android.app.Activity;
import android.app.AlertDialog;
import android.content.Intent;
import android.content.SharedPreferences;
import android.content.pm.PackageManager;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.Environment;
import android.provider.Settings;
import android.view.View;
import android.webkit.WebResourceError;
import android.webkit.WebResourceRequest;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.Button;
import android.widget.EditText;
import android.widget.TextView;
import android.widget.Toast;

import com.chaquo.python.Python;
import com.chaquo.python.PyObject;

import java.io.File;
import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.net.HttpURLConnection;
import java.net.URL;
import java.util.ArrayList;
import java.util.List;

/** 记账 App 主界面：启动本地服务，服务起来后用 WebView 打开它。 */
public class MainActivity extends Activity {
    /** 手机上的默认记账文件夹（英文路径）。两端路径可以不同，
     * 由用户选择，或按自己的习惯放在本机存储里。 */
    public static final String DEFAULT_DIR = "/storage/emulated/0/bookkeeping";
    // 自动选端口：与 loader.py 的候选一致。8899 被其他服务占用
    // （如 VNT 模块管理面板）时，记账服务自动落到后面的端口，
    // 界面逐个探活识别记账页面，找到哪个用哪个。
    private static final int[] CANDIDATE_PORTS = {8899, 18899, 28899, 38899};
    private volatile int selectedPort = CANDIDATE_PORTS[0];

    private String baseUrl() {
        return "http://127.0.0.1:" + selectedPort;
    }
    private static final int REQ_NOTIFICATION = 1001;
    private static final int REQ_STORAGE = 1002;

    private WebView webView;
    private TextView statusText;
    private TextView dirText;
    private TextView versionText;
    private Button retryButton;
    private Button permButton;
    private Button chooseButton;
    private SharedPreferences prefs;
    private String bookkeepingDir;
    private boolean webViewReady = false;
    private boolean autoStarted = false;
    private boolean serviceStarted = false;
    private boolean loadInProgress = false;
    private volatile boolean destroyed = false;
    private Thread loadThread;

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        setContentView(R.layout.activity_main);
        webView = findViewById(R.id.webview);
        statusText = findViewById(R.id.status);
        dirText = findViewById(R.id.dir);
        versionText = findViewById(R.id.app_version);
        versionText.setText("安装包版本 " + versionName());
        retryButton = findViewById(R.id.retry);
        permButton = findViewById(R.id.perm);
        chooseButton = findViewById(R.id.choose);

        prefs = getSharedPreferences("bookkeeping", MODE_PRIVATE);
        bookkeepingDir = resolveDir(getIntent(), prefs);
        dirText.setText("记账文件夹：" + bookkeepingDir);

        retryButton.setOnClickListener(v -> startServerAndLoad());
        permButton.setOnClickListener(v -> requestStorageAccess());
        chooseButton.setOnClickListener(v -> showDirChooser());

        if (Build.VERSION.SDK_INT >= 33) {
            if (checkSelfPermission(Manifest.permission.POST_NOTIFICATIONS)
                    != PackageManager.PERMISSION_GRANTED) {
                requestPermissions(new String[]{Manifest.permission.POST_NOTIFICATIONS},
                        REQ_NOTIFICATION);
            }
        }
        updatePermButton();
        if (hasStorageAccess() && dirReady()) {
            startServerAndLoad();
        } else if (!autoStarted) {
            refreshGuide();
        }
    }

    @Override
    protected void onResume() {
        super.onResume();
        updatePermButton();
        // 从系统设置授权后返回时自动继续启动，避免用户还要再点一次。
        if (!autoStarted && hasStorageAccess() && dirReady()) {
            startServerAndLoad();
        } else if (!autoStarted) {
            refreshGuide();
        }
    }

    @Override
    protected void onDestroy() {
        destroyed = true;
        if (loadThread != null) {
            loadThread.interrupt();
        }
        if (webView != null) {
            webView.setWebViewClient(null);
            webView.loadUrl("about:blank");
            webView.destroy();
            webView = null;
        }
        super.onDestroy();
    }

    /** 只接受默认目录及其 -xxx 测试子目录，防止外部应用借 extra 指定任意 app.py 路径。 */
    static boolean isAllowedDir(String path) {
        if (path == null || path.isEmpty()) {
            return false;
        }
        try {
            String candidate = new File(path).getCanonicalPath();
            String base = new File(DEFAULT_DIR).getCanonicalPath();
            return candidate.equals(base) || candidate.startsWith(base + "-");
        } catch (IOException e) {
            return false;
        }
    }

    /** 用户自己选的记账文件夹：只接受手机存储里的目录，防止指到系统私有目录。 */
    static boolean isSafeUserDir(String path) {
        if (path == null || path.isEmpty()) {
            return false;
        }
        try {
            String canonical = new File(path).getCanonicalPath();
            return canonical.startsWith("/storage/") && !canonical.equals("/storage");
        } catch (IOException e) {
            return false;
        }
    }

    /** 目录是否已经就绪：数据文件在即可，app.py 缺失时用 APK 内置版本。 */
    private boolean dirReady() {
        File dir = new File(bookkeepingDir);
        return new File(dir, "spaces/default/records.jsonl").isFile();
    }

    private boolean looksLikeBookkeepingDir(File dir) {
        return new File(dir, "app.py").isFile()
                || new File(dir, "spaces/default/records.jsonl").isFile()
                || new File(dir, "records.jsonl").isFile();
    }

    private String resolveDir(Intent intent, SharedPreferences prefs) {
        String extra = intent != null ? intent.getStringExtra("bookkeeping_dir") : null;
        if (isAllowedDir(extra)) {
            prefs.edit().putString("bookkeeping_dir", extra).apply();
            return extra;
        }
        String saved = prefs.getString("bookkeeping_dir", DEFAULT_DIR);
        return isSafeUserDir(saved) ? saved : DEFAULT_DIR;
    }

    /** 首次打开的指引：先授权，再确认文件夹，最后启动。 */
    private void refreshGuide() {
        if (loadInProgress || webView == null) {
            return;
        }
        findViewById(R.id.status_panel).setVisibility(View.VISIBLE);
        webView.setVisibility(View.GONE);
        if (!hasStorageAccess()) {
            statusText.setText("第 1 步：允许 App 访问手机存储。\n"
                    + "点下面“去允许访问所有文件”，在系统设置里打开“允许访问所有文件”，"
                    + "然后返回本页。");
            return;
        }
        File dir = new File(bookkeepingDir);
        StringBuilder sb = new StringBuilder();
        sb.append("第 2 步：确认记账文件夹。\n当前：").append(bookkeepingDir).append('\n');
        if (!dir.isDirectory()) {
            sb.append("这个文件夹不存在。点“选择记账文件夹”重新选。");
        } else if (!new File(dir, "spaces/default/records.jsonl").isFile()) {
            sb.append("文件夹里还没有数据文件（spaces/default/records.jsonl）。"
                    + "把数据文件放进这个文件夹后再点“重试”。");
        } else {
            sb.append("数据文件已就位。点“重试”启动记账服务"
                    + "（文件夹里没有 app.py 时用 App 内置版本）。");
        }
        statusText.setText(sb.toString());
    }

    private void showDirChooser() {
        List<String> candidates = new ArrayList<>();
        if (isSafeUserDir(bookkeepingDir)) {
            candidates.add(bookkeepingDir);
        }
        if (isSafeUserDir(DEFAULT_DIR) && !candidates.contains(DEFAULT_DIR)) {
            candidates.add(DEFAULT_DIR);
        }
        File[] kids = Environment.getExternalStorageDirectory().listFiles();
        if (kids != null) {
            for (File kid : kids) {
                if (!kid.isDirectory() || !looksLikeBookkeepingDir(kid)) {
                    continue;
                }
                String path = kid.getAbsolutePath();
                if (!candidates.contains(path)) {
                    candidates.add(path);
                }
            }
        }
        final String[] items = new String[candidates.size() + 1];
        for (int i = 0; i < candidates.size(); i++) {
            items[i] = candidates.get(i);
        }
        items[candidates.size()] = "手动输入路径…";
        new AlertDialog.Builder(this)
                .setTitle("选择记账文件夹")
                .setItems(items, (dialog, which) -> {
                    if (which < candidates.size()) {
                        applyDir(candidates.get(which));
                    } else {
                        showManualDirDialog();
                    }
                })
                .setNegativeButton("取消", null)
                .show();
    }

    private void showManualDirDialog() {
        final EditText input = new EditText(this);
        input.setText(bookkeepingDir);
        input.setSelectAllOnFocus(true);
        new AlertDialog.Builder(this)
                .setTitle("输入记账文件夹路径")
                .setMessage("例如 /storage/emulated/0/bookkeeping")
                .setView(input)
                .setPositiveButton("确定", (dialog, which) ->
                        applyDir(input.getText().toString()))
                .setNegativeButton("取消", null)
                .show();
    }

    private void applyDir(String raw) {
        String path = raw == null ? "" : raw.trim();
        File dir = new File(path);
        String canonical;
        try {
            canonical = dir.getCanonicalPath();
        } catch (IOException e) {
            canonical = "";
        }
        if (!isSafeUserDir(canonical) || !dir.isDirectory()) {
            Toast.makeText(this, "文件夹不存在，或不在手机存储里",
                    Toast.LENGTH_LONG).show();
            return;
        }
        bookkeepingDir = canonical;
        prefs.edit().putString("bookkeeping_dir", canonical).apply();
        dirText.setText("记账文件夹：" + canonical);
        if (serviceStarted) {
            Toast.makeText(this, "已切换，重启 App 后生效", Toast.LENGTH_LONG).show();
        } else {
            refreshGuide();
        }
    }

    private boolean hasStorageAccess() {
        if (Build.VERSION.SDK_INT >= 30) {
            return Environment.isExternalStorageManager();
        }
        return checkSelfPermission(Manifest.permission.READ_EXTERNAL_STORAGE)
                == PackageManager.PERMISSION_GRANTED
                && checkSelfPermission(Manifest.permission.WRITE_EXTERNAL_STORAGE)
                == PackageManager.PERMISSION_GRANTED;
    }

    private void requestStorageAccess() {
        if (Build.VERSION.SDK_INT >= 30) {
            openAllFilesSettings();
        } else {
            requestPermissions(new String[]{
                    Manifest.permission.READ_EXTERNAL_STORAGE,
                    Manifest.permission.WRITE_EXTERNAL_STORAGE}, REQ_STORAGE);
        }
    }

    private void updatePermButton() {
        boolean granted = hasStorageAccess();
        permButton.setVisibility(granted ? View.GONE : View.VISIBLE);
        if (!granted && webView != null) {
            refreshGuide();
        }
    }

    private void openAllFilesSettings() {
        try {
            Intent intent = new Intent(
                    Settings.ACTION_MANAGE_APP_ALL_FILES_ACCESS_PERMISSION,
                    Uri.parse("package:" + getPackageName()));
            startActivity(intent);
        } catch (Exception e) {
            startActivity(new Intent(Settings.ACTION_MANAGE_ALL_FILES_ACCESS_PERMISSION));
        }
    }

    private void startServerAndLoad() {
        if (loadInProgress) {
            return;
        }
        if (!hasStorageAccess()) {
            updatePermButton();
            return;
        }
        if (!dirReady()) {
            refreshGuide();
            return;
        }
        autoStarted = true;
        serviceStarted = true;
        loadInProgress = true;
        retryButton.setEnabled(false);
        webView.setVisibility(View.GONE);
        findViewById(R.id.status_panel).setVisibility(View.VISIBLE);
        statusText.setText("正在启动本地记账服务…");

        Intent svc = new Intent(this, BookkeepingService.class);
        svc.putExtra("bookkeeping_dir", bookkeepingDir);
        startForegroundService(svc);

        loadThread = new Thread(() -> {
            boolean ok = false;
            for (int i = 0; i < 120; i++) {
                if (destroyed || Thread.currentThread().isInterrupted()) {
                    return;
                }
                if (probe()) {
                    ok = true;
                    break;
                }
                try {
                    Thread.sleep(500);
                } catch (InterruptedException e) {
                    return;
                }
            }
            final boolean okF = ok;
            final String errF = ok ? null : fetchLoaderError();
            runOnUiThread(() -> {
                loadInProgress = false;
                if (destroyed) {
                    return;
                }
                retryButton.setEnabled(true);
                if (okF) {
                    findViewById(R.id.status_panel).setVisibility(View.GONE);
                    webView.setVisibility(View.VISIBLE);
                    setupWebViewOnce();
                    webView.loadUrl(baseUrl() + "/");
                } else {
                    StringBuilder msg = new StringBuilder();
                    msg.append("记账服务没起来。\n")
                            .append("当前文件夹：").append(bookkeepingDir).append('\n');
                    if (!hasStorageAccess()) {
                        msg.append("还没有存储权限，请先点“去允许访问所有文件”。\n");
                    }
                    msg.append("请检查：\n")
                            .append("① 文件夹选对了吗？点“选择记账文件夹”可以改。\n")
                            .append("② 文件夹里有没有数据文件 spaces/default/records.jsonl？\n")
                            .append("③ app.py 可以放在文件夹里更新；没有时用 App 内置版本。\n")
                            .append("确认后点“重试”。");
                    if (errF != null && !errF.isEmpty()) {
                        msg.append("\n\n").append(errF);
                    }
                    statusText.setText(msg.toString());
                }
            });
        }, "bookkeeping-probe");
        loadThread.start();
    }

    /** 当前 APK 的 versionName，显示在启动页和通知里，方便确认装的是哪一版。 */
    private String versionName() {
        try {
            return getPackageManager().getPackageInfo(getPackageName(), 0).versionName;
        } catch (Exception e) {
            return "";
        }
    }

    /** 逐个候选端口探活：/month 返回 200 且页面带记账标记才算找到，
     * 避免把占用 8899 的其他服务（如 VNT 面板）误认成记账服务。 */
    private boolean probe() {
        for (int port : CANDIDATE_PORTS) {
            if (probePort(port)) {
                selectedPort = port;
                return true;
            }
        }
        return false;
    }

    private boolean probePort(int port) {
        HttpURLConnection c = null;
        try {
            c = (HttpURLConnection) new URL(
                    "http://127.0.0.1:" + port + "/month").openConnection();
            c.setConnectTimeout(1000);
            c.setReadTimeout(1500);
            if (c.getResponseCode() != 200) {
                return false;
            }
            StringBuilder body = new StringBuilder();
            try (BufferedReader r = new BufferedReader(new InputStreamReader(
                    c.getInputStream(), StandardCharsets.UTF_8))) {
                char[] buf = new char[4096];
                int n;
                while ((n = r.read(buf)) > 0 && body.length() < 65536) {
                    body.append(buf, 0, n);
                }
            }
            String html = body.toString();
            return html.contains("bk-mode") || html.contains("记账");
        } catch (IOException e) {
            return false;
        } finally {
            if (c != null) {
                c.disconnect();
            }
        }
    }

    private String fetchLoaderError() {
        try {
            if (!Python.isStarted()) {
                return "Python 未启动";
            }
            PyObject loader = Python.getInstance().getModule("loader");
            PyObject err = loader.callAttr("error_summary");
            return err != null ? err.toString() : "";
        } catch (Exception e) {
            return e.toString();
        }
    }

    private void setupWebViewOnce() {
        if (webViewReady) {
            return;
        }
        webViewReady = true;
        webView.getSettings().setJavaScriptEnabled(true);
        webView.getSettings().setDomStorageEnabled(true);
        webView.getSettings().setAllowFileAccess(false);
        webView.getSettings().setAllowContentAccess(false);
        webView.setWebViewClient(new WebViewClient() {
            @Override
            public void onReceivedError(WebView view, WebResourceRequest request,
                    WebResourceError error) {
                if (!request.isForMainFrame() || destroyed) {
                    return;
                }
                statusText.setText("页面打不开：" + error.getDescription()
                        + "\n点“重试”重新启动服务。");
                findViewById(R.id.status_panel).setVisibility(View.VISIBLE);
                view.setVisibility(View.GONE);
            }
        });
    }

    @Override
    @SuppressWarnings("deprecation")
    public void onBackPressed() {
        if (webView != null && webView.getVisibility() == View.VISIBLE && webView.canGoBack()) {
            webView.goBack();
        } else {
            super.onBackPressed();
        }
    }
}
