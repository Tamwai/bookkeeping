package com.tamwai.bookkeeping;

import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.PendingIntent;
import android.app.Service;
import android.content.Intent;
import android.content.SharedPreferences;
import android.os.IBinder;
import android.util.Log;

import com.chaquo.python.PyObject;
import com.chaquo.python.Python;
import com.chaquo.python.android.AndroidPlatform;

import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;

/** 前台服务：在后台跑记账 Python 服务，防止 App 切到后台就被系统杀掉。 */
public class BookkeepingService extends Service {
    private static final String TAG = "BookkeepingService";
    private static final String CHANNEL_ID = "bookkeeping";
    private static final int NOTIF_ID = 1;

    @Override
    public void onCreate() {
        super.onCreate();
        createChannel();
        startForeground(NOTIF_ID, buildNotification("记账服务正在运行（安装包 v" + versionName() + "）"));
    }

    private String versionName() {
        try {
            return getPackageManager().getPackageInfo(getPackageName(), 0).versionName;
        } catch (Exception e) {
            return "";
        }
    }

    @Override
    public int onStartCommand(Intent intent, int flags, int startId) {
        String dir = intent != null ? intent.getStringExtra("bookkeeping_dir") : null;
        if (dir == null || dir.isEmpty()) {
            // START_STICKY 被系统重建时 intent 为 null，用保存的目录，避免退回默认目录。
            SharedPreferences prefs = getSharedPreferences("bookkeeping", MODE_PRIVATE);
            dir = prefs.getString("bookkeeping_dir", MainActivity.DEFAULT_DIR);
        }
        if (!MainActivity.isSafeUserDir(dir)) {
            dir = MainActivity.DEFAULT_DIR;
        }
        final String dirF = dir;
        new Thread(() -> {
            try {
                if (!Python.isStarted()) {
                    Python.start(new AndroidPlatform(BookkeepingService.this));
                }
                Python py = Python.getInstance();
                PyObject loader = py.getModule("loader");
                loader.callAttr("set_dir", dirF);
                loader.callAttr("set_bundled_app", extractBundledApp());
                loader.callAttr("start_server");
            } catch (Exception e) {
                // 界面会从 loader.error_summary() 取详细原因，这里至少留下日志。
                Log.e(TAG, "启动记账服务失败", e);
                ((NotificationManager) getSystemService(NOTIFICATION_SERVICE))
                        .notify(NOTIF_ID,
                                buildNotification("记账服务启动失败，请打开 App 查看"));
            }
        }, "bookkeeping-start").start();
        return START_STICKY;
    }

    /** 把 APK 内置的 app.py 解压到 App 私有目录，供启动器在文件夹缺少 app.py 时兜底。 */
    private String extractBundledApp() {
        File out = new File(getFilesDir(), "bundled-app.py");
        try (InputStream in = getAssets().open("app.py");
             FileOutputStream os = new FileOutputStream(out)) {
            byte[] buf = new byte[8192];
            int n;
            while ((n = in.read(buf)) > 0) {
                os.write(buf, 0, n);
            }
            return out.getAbsolutePath();
        } catch (IOException e) {
            Log.w(TAG, "读取 APK 内置 app.py 失败", e);
            return "";
        }
    }

    private Notification buildNotification(String text) {
        Intent open = new Intent(this, MainActivity.class);
        PendingIntent pi = PendingIntent.getActivity(this, 0, open,
                PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE);
        return new Notification.Builder(this, CHANNEL_ID)
                .setContentTitle("记账")
                .setContentText(text)
                .setSmallIcon(android.R.drawable.ic_menu_edit)
                .setContentIntent(pi)
                .setOngoing(true)
                .build();
    }

    private void createChannel() {
        NotificationChannel ch = new NotificationChannel(
                CHANNEL_ID, "记账服务", NotificationManager.IMPORTANCE_LOW);
        ch.setDescription("记账本地服务在后台运行");
        ((NotificationManager) getSystemService(NOTIFICATION_SERVICE))
                .createNotificationChannel(ch);
    }

    @Override
    public IBinder onBind(Intent intent) {
        return null;
    }
}
