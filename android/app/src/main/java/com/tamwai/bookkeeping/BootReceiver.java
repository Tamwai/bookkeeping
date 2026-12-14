package com.tamwai.bookkeeping;

import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;

/** 开机后自动把记账服务拉起来，不用每次手动打开 App。 */
public class BootReceiver extends BroadcastReceiver {
    @Override
    public void onReceive(Context context, Intent intent) {
        if (Intent.ACTION_BOOT_COMPLETED.equals(intent.getAction())) {
            SharedPreferences prefs =
                    context.getSharedPreferences("bookkeeping", Context.MODE_PRIVATE);
            String dir = prefs.getString("bookkeeping_dir", MainActivity.DEFAULT_DIR);
            if (!MainActivity.isSafeUserDir(dir)) {
                dir = MainActivity.DEFAULT_DIR;
            }
            Intent svc = new Intent(context, BookkeepingService.class);
            svc.putExtra("bookkeeping_dir", dir);
            context.startForegroundService(svc);
        }
    }
}
