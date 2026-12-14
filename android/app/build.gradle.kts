plugins {
    id("com.android.application")
    id("com.chaquo.python")
}

android {
    namespace = "com.tamwai.bookkeeping"
    compileSdk = 34
    defaultConfig {
        applicationId = "com.tamwai.bookkeeping"
        minSdk = 26
        targetSdk = 34
        versionCode = 2
        versionName = "0.1.1"
        ndk {
            // 只打 arm64-v8a，包更小。
            abiFilters += "arm64-v8a"
        }
    }
    buildTypes {
        release {
            isMinifyEnabled = false
        }
    }
    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
}

chaquopy {
    defaultConfig {
        // 与电脑端一致：Python 3.12（构建机上的 python3 也是 3.12）。
        version = "3.12"
        pyc {
            // 保留 loader.py 源码，方便看报错堆栈。
            src = false
        }
    }
}

// 把仓库里的 server/app.py 打进 APK：记账文件夹缺少 app.py 时用它兜底。
val bundledAppDir = layout.buildDirectory.dir("generated/bundledApp")
val syncBundledApp = tasks.register<Copy>("syncBundledApp") {
    from(rootProject.file("../server/app.py"))
    into(bundledAppDir)
}
android.sourceSets.getByName("main").assets.srcDir(bundledAppDir)
tasks.matching { it.name.startsWith("merge") && it.name.endsWith("Assets") }
    .configureEach { dependsOn(syncBundledApp) }
