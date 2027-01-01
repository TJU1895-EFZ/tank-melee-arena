@echo off
chcp 65001 >nul
setlocal EnableExtensions
title 坦克混战锦标赛 · 本地服务
cd /d "%~dp0"

echo ============================================
echo   坦克混战锦标赛 · 一键启动
echo ============================================
echo.

if not exist "arena\index.html" (
    echo [错误] 未找到 arena\index.html，请把本 bat 放在项目根目录再运行。
    pause
    exit /b 1
)

rem ---- 1) 刷新选手清单（只读文件名，不读脚本内容） ----
where node >nul 2>nul
if %errorlevel%==0 (
    pushd arena
    call node build.mjs
    popd
) else (
    echo [提示] 未检测到 node，跳过清单刷新，沿用现有 bots_manifest.js。
)
echo.

rem ---- 2) 定位 Python ----
set "PY="
where python >nul 2>nul
if %errorlevel%==0 set "PY=python"
if defined PY goto :py_found
where py >nul 2>nul
if %errorlevel%==0 set "PY=py"
:py_found
if not defined PY (
    echo [错误] 未找到 Python，无法启动本地服务。
    echo        备用方案：直接用浏览器打开 arena\index.html 也能观赛。
    pause
    exit /b 1
)

set "PORT=8321"
set "URL=http://localhost:%PORT%/arena/"

rem ---- 3) 端口已被占用：说明服务已在运行，直接开浏览器 ----
netstat -ano | findstr ":%PORT% " | findstr "LISTENING" >nul
if %errorlevel%==0 (
    echo [提示] 端口 %PORT% 已有服务在运行，直接打开浏览器观赛。
    start "" "%URL%"
    ping -n 3 127.0.0.1 >nul
    exit /b 0
)

rem ---- 4) 启动服务：本窗口即服务日志，Ctrl+C 或关闭窗口即停止 ----
echo [启动] %PY% -m http.server %PORT% --bind 127.0.0.1
echo [根目录] %CD%
echo [观赛] %URL%
echo [停止] 本窗口按 Ctrl+C，或直接关闭窗口。
echo.
start "" cmd /c "ping -n 3 127.0.0.1 >nul & start %URL%"
%PY% -m http.server %PORT% --bind 127.0.0.1

echo.
echo 服务已停止。
pause
endlocal