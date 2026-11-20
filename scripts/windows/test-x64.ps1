# Run from the Forge checkout with the matching nightly's bin directory on PATH.
param(
    [string]$Backend = 'target\debug\rustc_codegen_forge.dll',
    [string[]]$Programs = @('hello', 'arith'),
    [int[]]$OptLevels = @(0, 3),
    [ValidateSet('abort', 'unwind')][string]$Panic = 'abort'
)
$ErrorActionPreference = 'Stop'
$env:FORGE_EXPERIMENTAL_WINDOWS = '1'
$dll = (Resolve-Path $Backend).Path
$dir = New-Item -ItemType Directory -Force "target\win64-parity-$([guid]::NewGuid())"
foreach ($name in $Programs) {
    $source = "tests\rust\$name.rs"
    if (!(Test-Path $source)) { $source = "tests\rust_unwind\$name.rs" }
    foreach ($opt in $OptLevels) {
        foreach ($compiler in @('llvm', 'forge')) {
            $exe = Join-Path $dir "$name.O$opt.$compiler.exe"
            $options = @('--edition=2021', '--target', 'x86_64-pc-windows-gnu', "-Cpanic=$Panic", "-Copt-level=$opt")
            if ($compiler -eq 'forge') { $options += "-Zcodegen-backend=$dll" }
            & rustc @options $source -o $exe
            if ($LASTEXITCODE -ne 0) { throw "$compiler compile failed for $name O$opt ($LASTEXITCODE)" }
            # cmd redirects native stdout as bytes (Windows PowerShell transcodes it).
            $stdout = "$exe.stdout"
            & cmd.exe /d /c "`"`"$exe`" > `"$stdout`"`""
            if ($LASTEXITCODE -ne 0) { throw "$compiler run failed for $name O$opt ($LASTEXITCODE)" }
        }
        $llvm = (Get-FileHash "$dir\$name.O$opt.llvm.exe.stdout").Hash
        $forge = (Get-FileHash "$dir\$name.O$opt.forge.exe.stdout").Hash
        if ($llvm -ne $forge) { throw "stdout differs for $name O$opt ($dir)" }
        Write-Output "$name O$opt $Panic matched"
    }
}
Remove-Item -Recurse $dir
