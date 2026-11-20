param([string]$Backend = 'target\debug\rustc_codegen_forge.dll')
$ErrorActionPreference = 'Stop'
$env:FORGE_EXPERIMENTAL_WINDOWS='1'
$plugin="-Zcodegen-backend=$((Resolve-Path $Backend).Path)"
foreach ($provider in @('forge','llvm')) {
 $dir="target/cross-$provider-$([guid]::NewGuid())"
 $null=New-Item -ItemType Directory -Force $dir
 $p=@()
 $c=@()
 if ($provider -eq 'forge') {$p+= $plugin} else {$c+= $plugin}
 rustc @p --edition=2021 tests/windows-arm64/provider.rs --crate-type=lib --emit=obj -O -Cpanic=abort -o "$dir/provider.o"
 if ($LASTEXITCODE) {throw "compile provider $provider"}
 @('EXPORTS','check_shared','check_variadic','forge_shared DATA') | Set-Content -Encoding ASCII "$dir/provider.def"
 gcc -shared "$dir/provider.def" "$dir/provider.o" -o "$dir/provider.dll" "-Wl,--out-implib,$dir/libprovider.dll.a"
 if ($LASTEXITCODE) {throw "link provider $provider"}
 rustc @c --edition=2021 tests/windows-arm64/consumer.rs --crate-type=lib --emit=obj -O -Cpanic=abort -o "$dir/consumer.o"
 if ($LASTEXITCODE) {throw "compile consumer $provider"}
 gcc -nostdlib '-Wl,-e,mainCRTStartup' '-Wl,--disable-auto-import' "$dir/consumer.o" "-L$dir" -lprovider -o "$dir/check.exe"
 if ($LASTEXITCODE) {throw "link consumer $provider"}
 & ".\$dir/check.exe"
 if ($LASTEXITCODE) {throw "consumer exit $LASTEXITCODE ($provider provider)"}
 Remove-Item -Recurse $dir
 Write-Output "passed with $provider provider"
}
