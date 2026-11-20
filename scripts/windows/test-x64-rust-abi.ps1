param([string]$Backend = 'target\debug\rustc_codegen_forge.dll')
$ErrorActionPreference='Stop'
$env:FORGE_EXPERIMENTAL_WINDOWS='1'
# The dynamic standard library lives alongside rustc's target rlibs.
$env:PATH="$(rustc --print target-libdir);$env:PATH"
$plugin="-Zcodegen-backend=$((Resolve-Path $Backend).Path)"
foreach ($kind in @('rlib','dylib')) {
 foreach ($provider in @('forge','llvm')) {
  $dir=New-Item -ItemType Directory -Force "target\mixed-$kind-$provider-$([guid]::NewGuid())"
  $p=@()
  $c=@()
  if ($provider -eq 'forge') {$p+=$plugin} else {$c+=$plugin}
  $ext=if ($kind -eq 'rlib') {'libabi_provider.rlib'} else {'abi_provider.dll'}
  $pref=@()
  if ($kind -eq 'dylib') {$pref+='-Cprefer-dynamic'}
  rustc @p @pref --edition=2021 -O "--crate-type=$kind" --crate-name abi_provider tests/windows-x64/abi_provider.rs -o "$dir\$ext"
  if ($LASTEXITCODE) {throw "provider $provider $kind compile"}
  rustc @c @pref --edition=2021 -O --extern "abi_provider=$dir\$ext" tests/windows-x64/abi_consumer.rs -o "$dir\check.exe"
  if ($LASTEXITCODE) {throw "consumer $provider $kind compile"}
  & "$dir\check.exe"
  if ($LASTEXITCODE) {throw "$provider $kind run $LASTEXITCODE"}
  Write-Output "$provider $kind matched"
  Remove-Item -Recurse $dir
 }
}
