# Prepare the GNU release driver and backend with their detached DWARF files.
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Destination,
    [string]$Release
)
$ErrorActionPreference = 'Stop'
if (!$Release) { $Release = Join-Path $PSScriptRoot '..\..\target\release' }
$releaseDir = (Resolve-Path -LiteralPath $Release).Path
$destinationDir = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Destination)
if (Test-Path -LiteralPath $destinationDir) { throw "Destination already exists: $destinationDir" }
$objcopy = (Get-Command objcopy -CommandType Application).Source
$parent = [System.IO.Path]::GetDirectoryName($destinationDir)
$stage = Join-Path $parent ('.forge-package-' + [guid]::NewGuid())
$null = [System.IO.Directory]::CreateDirectory($stage)
try {
    Push-Location -LiteralPath $stage
    try {
        foreach ($name in @('forge.exe', 'rustc_codegen_forge.dll')) {
            $source = Join-Path $releaseDir $name
            & $objcopy --only-keep-debug $source "$name.debug"
            if ($LASTEXITCODE) { throw "Cannot extract the symbols from $source" }
            & $objcopy --strip-debug "--add-gnu-debuglink=$name.debug" $source $name
            if ($LASTEXITCODE) { throw "Cannot package $source" }
        }
        $marker = Join-Path $releaseDir 'rustc_codegen_forge.rustc-version'
        if (Test-Path -LiteralPath $marker) { Copy-Item -LiteralPath $marker -Destination . }
    } finally {
        Pop-Location
    }
    [System.IO.Directory]::Move($stage, $destinationDir)
    Write-Output $destinationDir
} finally {
    if (Test-Path -LiteralPath $stage) { Remove-Item -LiteralPath $stage -Recurse -Force }
}
