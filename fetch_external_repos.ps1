param(
    [switch]$IncludeCfdSolvers
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $MyInvocation.MyCommand.Path

$LeanRepos = @(
    @{ Path = "lean_proofs\buckmaster-navier-stokes"; Url = "https://github.com/tristanbuckmaster/navier-stokes.git"; Rev = "ad53419" },
    @{ Path = "lean_proofs\LeanMillenniumPrizeProblems"; Url = "https://github.com/lean-dojo/LeanMillenniumPrizeProblems.git"; Rev = "603053d" },
    @{ Path = "lean_proofs\NavierStokesAndEuler"; Url = "https://github.com/openai/NavierStokesAndEuler.git"; Rev = "f9e8bc5" },
    @{ Path = "lean_proofs\NavierStokesMathlib"; Url = "https://github.comvladimirberestnev0-droid/NavierStokesMathlib.git"; Rev = "f0d7aee" }
)

$CfdRepos = @(
    @{ Path = "cfd_solvers\cfd3d"; Url = "https://github.com/chrismile/cfd3d.git"; Rev = "5943ae7" },
    @{ Path = "cfd_solvers\CFDPython"; Url = "https://github.com/barbagroup/CFDPython.git"; Rev = "92c8220" },
    @{ Path = "cfd_solvers\navier-stokes-solvers"; Url = "https://github.com/DiogoRibeiro7/navier-stokes-solvers.git"; Rev = "16cec74" },
    @{ Path = "cfd_solvers\py2d"; Url = "https://github.com/envfluids/py2d.git"; Rev = "443b308" },
    @{ Path = "cfd_solvers\spectralDNS"; Url = "https://github.com/spectralDNS/spectralDNS.git"; Rev = "835b01b" }
)

function Sync-RepoList($Items) {
    foreach ($item in $Items) {
        $dest = Join-Path $Root $item.Path
        if (-not (Test-Path $dest)) {
            Write-Host "[CLONE] $($item.Path) @ $($item.Rev)" -ForegroundColor Cyan
            New-Item -ItemType Directory -Force -Path (Split-Path -Parent $dest) | Out-Null
            git clone $item.Url $dest
            git -C $dest checkout $item.Rev
        } else {
            Write-Host "[SKIP]  $($item.Path) already exists" -ForegroundColor DarkGray
        }
    }
}

Sync-RepoList $LeanRepos
if ($IncludeCfdSolvers) {
    Sync-RepoList $CfdRepos
}
Write-Host "[DONE] External repositories synchronized." -ForegroundColor Green