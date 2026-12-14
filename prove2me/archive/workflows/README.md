# Historical Prove2Me workflows

The original compiler audit, staging, replay, reconciliation and mission-draft workflows are retained here unchanged for provenance. They are not active GitHub Actions workflows. They refer to private-era artifacts and were designed for an authenticated staging session, not for public CI or general reproduction.

The historical scripts and workflow files must not be re-run with a live submission credential unless explicitly authorized. The normal credential-free Lean CI is in `.github/workflows/lean-ci.yml`. Removing these files from the active workflow directory does not erase old Actions runs or their logs; old runs may still have historical workflow definitions. Before making the repository public, review the retained logs/artifacts and remove the obsolete repository-level Prove2Me secret via repository Settings.
