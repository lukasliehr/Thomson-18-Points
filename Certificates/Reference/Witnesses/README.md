# Stored witnesses

The [v1.0.0 release](https://github.com/lukasliehr/Thomson-18-Points/releases/tag/v1.0.0) carries four tar files for verification without numerical optimization. All files needed for compact reconstruction are already in the Git checkout.

| Release asset | Contents | Size in bytes |
|---|---|---:|
| `thomson18-whole.tar` | 645 blocks of whole-graph Legendre factors | 1,781,964,800 |
| `thomson18-zonal.tar` | 53 factor streams for 3,433 graphs | 194,969,600 |
| `thomson18-alternatives.tar` | The 50 further graph exclusions | 1,468,784,640 |
| `thomson18-fixed.tar` | 844 ordered trees and their cut data | 338,677,760 |

From the repository root, with the GitHub CLI authenticated for this repository, run

```bash
bash Witnesses/fetch.sh
WORKERS=8 bash check.sh --direct
```

For offline use, download all four tar files to one directory and run `bash Witnesses/fetch.sh /path/to/downloads`. The files are already compressed internally. Allow about 8 GB of free space during installation. The installed archive occupies about 3.8 GB.

The script checks [the four asset digests](SHA256SUMS) before extraction and [the individual file digests](archive.sha256) before installing the result under `Witnesses/archive/`. Repeating it checks the existing installation. The main verifier also checks the relevant file hashes on each direct run and proves the inequalities again.

The [verification guide](../VERIFY.md) describes the default compact replay and the intermediate option using only the three tree archives.
