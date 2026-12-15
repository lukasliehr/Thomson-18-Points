# Verification records

All paths in the [proof](../AnalyticArguments/PROOF.md) to program files are relative to [Certificates](../Certificates/). For the commands and dependencies see [VERIFY.md](../VERIFY.md). The transcripts report the outcome of executable checks. They are not inputs to those checks.

## Final partition

| Route | Graphs | Evidence |
|:---|---:|:---|
| Subdivision | 50 | [1,808,492 checked leaves](../Certificates/N18/alternatives/trees.csv) |
| Full labelled boxes | 3 | [Three strict energy bounds](../Certificates/N18/typed/verify.py) |
| Ordered cuts | 2 | [415,236 energy leaves and two terminal boxes](../Certificates/N18/bridge/flip.py) |
| Deleted edges | 14 | [One comparison shared with the candidate](../Certificates/N18/bridge/deletion.py) |
| Candidate | 1 | [Localization](../Certificates/N18/bridge/deletion.py) and [local uniqueness](../Certificates/study/local.py) |
| **Total** | **70** | [Full graph records](../Certificates/zonal/n18-queue.csv) |

For a direct comparison of all 70 keys, see [cases.tsv](cases.tsv). The [executable ledger](../Certificates/N18/proof/ledger.py) reconstructs the partition and rejects missing or duplicate coverage.

## Replay logs

- [direct.log](direct.log) verifies the four installed witness archives without numerical optimization.
- [compact.log](compact.log) records the first pass with the spectral bound and the reconstruction of the large trees.
- [instrumented.log](instrumented.log) records the extra direct replay with compiler checks for signed overflow, invalid shifts and integer division by zero.

The compact and instrumented logs record the core verifier before the repository reorganization. The direct transcript includes the supplementary audits. Reproduce the instrumented check using `WORKERS=10 bash Verification/instrumented.sh` after installing the full witnesses.

The runs used little-endian Linux, GCC 15.3.0 and Python 3.12.16. Machine-specific working-directory prefixes in the transcripts are replaced by `<checkout>` or `<archive>`. Program output may differ in order, temporary names and timing. Require a zero exit status for a fresh run.
