# Verification guide

The [manuscript](AnalyticArguments/Thomson18.pdf) proves the reductions and explains the inequalities checked by the programs. The paths in its verification table are relative to [Certificates](Certificates/). Run the shell commands below from the repository root.

## Environment

The tested system was little-endian Linux x86-64 on an AMD EPYC 9355P. Use Bash, Git for local object hashes, GNU core utilities, GNU tar, and a C++20 compiler supporting signed 128-bit integers and OpenMP. The programs invoke `g++` and `python`. Use a writable checkout on a filesystem that permits execution, and leave Python assertions enabled.

| Component | Tested version or requirement |
|:---|:---|
| GCC / g++ | 15.3.0 |
| Python | 3.12.16 with lzma, gzip and zip support |
| python-flint and gmpy2 | 0.8.0 and 2.3.2 |
| NumPy, SciPy and Clarabel for reconstruction | 2.5.5, 1.18.1 and 0.11.1 |
| BLAS and LAPACK for the spectral test | Linkable using `-lblas` and `-llapack` |

For a fresh Python environment for all routes, use the [tested package versions](requirements.txt).

```bash
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
```

The direct route only needs the first two Python packages, `python-flint` and `gmpy2`. It uses no numerical optimizer or LAPACK. Install the system compiler, OpenMP runtime, Git and any system libraries separately. The manuscript is already typeset.

## Choose a full replay

### Compact checkout

```bash
WORKERS=8 bash check.sh
```

This is the smallest distribution. No network access or external proof repository is required once the dependencies are installed. The program rebuilds the large factor streams from compact descriptions in temporary storage. Allow several GB of temporary space. Some stages use processor-specific instructions. A different CPU, compiler or numerical library can change reconstructed factors. An unsuccessful check or a mismatch with a required uncompressed digest stops verification. In that case use the direct route.

### Direct verification with stored factors

```bash
bash Witnesses/fetch.sh
WORKERS=8 bash check.sh --direct
```

The [installer](Witnesses/README.md) checks the four release tar files before extracting them, then checks all 1,598 files against the committed manifest. A pre-existing archive directory can be passed explicitly.

```bash
WORKERS=8 bash check.sh --direct /path/to/archive
```

The directory must contain `whole/`, `zonal/`, `alternatives/` and `fixed/`. This route verifies all the first-pass factors using the integer checker in [direct.cpp](Certificates/N18/proof/direct.cpp). It replaces the spectral step with a second proof using Legendre inequalities. The remaining graph lists must match exactly.

### Stored trees with the rank-three test

```bash
WORKERS=8 bash check.sh --trees /path/to/archive
```

This route requires only `zonal/`, `alternatives/` and `fixed/`, approximately 2 GB. It runs the compact first pass and reads the saved subdivision trees. The archive path can be omitted for an installation under `Witnesses/archive/`.

## Interpreting a replay

The launcher first verifies the selected archive, if any, and [the certificate manifest](Certificates/SHA256SUMS). It then runs the two-height check and supplementary arithmetic audits. [The main script](Certificates/N18/proof/verify.sh) starts eight concurrent groups. `WORKERS` controls the pools within groups, so total CPU use can exceed that value. Output is collected by group and can pause while a calculation is running.

Require a zero exit status and the final two lines

```text
PASS: 70 = 50 subdivided + 3 whole boxes + 2 marked + 14 deletions + 1 candidate
PASS all N18 finite proof obligations. See AnalyticArguments/PROOF.md for the mathematical argument.
```

The covering enumeration either excludes a graph or locates a full adjacency match. The whole-graph stage reproduces six exact output lists. The subdivision stage checks those lists, including four explicit relabellings, and matches its remaining keys with the queue. The final ledger checks that every queue record has exactly one route. Short graph names are indices. Full adjacency records and explicit permutations determine the comparisons.

The [replay transcripts](Verification/README.md) document successful runs. The mathematical argument, case coverage and certified lower bounds are the evidence for the theorem. A transcript or checksum alone cannot establish the result.

## Smaller checks

```bash
bash check.sh --local
```

This tests the two-dimensional critical point, the local comparison for arbitrary configurations, the symmetry computation, and the conversion from saved graph labels to interval boxes. It does not check global coverage. The individual steps below can also be run without a C++ build.

```bash
cd Certificates
python -B N18/proof/rings.py
python -B N18/proof/front.py local
python -B N18/bridge/deletion.py
python -B N18/proof/ledger.py
```

The third command checks the common penalty for the candidate and fourteen deletion graphs. The final command verifies only the partition of the remaining keys.

## Rebuilding the manuscript

The editable source is [PROOF.md](AnalyticArguments/PROOF.md). Copy it and [pdf.py](AnalyticArguments/pdf.py) to a scratch directory. Set `PANDOC` to an absolute path to the Pandoc executable and run `python -B pdf.py` there. The optional build used Pandoc 3.9, Typst 0.15.2, ReportLab 5.1.3, pypdf 7.4.0, PyMuPDF 2.2 and Pillow 13.0.0. It produces the PDF and inspection images.

To rebuild the README figure from the recorded graph, run `python -B AnalyticArguments/diagram.py` from the repository root. It needs only the Python standard library. The drawing is illustrative and does not enter the proof.
