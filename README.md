# The Thomson problem for 18 points

[Read the proof (PDF)](AnalyticArguments/Thomson18.pdf) · [Mathematical argument](AnalyticArguments/PROOF.md) · [Verification guide](VERIFY.md) · [Full witnesses](https://github.com/lukasliehr/Thomson-18-Points/releases/tag/v1.0.0)

This repository contains a computer-assisted proof that the Coulomb energy of 18 distinct points on the unit sphere has **a unique global minimizer up to orthogonal transformations and relabelling**. We count each unordered pair once.

$$
E(x_1,\ldots,x_{18})=\sum_{1\le i<j\le18}\frac{1}{\lVert x_i-x_j\rVert},\qquad x_i\in S^2.
$$

## The minimizer

Take the north and south poles and four squares at heights $A,B,-B,-A$. Starting at the top, the first vertex of each square has longitude $0,\pi/4,0,\pi/4$, respectively. The other three vertices follow at quarter turns. The full symmetry group is $D_{4d}$ of order 16.

![The contact graph and the alternating longitudes of the four squares](AnalyticArguments/configuration.svg)

| Quantity | Decimal prefix |
|:---|---:|
| $A$ | 0.675147168450299624849663852419 |
| $B$ | 0.203410424343164995954981158919 |
| Minimum energy | 120.084467447492318643087986380226 |

Section 18 of the [proof](AnalyticArguments/Thomson18.pdf) characterizes the two heights as the unique critical point of the restricted energy in an explicit rectangle. It gives rigorous intervals of width $10^{-90}$ for the heights and $10^{-100}$ for the minimum energy.

## Verify the proof

From the repository root, with the [build dependencies](VERIFY.md) installed, run

```bash
WORKERS=8 bash check.sh
```

This checks the compact certificates in the checkout. For a replay without numerical optimization, download the stored factors from the release using the GitHub CLI and run

```bash
bash Witnesses/fetch.sh
WORKERS=8 bash check.sh --direct
```

Both routes verify the inequalities and case coverage. The compact route regenerates some rounded factors and can depend on the processor and compiler. The direct route uses approximately 3.8 GB of [stored witnesses](Witnesses/README.md). To check only the heights, energy enclosure and local calculation, run `bash check.sh --local`.

## How the global argument works

1. **Constrain the contact graph.** Join pairs with inner product at least $0.37$. Stationarity and positive kernel inequalities force a 3-connected sphere map with degrees 4 through 6 and at most five quadrilateral faces. All other faces are triangles.
2. **Cover every admissible map.** Starting with the octahedron, enumerate triangulations and reverse the insertion of diagonals. Nine inequalities on pair counts reduce the verification to 2,612,771 graph records.
3. **Exclude alternatives.** The compact proof uses the rank-three Gram matrix bound and labelled Legendre inequalities. The direct proof uses stored Legendre factors for the entire first pass. Both give the same 3,503 remaining records. Subdivision reduces them to 70.
4. **Prove uniqueness.** Further bounds exclude 55 graphs. A single penalized inequality covers the other 15, eliminating 14 edge deletions and confining the candidate to Gram distance below $0.0311$. Local uniqueness holds throughout a ball of radius $0.0865$. The symmetry follows from uniqueness.

The global search allows arbitrary configurations. In particular it assumes neither antipodal points nor square rings.

## Repository guide

| Location | Contents |
|:---|:---|
| [AnalyticArguments](AnalyticArguments/) | Manuscript, editable source, diagram and typesetting tools |
| [Certificates](Certificates/README.md) | Proof programs, graph records, compact witnesses and checksums |
| [Verification](Verification/README.md) | Replay logs and checks on the final case partition |
| [Witnesses](Witnesses/README.md) | Installer and checksums for the four release assets |
| [SOURCES.md](SOURCES.md) | Methods and code inherited from the 15- and 16-point proofs |

The proof is available for independent mathematical and implementation review. It has not been independently peer reviewed. No proof assistant is required.
