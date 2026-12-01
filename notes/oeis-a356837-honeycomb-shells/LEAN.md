# Kernel proof for the published 569-state tree

The two end theorems are `A356837.pathCount_recurrence` and `A356837.pathCount_series` in `HoneycombSeries.lean`. Both concern `pathCount n`, the cardinality of an explicitly constructed finite type of root-to-depth-`n` paths in the published tree. Paths distinguish individual child ports, including ports with the same endpoint state. The conclusion holds for every natural number `n`.

Celińska-Kopczyńska and Kopczyński’s geodesic-tree result identifies these path counts with the shell counts of the hyperbolic honeycomb. This is the geometric result used in the mathematical proof. The Lean files start at their published integer transition table. [Paper, §§2, 4 and Appendix B](https://arxiv.org/abs/2208.13816) · [Authors’ data, Figshare v1](https://doi.org/10.6084/m9.figshare.20713306.v1)

| File | What it establishes |
| --- | --- |
| HoneycombData.lean | Integer encoding of the incoming child ports and the finite witness vectors. |
| HoneycombModel.lean | The transfer map and the root population, with a lemma identifying each input port's contribution. |
| HoneycombCertificate.lean | Checks nine successive population vectors at each of 569 destinations, together with every coordinate of the ninth residual. |
| Honeycomb.lean | Proves propagation by linearity, checks the initial totals, and derives the all-layer recurrence. |
| HoneycombPaths.lean | Identifies each population entry with the cardinality of the finite type of labelled paths ending in that state. |
| WuSeries.lean | Derives the proposed generating function algebraically from eight initial values and the seven-term recurrence. |
| HoneycombSeries.lean | Specializes both conclusions to the cardinalities of all labelled paths. |

## Reproduction

Download [honeycombs.zip](https://ndownloader.figshare.com/files/36929170). The Figshare record labels the original code and data GPL 3.0+. The generator verifies the archive SHA-256, parses `honeycombs/dumps/353h.txt`, and preserves the multiplicity of each child port. From the directory containing the Lean sources, run

```sh
PYTHONDONTWRITEBYTECODE=1 python3 generate_tree_data.py honeycombs.zip > HoneycombData.lean
python3 -c 'import hashlib, pathlib; assert hashlib.sha256(pathlib.Path("HoneycombData.lean").read_bytes()).hexdigest() == "173bb08d556f348e99c2b95bd13f9027031a9164c8d4a17a3205ed4545a3e5d8"'
```

The local check uses Lean 4.33.1 with the project's pinned Mathlib. From a matching Mathlib-enabled Lake project, point `src` at this source directory, then execute

```sh
src=/absolute/path/to/A356837
out=$(mktemp -d)
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cd "$src"
for mod in HoneycombData HoneycombModel HoneycombCertificate Honeycomb WuSeries HoneycombPaths HoneycombSeries; do
  lean -j1 -DElab.async=false -DautoImplicit=false -R . -o "$out/$mod.olean" "$mod.lean" || exit 1
done
```

Running `#print axioms A356837.pathCount_series` after `import HoneycombSeries` audits the dependency closure. The official site's earlier algebraic statement defines its numerical sequence by the recurrence. These modules instead define the counts from paths in the state table. [Existing statement and proof discussion](https://github.com/lefttosolve2/open-math-agents/pull/173022)
