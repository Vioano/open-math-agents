# From Elser's dodecagon construction to the A367147 matching

[FromElserStandalone.lean](./FromElserStandalone.lean) proves that a specific geometric construction implies the requested bijection, with squared Euclidean displacement at most $1/2$. The only hypothesis is `Nonempty OpenMath.A367147.FromElser.Construction`. Its fields describe a closed fundamental domain for the blue lattice, invariance under rotation by $\pi/6$, a family of pieces descended from a central polygon, and two disjoint-interior packing conditions. The Lean proof derives the sharp radius for this estimate, the red-lattice tiling, and the infinite matching from those fields. [Exact statement](../statement/oeis-a367147.lean)

The mathematical argument uses the actual construction in Proposition 2.4 to supply that input. Constructing the geometric data in Lean remains open in this package. A stock reduction must contain two to four substantive hypotheses, so the single implication is published as a conditional addendum. [Damasco, Frettlöh and Loquias, Proposition 2.4](https://www.math.uni-bielefeld.de/~frettloe/papers/fdhsym.pdf#page=10) · [Independent mathematical review](../independent-review.md) · [Kernel verification](./verification.json)

The file imports only the corrected A367147 statement. With that statement staged at `OMAStatements.S_oeis_a367147` in formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run:

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false /absolute/path/to/FromElserStandalone.lean
```

A fresh Lean process also imported the resulting object, restated the conclusion using the two integer-coordinate index sets and their squared-distance function, and audited the theorem. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`.
