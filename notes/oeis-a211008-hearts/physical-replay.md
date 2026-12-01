# Geometric interpretation of Johnston’s update

`PhysicalTips.physical_eq_johnston` proves equality at every generation and every lattice location between exposed physical arc tips and the update formula used in the corrected A211008 statement. Growth begins at one physical arc. The exposed-tip test counts all four possible incident arcs. This supplementary theorem proves that the rule gives precisely Johnston’s lattice dynamics.

The main counting proof already contains the definitions and lemmas called `QGlobal` and `QSchedule` in the modular development. With the corrected statement staged in the pinned formal-conjectures environment, the following replay compiles both the main proof and the supplementary lemma from the published sources.

```sh
cat proofs/oeis-a211008.lean > PhysicalReplay.lean
sed '/^import /d' notes/oeis-a211008-hearts/PhysicalTips.lean >> PhysicalReplay.lean
echo '#print axioms OpenMath.A211008.PhysicalTips.physical_eq_johnston' >> PhysicalReplay.lean
lake env lean -j1 PhysicalReplay.lean
```

The axiom audit reported only `propext`, `Classical.choice` and `Quot.sound`.
