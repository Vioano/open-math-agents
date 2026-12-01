# Dyadic stained-glass windows of the toothpick automaton

At every power-of-two stage the two first-enclosure colours occupy equal areas. From stage four onward, the odd-stage colour has one side-connected component and the even-stage colour has two. The proof establishes both conjectures in Omar E. Pol's A336532 for every dyadic stage. It builds on the uncoloured corner construction of Applegate, Pol and Sloane. [Mathematical proof](proof.md) · [Independent review](independent-review.md) · [Original problem](https://oeis.org/A336532) · [Growth theorem](https://arxiv.org/abs/1004.3036)

The finite simulation records first-enclosure times directly. The appendix derives the complete area recurrence and gives a second, planar-face computation. [Simulation, commands and output](birth-times.md) · [Area recurrence and face census](area-recurrence.md)

The pending formal statement at Left to Solve is by **romechenko**. The all-stage mathematical proof appears here with its independent review. A complete Lean proof of the proposed root statement remains open. [Original statement PR #136013](https://github.com/lefttosolve2/open-math-agents/pull/136013)
