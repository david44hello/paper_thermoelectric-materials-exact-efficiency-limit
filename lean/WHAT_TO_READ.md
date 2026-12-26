# What to read

## The short way

1. `MaterialSecondLaw/Paper/Main.lean` holds the compared theorems, in the order of the paper.
2. `MaterialSecondLaw/Defs/Main.lean` holds every definition that these theorems use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED` or `NOT FORMALIZED`) and a note on its form.

The proofs are in `MaterialSecondLaw/Proofs/`. All numbers are those of version 1 of the paper.

The comments above the compared theorems name their hypotheses. If nothing else is said, all temperatures, also the reference temperature `T0` of the weight `w_r`, lie in the interval of the list. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## What is proved

| Paper | Lean |
| --- | --- |
| Lemma 1 | `lemma_1` |
| Lemma 2 | `lemma_2` |
| Lemma 3 | `lemma_3` |
| Lemma 4 | `lemma_4` |
| Theorem 1, for pieces that touch, and for devices with side connections (Section 6) | `theorem_1`, `theorem_1_side_connected` |
| Corollaries 1 to 4 | `corollary_1`, `corollary_2`, `corollary_3`, `corollary_4` |
| Lemma 5 | `lemma_5` |
| Theorem 2 | `theorem_2` |
| Theorem 2 for isotropic materials, with the conditions of the abstract | `theorem_2_isotropic` |
| Lemma 6 | `lemma_6` |
| Lemma 7 | `lemma_7` |
| Corollary 5 | `corollary_5_generator`, `corollary_5_refrigerator`, `corollary_5_heat_pump`, `corollary_5_heat_driven`, `corollary_5_stream` |
| Proposition 1 | `proposition_1` |
| Theorem 3 | `theorem_3` |
| Lemma 8 | `lemma_8` |
| Lemma 9 | `lemma_9` |
| Proposition 2 | `proposition_2` (bodies at rest), `proposition_2_motion` (all parts together) |

`law_for_devices` collects Theorems 1 and 3, Lemma 9, Proposition 2 and the cascades of Theorem 2 in one statement. Corollaries 1 to 4 hold for all these devices. So Corollary 5 shows with devices of the same class that the bounds cannot be improved, for lists as in Lemma 5 and with `b` bounded where heat is pumped. `law_for_cascades` states the law for cascades alone, and that their work is the sum of the heats that they take.

Three further groups of theorems show that the definitions mean what they should. `Block.solves_in_space` and `Block.grad_temperature` (`Proofs/BlockSpace.lean`) put the fields of a block of the converse into space and prove `div J = 0`, `div q = J · E` and `curl E = 0` in the weak sense. `twoMaterials_compact`, `twoMaterials_lipschitz` and `twoMaterials_couple` (`Proofs/Examples.lean`) give a list of two materials that satisfies all assumptions of Theorems 1 and 2 and of Proposition 1. `exists_joined`, `exists_weak`, `exists_composite` and `exists_moving` give simple devices, all at one temperature and without currents, among them two bodies that touch with friction, and a body that swings to and fro. The bounded Lipschitz domains are given there, and for `exists_joined` an outward normal, too: that such a domain has one is not proved in Lean.

**What is assumed.** Both forms of Theorem 1 restrict to finitely many bounded pieces with C¹ field extensions across each piece's closure (`SmoothPieces`) and are conditional on the formula of Gauss and Green for each piece of the device: `∫_Ω div F = ∫_∂Ω F · n` for every vector field `F` that is continuously differentiable near the closure of the piece `Ω`. It is the field `gauss_green` of `IsOutwardNormal`, and `SmoothPieces.normal` asks for it. So `law_for_devices` and Corollaries 1 to 4 have this condition for smooth devices, too. For a bounded Lipschitz domain, as in the paper, the formula is the classical theorem. It is a real condition: if a closed flat disk inside a ball is taken out of the ball, the rest is a bounded open set whose boundary has a finite area, and no unit field `n` fulfils the formula. To establish the formula for concrete domains is outside the compared theorems. In the same way a weak state is given with its surface temperature `Tb`, and the field `trace` says that `Tb` is the trace of the temperature in the sense of `IsTrace`. That every state has a trace is the classical trace theorem, which is not proved here. For Proposition 2(d) (and the moving branch of `law_for_devices` and Corollaries 1 to 4), each moving body is assumed to satisfy the weak energy balance in particle coordinates, with the material derivative of the test function and surface heat measured per initial area; the passage in Appendix A.3 step (1) is not proved here. No other step of the paper and no other result of others is a hypothesis. The chain rule of Lemma 8 for functions with a continuous derivative comes from the library Tau Ceti and is proved there. The case of bounded measurable derivatives is proved here.

## What is not formalized

1. The limits for measured materials (Section 7 with Table 2 and its figure), among them the 23.3 percent for engines and the 13.1 percent for a stream in the abstract. They are computed from the formulas of Lemma 2 and Corollaries 1 to 4 and from a public database.
2. The numerical tests (Section 8).
3. The devices outside the assumptions (Section 9, and the right column of Table 1), and that the law holds for transport that is not linear.
4. The remarks without a number: on a single material, on lists with mirror images or an ideal partner, and the figure of merit of a crystal with principal values `S₁ ≥ S₂ ≥ S₃` (Section 3); that the law needs no condition on the terminals where `λ = 0` is admissible, and the form of the loss for the best couple (Section 4); on composites and pulsed heating (Section 5); that all devices together reach no more than the limits of what steady cascades reach, the number of stages, the rate `C/k²` for crystals and in a magnetic field, and lists that change with the temperature (Section 6).
5. In Appendix A: reservoirs without the assumption that the heat supply is integrable, the numerical example of a poor contact, open streams, stored charge, more than one current, and two temperatures at one place.
6. That the power is the sum of potential times current over the terminals, and that the condition on the circuits gives the condition on the currents at each temperature that Lean uses (Section 2). In Lean the work of a period is the heat that enters minus the heat that leaves, `W = μ((0, ∞))`, and for the steady cascades of the converse all heats and the work are per unit of time, and the work is also the integral of `-J · E` over all blocks minus the power that the resistor uses.
7. That a concrete domain fulfils the formula of Gauss and Green with its outward normal, and that every weak state has a trace (see "What is assumed").

## How the statements express the paper

- **Vectors and matrices.** Space is `EuclideanSpace ℝ (Fin 3)`. Currents, fluxes and gradients are functions `Fin 3 → ℝ`, with the dot product `⬝ᵥ`. The coefficients of an entry are real matrices `rho`, `S`, `Pi`, `kappa`. They need not be symmetric.
- **The list** is a type `ι` that is not empty, with coefficients `mat m T`. `CompactList` asks for a compact type, coefficients that are continuous in the entry and the temperature together, positive definite symmetric parts of `ρ` and `κ`, and the second law. `LipschitzList` is the assumption of the converse. A magnetic field and an orientation are part of the entry.
- **`a` and `b`.** `aLow mat T` is the infimum and `bHigh mat T` the supremum of the admissible ratios. The first is a real number, the second has values in `[0, ∞]`. `lemma_1` shows that `a` is admissible, and `b` too, if it is finite. The integral of `b(T)/T` in Corollary 3 is taken in `[0, ∞]`, and if it is infinite, the theorem says that no cooling is possible.
- **The heat.** `HeatExchange` has two finite measures on the temperatures, the heat that enters and the heat that leaves. The measure `μ` of the paper is their difference, the net heat at each temperature. In `DeviceExchange`, the class of the devices of all numbered results, `net` says that only this difference counts: if heat enters and leaves at the same temperature, at two places or at two times, it may be counted in full or by its net amount. In Corollary 4 the measure `π` says how the heat of the stream at each of its temperatures enters surfaces of other temperatures.
- **Smooth devices (Theorem 1).** `JoinedDevice` consists of finitely many bounded pieces, with surfaces of finite area and fields that are smooth up to the boundary. The current has no divergence at any place of a piece and at any time. Where two pieces touch, `T` and the normal components of `J` and `q` are continuous. The currents through the outer surface add up to zero for every set of temperatures, at each time. The paper derives this from its condition on the circuits. `SmoothDevice` is the more general device of Section 6 with side connections: only the net current and the net heat at each temperature count, so `Exchanges` fixes only the difference of the heat that enters and the heat that leaves. The theorems hold for every such pair with temperatures in `[Tmin, Tmax]`. The stored energy is a function of place and temperature. The electric field need not be a gradient, so induced fields are included.
- **The normal.** `IsOutwardNormal Ω n` says that `n` is a unit field on the boundary with `∫_Ω div F = ∫_∂Ω F · n` for all `F` that are `C¹` near the closure of `Ω`. For a bounded Lipschitz domain this is the usual outward normal, by the theorem of Gauss and Green. In Lean it is a condition on `Ω` and `n`, not a theorem (see "What is assumed").
- **The roots in Lemma 4.** The last part of `lemma_4` is about given numbers `x` and `y` with `x + y > 0`, that is about one entry and one fixed `σ`, with `σ ≠ S` or `N ≠ 0`. Its two roots bound the ratios that this `σ` allows. A ratio is admissible if some `σ` allows it. So for one entry with `N = 0` every ratio `r ≥ 0` is admissible, with `σ = S`, although every other `σ` has two finite roots.
- **Weak states (Theorem 3).** `WeakPeriodicState` has the conditions (S1) to (S5). The condition (S5) on the current is weaker than the one for smooth devices: over a period `J` has the integral zero against the gradient of every Lipschitz function of the temperature. The paper derives it from `div J = 0` and the balance of the currents at each temperature of the surface. Where the temperature is constant, (S5) says nothing about `J`, so it is no local balance of charge. `CompositeDevice` and `MovingDevice` have the same condition, with the currents through the interfaces or contacts counted. The trace is the limit in `L²` of the boundary values of functions that are `C¹` up to the boundary and converge in `L²(0, τ; H¹)` (`IsTrace`). By the trace theorem this is the usual trace. The surface temperature is asked to lie in the same interval as the temperature inside, which also follows from the usual theory. The test functions of the energy law have a trace in the same sense.
- **Interfaces.** `CompositeDevice` has finitely many bodies and interfaces. `InterfaceCase` lists the three cases of Lemma 9, and `ThinLayer` describes case (c). The formula of `lemma_9` also has the terms of Proposition 2 for friction and for the exchange at a distance. For a device without them these terms are zero. The law needs less than the paper describes, and the definition asks only for that: not that the bodies are disjoint, that `jn` is the normal component of `J`, or that heat arrives at a distance at the time at which it is given off. So the theorems cover the devices of the paper and more.
- **Motion.** `Motion` has the regions, the velocity and the paths of the particles. The motion keeps the volume of every part. Fields of a moving body are written in the coordinates of the particles: the particle `y` is at `X t 0 y` at the time `t`. Heat and current at the surface and at the contacts are given per area at the time `0` and per time. For Proposition 2(d), each moving body is assumed to satisfy the weak energy balance in particle coordinates, with the material derivative of the test function and surface heat measured per initial area; the passage in Appendix A.3 step (1) is not proved here. `MovingDevice` has all changes of Proposition 2 together. The heat that enters a body is compared with its parts as a measure on places and times, because two bodies at a contact have different particles there.
- **Cascades (Theorem 2).** A `Block` is a piece of one material between two plates, with fields that depend on the height only. Its height is `1`. `sideFlux` is what flows out through the four sides at one height. For a flux that depends on the height only it is always zero. In the paper side connections close this flow at each temperature separately. The connections, contacts, wires and loads are not objects of their own in Lean, also not those at the ends of a block, where the potential may vary. `IsLeg` says that nothing flows along the plates, so the sides are insulated. `IsCouples` says that every stage has two such legs. If a stage only conducts heat, both may be of the same material. A `Stage` has one or two blocks with zero net current, and a `Cascade` has a stage, or none, between neighbouring plates, a reservoir at each plate, and an ideal resistor at the coldest one. `Cascade.Takes` says that the reservoirs give exactly the prescribed heats. Heats at equal temperatures are added on one plate, so for `Tc = Th` Corollary 5 is about one reservoir only, where the limits are zero.
- **Counting.** The reservoirs of Theorem 2 are counted from `0` to `n`, those of the paper from `1` to `n`.
- **Values that Lean fills in.** `HeatExchange.ofDensity` is meant for a temperature that is measurable almost everywhere. The temperatures of bodies at rest are measurable by assumption, and `MovingDeviceAux.pull_surf` and `MovingDeviceAux.pull_body` prove it for moving bodies. Lean gives the value 0 to the integral of a function that is not integrable, to the supremum of a set of real numbers that is not bounded above, and to a quotient of real numbers by 0. The hypotheses exclude this where it matters: the heat supplies and all fields are integrable or square integrable as the paper asks, and `(bHigh mat T).toReal` is used only where `b` is bounded.

## Where a proof takes another route

In these places other steps replace those of the paper. The theorems are the same.

- **Theorem 2 needs no shooting.** Each block is solved with a prescribed heat flux on a longer interval and is cut where the temperature reaches that of the colder plate. Then the height is scaled to `1` and the area is divided by the same factor.
- **Theorem 3.** The averages over time of a function in `L²` converge by the continuity of translations on the circle. The trace of `w(T)` is found with averages of `w` over short intervals.
- **Proposition 2 (d).** The balance is proved first for weights with a continuous derivative, and then for `w_r` by a limit.
- **Lemma 2 for isotropic materials.** The common point of the intervals is the supremum of their left ends.

## Files from other sources

`MaterialSecondLaw/External/TauCeti/` has 32 files of the library [Tau Ceti](https://github.com/TauCetiProject/TauCeti) by the Tau Ceti contributors, commit `040e460d13a5`, Apache License 2.0, on weak derivatives, mollification and Sobolev spaces. Declarations that are not needed here are left out.

The compared theorems use none of these files in their statements: `RegistryChallenge.lean` imports Mathlib only.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the theorems from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the axioms of the compared theorems.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Main.lean` and `Defs/Main.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
