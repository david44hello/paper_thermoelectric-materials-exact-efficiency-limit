# Thermoelectric Materials Set an Exact Efficiency Limit That No Device Design Can Beat

Lean 4 proofs of all numbered results of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25587460](https://doi.org/10.5281/zenodo.25587460)). No result of others is assumed.

A thermoelectric device turns heat into electric work, or uses electric work to pump heat. It is made of a *list* of materials, leads and contacts included. For an entry of the list let $`J`$ be the current density, $`E`$ the electromotive field, $`q`$ the heat flux and $`g = -\nabla T`$, with $`E = \rho J - S g`$ and $`q = \Pi J + \kappa g`$. A number $`r \ge 0`$ is *admissible* at the temperature $`T`$ if there is one number $`\lambda`$ with $`J \cdot E + r\, q \cdot g / T + \lambda\, J \cdot g \ge 0`$ for all $`J`$ and $`g`$ and all entries of the list. Let $`a(T)`$ be the smallest admissible number and $`b(T) \le \infty`$ the supremum of all.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and the theorems. It imports Mathlib only. The library in `lean/MaterialSecondLaw/` proves the theorems, and `lean/RegistrySolution.lean` makes them visible.

The temperatures lie in a compact interval of positive numbers. The list is not empty and compact, its coefficients depend continuously on the entry and the temperature, and every entry obeys the second law, with positive definite symmetric parts of $`\rho`$ and $`\kappa`$, unless something else is said. A device stores energy only as heat and does only electric work, no charge is stored, and no net current flows from hot to cold.

1. **The materials.**
   - **Lemma 1.** The admissible numbers form the closed interval from $`a`$ to $`b`$, with $`0 \le a \le 1 \le b`$, the functions $`a`$ and $`b`$ are measurable, and for every bounded measurable $`r`$ between them $`\lambda`$ can be chosen as a bounded measurable function of the temperature.
   - **Lemma 2.** For $`3 \times 3`$ matrices, without a magnetic field $`a = (\sqrt{1+zT}-1)/(\sqrt{1+zT}+1)`$ and $`b = 1/a`$ (with $`1/0 = \infty`$), where $`zT = \min_\sigma \sup_m T\, \lambda_{\max}(\kappa^{-1/2}(S-\sigma)^{\mathsf T}\rho^{-1}(S-\sigma)\kappa^{-1/2})`$ over the entries $`m`$, with a number $`\sigma`$. For isotropic materials without a field $`z`$ is the figure of merit of the best couple.
   - **Lemmas 3 and 4.** The reversal of a magnetic field for $`3 \times 3`$ matrices, and planar devices with the Seebeck and the Nernst effect.
2. **The law.** Let $`r`$ be a bounded measurable function with $`a \le r \le b`$ and $`w_r(T) = \exp(-\int^T r(s)\,ds/s)`$.
   - **Theorem 1.** The net heat that a device takes in during a period (heat that leaves counts negative), weighted with $`w_r(T)`$ at the temperature $`T`$ of the surface, never adds up to more than zero, and an exact formula gives the difference as an integral of local losses. This holds for devices in three dimensions of any shape, steady or periodic, that consist of finitely many bounded pieces of material with surfaces of finite area and an outward normal, if the fields are smooth in each piece, up to its boundary.
   - **Theorem 3.** The same for weak periodic states in a bounded Lipschitz domain.
   - **Lemma 9 and Proposition 2.** The law, with more terms in the formula, for devices of several bodies with contact resistance, switches, heat supplied inside, heat exchange at a distance from hotter to colder places, friction, and bodies that move without a change of volume (each with a bounded velocity that is Lipschitz in space), if each interface is of one of the three kinds that Lemma 9 names.
   - **Corollaries 1 to 4.** An upper bound for the work of a generator, lower bounds for the work that a refrigerator or heat pump needs (for bounded $`b`$), and upper bounds for the cooling with heat alone and for the work from a cooling stream, for all these devices and for the cascades below.
3. **The law is exact.** Here the list is finite, the coefficients are Lipschitz functions of the temperature, and the second law holds in a strict form.
   - **Theorem 2.** If $`b`$ is bounded and heats $`Q_i`$ at finitely many temperatures $`T_0 < \dots < T_n`$ satisfy all these inequalities strictly, a steady cascade of finitely many stages with an ideal resistor takes per unit of time exactly the heat $`Q_i`$ from the reservoir at $`T_i`$. For isotropic materials without a magnetic field the stages are thermocouples with straight legs. For crystals and in a magnetic field the paper gives each place of the sides and ends a connection of its own. In Lean these connections are not objects of their own: the fields of a block depend on its height only, so nothing flows out through its four sides in sum at any height, and no net current flows through a plate.
   - **Corollary 5.** Cascades come as close to the bounds of Corollaries 1 to 4 as one likes, if $`b`$ is bounded where heat is pumped.
   - **Proposition 1.** For $`T_c < T_h`$, bounded $`b`$ and isotropic materials without a magnetic field, with one couple of different Seebeck coefficients that is the best at all temperatures, suitable cascades of $`k`$ such couples come as close as $`C/k^2`$ to the bounds for generators and coolers, per unit of heat from the hot or the cold reservoir, for all large $`k`$.
   - **Lemmas 5 to 8.** The regularity of $`a`$ and $`b`$, the largest value of a weighted sum of heats, one thin stage, and the chain rule for weak derivatives.

The guide in the [`lean` folder](lean/README.md) explains the definitions and lists what is not formalized, among it the numbers for measured materials.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. The files in `lean/MaterialSecondLaw/External/` are by other authors under the same license; see `NOTICE`.
