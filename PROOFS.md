# A map of the formal proof

The checked project covers the combinatorics, actual finite linear measurements, a Fourier-clock example, and the final counting step in the thinning argument. The full rate-region theorem also uses continuous and infinite-dimensional arguments. Its proof is in [the paper](Joint-rates.pdf).

[Build and replay instructions](REPRODUCE.md) · [Root file with statements and axiom checks](Rounding.lean)

## 1. Grouping and rounding

The finite theorem uses any normalized increasing submodular function $h$ on a finite ground set with $h(\{i\})\le1$. It can have real, nonintegral values. A base $x$ is a vector whose sum over any subset is at most its rank, with equality on the whole ground set. These constraints force $0\le x_i\le1$. A grouping map $p$ assigns a sensor name to each element.

**Main finite conclusion.** If the sum of all phase ranks for a collection of whole sensors scales as $N$ times the original rank, then the original lower rate cuts provide a single ordering of the phases. Its rank increments $z$ satisfy

$$
\frac{1}{N}\sum_{i:p(i)=a}z_i < r_a + \frac1N
$$

for every sensor $a$. The formal statement is [SensorRates.projected_rates](Rounding/Phases.lean). Inspect the hypotheses `block` and `cuts`. This is a one-sided cap guarantee. For a prescribed base vector the two-sided rounding bound is [SensorRates.round_groups](Rounding/Greedy.lean).

| Source | Role |
|---|---|
| [Base](Rounding/Base.lean) | Defines the rank and base constraints. The theorem `freeze` finds a point with no remaining direction preserving both the tight sums and the active group sums. |
| [Blocks](Rounding/Blocks.lean) | Groups coordinates by identical membership in tight sets and proves the counting step `Rigid.small_group`. |
| [Frozen](Rounding/Frozen.lean) | A singleton block stays fixed on a smaller face. Dropping a group containing at most one mobile coordinate changes its total by strictly less than one. |
| [Greedy](Rounding/Greedy.lean) | Repeats that step and constructs an injective priority whose greedy increments give the final vector. Larger priorities are earlier. |
| [Budget](Rounding/Budget.lean) | Proves existence of a total-maximizing vector under group caps, then chooses one with the fewest tight constraints. |
| [Cuts](Rounding/Cuts.lean) | Proves the min-cut identity used to lift the budgets and combines it with rounding. |
| [Phases](Rounding/Phases.lean) | Divides the grouped estimate by $N$ for the rate bound. |

The argument in the file uses finite linear maps, optimization over compact sets and induction. No matrix search or sampling example is needed for it.

## 2. Finite measurements on actual Fourier phases

The paper's aligned-band case needs an exact result when all the budgets are integral. The following files check this result.

- [Rows](Rounding/Rows.lean) proves that the dimension of a row span is submodular, each greedy increment is zero or one, and the accepted rows span.
- [Select](Rounding/Select.lean) proves `SensorRates.spanning_iff` for integral quotas. For a spanning family of linear functionals, `finite_measurements` produces a square bijective analysis operator within the quotas.
- [ManyBins](Rounding/ManyBins.lean) permits a different finite-dimensional input space in each frequency bin and any invertible mixing of the bins within each sensor. The grouped rank is the sum of the bin ranks. The proof explicitly splits the common kernel and compares dimensions.
- [Fourier](Rounding/Fourier.lean) proves invertibility of the finite Fourier transform by polynomial interpolation, gives the actual row formula and proves `SensorRates.fourier_slots`. The positive exponential is used without a scale factor. The per-row normalization and common unit phases used in the paper preserve zeros and invertibility.

In particular `fourier_slots` takes the complex functionals in each bin, their full joint column rank and the group cuts. It returns a set of sensor and phase pairs whose size equals the sum of the input dimensions. Their joint measurement map is bijective. The number of bins is arbitrary and positive.

## 3. The clock puzzle

[Clocks](Rounding/Clocks.lean) starts with the actual Fourier data for $u$, $v$ and $u+Hv$, with the flat or striped multiplier. The `rephase` lemma justifies the change of coordinates in [the interactive puzzle](Three-sensors.html). The theorems `criterion`, `counts` and `no_common` prove all three-tick verdicts, including six working schedules for one system, twelve for the other and no common schedule.

The six-tick counts and general longer-period construction have separate mathematical arguments in Section 8 and checks in [compare_clocks.py](compare_clocks.py). They are outside the Lean clock theorem.

## 4. Thinning with a protected family

[Thinning](Rounding/Thinning.lean) isolates a conditional theorem. The indices represent the supplementary readings only. The predicate $G$ means that the protected readings together with the retained supplement form a frame. The function $D$ represents upper density.

- `Selector` assumes that from any disjoint collection of blocks of $k$ individually low-weight rows one can remove one per block while retaining admissibility. In the paper the cited frame selector gives this when applied after Parseval normalization.
- `Tiles` assumes the availability of arbitrarily large tilings controlling both counts and total leverage. It includes the implication from a uniform bound on tile counts to an upper density bound for a subset. The paper derives these hypotheses using the local trace estimates and boundary tiles.
- `bulk_remove` constructs the required disjoint blocks inside the available low-weight rows. `tile_step` verifies the resulting bound including integer rounding.
- `protected_thinning` proves existence of a supplement below the desired upper density given those two inputs, the strict gap and the initial admissibility assumption. The tile scale may change at each application.

The conditioning and analytic content of the hypotheses matter. The external frame selector and the trace identities are not axioms added to Lean. They are named mathematical inputs to the application in the paper.

## 5. When two readings go missing together

The [supplement](Paired-clocks.pdf) investigates one family of schedules from Section 8. Its algebraic estimates take as input a scalar projection parameter $p$ in $[0,1/6] \cup [1/2,2/3]$. That interval is a mathematical hypothesis in Lean. The Fourier reduction establishing the interval and the proof that its endpoints can be approached are written arguments.

- [Envelope](Rounding/Envelope.lean) defines the lower energy as a root of a quartic, proves uniqueness in the stated interval and brackets the inverse norm between 7.23677874 and 7.23677875.
- [Block](Rounding/Block.lean) gives two sums of squares and the resulting lower and upper energy estimates for each real block.
- [Witness](Rounding/Witness.lean) constructs nonzero equality cases at the two endpoints and verifies how changing a mixture to a direct reading affects the comparison.
- [Paired](Rounding/Paired.lean) proves the complex estimate `SensorRates.Paired.paired_block` with the actual coefficients of the striped block. The theorem `zero_margin` identifies the excluded real contrasts for the given interval.

The sharp numbers concern the full family of masks. No single short clock is claimed to realize either extremum.

## 6. What the checks mean

All 18 project modules, counting the root, passed both project replays. The displayed dependencies of the named results are `propext`, `Classical.choice` and `Quot.sound`. The project has no admitted declarations, new axioms or native decision procedures.

The proofs of Theorems 1 and 2 as a whole remain written mathematics. Examples of steps outside Lean include the projection kernels and large-cube trace estimates, the frame selector and discretization theorems, measurable pivot recovery, the passage from finite Fourier systems to whole spectral bands, and the bounded-core reduction for unbounded supports. These are natural targets for further verification. No assertion of independent peer review is intended.
