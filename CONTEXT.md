# The rate question in context

This note began while checking whether a solution to a [three-dimensional derivative sampling puzzle](https://github.com/mmokshadevi/seven-sites) was specific to its seven labels. One can count the extra information supplied by each new row of measurements, one frequency at a time. Changing the order changes which row gets credited. Could one turn an arbitrary feasible collection of rates into a **single** working sampling plan?

## A question in the earlier literature

In [section 7.1.2 of his 2001 thesis](https://mandolinraman.github.io/pubs/thesis.pdf#page=145), Raman Venkataramani asks whether the outer region from the necessary joint density bounds can be approached, and what the attainable region is otherwise. The contra-polymatroid description is already present in Chapter 4.

[Venkataramani and Bresler, 2004](https://doi.org/10.1109/TIT.2004.831755) formulate the multiple-input multiple-output problem with linear time-invariant channels. Equations (17) and (23) give joint lower and upper conditions for stable sampling and consistency. Their [2003 work on uniform and periodic nonuniform sampling](https://doi.org/10.1109/TSP.2003.819001) analyzes individual designs via finite frequency-domain systems.

In our notation $f(S)$ is the integral of the number of independent rows visible to the channels in $S$. The lower bound charges a group for the dimensions left unresolved by the complementary rows. The upper bound on interpolation charges the group for the dimensions its own rows can express. We use simultaneous **uniform** densities for individual outputs. The paper does not classify the full array of joint upper and lower densities of a fixed irregular family that lacks uniform density.

## Where the supporting ideas come from

* **Greedy orders and tight sets.** The relevant geometry is classical polymatroid theory. See Edmonds, *Submodular functions, matroids, and certain polyhedra* (1970), and [Derksen and Fink on polymatroids](https://arxiv.org/abs/0908.2988). The cap-lifting lemma is a partition-cap case of polymatroid intersection. We include a direct proof. We do not claim priority for a general combinatorial rounding method.
* **Density and near-critical sampling.** [Landau's density conditions](https://doi.org/10.1007/BF02395039) are foundational. [Bownik and van Velthoven](https://arxiv.org/pdf/2509.11887v2) relate frame redundancy and density and prove near-critical subframe results. Their Theorems 4.3 and 5.3 suffice for the scalar measurable-set step on the counting lattice. This uses a different result from the compact-spectrum theorem in [their earlier paper](https://arxiv.org/abs/2411.19562v3).
* **Selection.** The proof uses the bounded continuous frame discretization of [Freeman and Speegle](https://arxiv.org/abs/1611.06469) and the [selector results of Bownik](https://arxiv.org/abs/2405.18235). The exact selector formulation used in the paper appears as [Theorem 2.2 here](https://arxiv.org/pdf/2509.11887v2#page=7).
* **Other multichannel models.** [Sheng and coauthors](https://arxiv.org/abs/2508.21412) give a construction for structured jointly bandlimited time-vertex graph signals. [Jin and coauthors](https://arxiv.org/abs/2509.09225) treat correlated stochastic signals and total sampling density. Those are relevant neighbors. In this note the transfer is fixed, rates are prescribed per output, samples are of those outputs themselves and recovery is deterministic.
* **The boundary.** [Enstad and van Velthoven](https://arxiv.org/abs/2511.20438) study critical frames and Riesz sequences. [Ortega-Cerdà](https://arxiv.org/abs/2609.18426) excludes exponential Riesz bases for balls and other domains. The cost of conditioning is also treated in [Huang's density-stability work](https://arxiv.org/abs/2612.22017). The distinction between a limit and an exact boundary design is essential.

## What to scrutinize

The proposed contribution is the combination of three arguments.

1. Turn each greedy increment into a scalar sampling problem. Protect bounded decodability of the earlier rows by enlarging the pivot sets on an arbitrarily small exceptional set.
2. Split the physical clocks, lift the budgets and round the entire rate vector by a single ordering. The per-channel rounding error is strictly below one divided by the number of phases. The Lean files also include exact quota selection for finite-dimensional Fourier systems.
3. For an unbounded spectrum of finite measure, retain a sampler for a bounded core. Make it Bessel on the entire band and thin just the additional rows. The local leverage calculation controls how many are needed without assuming localization of an inverse frame operator.

A proposed prior equivalent should be compared on the collection of admissible spectral sets, whether extra prefilters are allowed, whether all individual rates can be prescribed, the difference between stable reconstruction and interpolation, and the status of exact boundary points.

## Limits of this review

The search included multichannel and asymmetric sampling, joint upper and lower density, spectral rank, attainable rate regions, nonuniform periodic sampling, shift-invariant spaces, graph signal sampling, frame thinning and related citation records. The review did not identify an earlier proof of the complete statement as formulated here. Citation indexes are incomplete, terminology varies and some work was accessible only through a title, abstract or bibliographic reference. A historical open question is not evidence that it is still open. We invite independent comparison and mathematical review.

## The paired-clock supplement

[When two readings go missing together](Paired-clocks.pdf) uses a unitary fractional shift compressed to a common set of indices. For the one-sided set the complementary block is a generalized Hilbert matrix. Its spectrum is classical. See Rosenblum (1958) and [Kalvoda and Šťovíček, Theorem 8](https://arxiv.org/pdf/1506.01064#page=14). Principal restrictions also arise in [Cabrelli, Molter and Negreira on weaving Riesz bases](https://arxiv.org/abs/2404.02229).

The closest overlap we found is with [Vellucci and Samad, version 2](https://arxiv.org/abs/2610.31956v2). They study binary shifts of exponentials, including the interaction across the two sign classes, the step pattern, fixed-period invertibility and approximation of the worst bound by periodic patterns. The supplement uses this family of operators to analyze three sensor outputs. It computes the spectrum needed for the contrast test, the sharp energy of the two reconstructed signals and the effect of prescribing rational omission rates. We have not established priority for that combination.
