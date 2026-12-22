# Which sensors have to be fast?

Suppose A measures a signal, B measures a second one and C measures their sum. Each sensor can wake up only twice in three ticks. Can the three of them still recover both signals?

![Three sensors taking turns. Read A and B, then B and C, then C and A.](sensor-clock.png)

**Yes. Now change just one frequency band in sensor C.** All six three-tick schedules that worked before fail. Give the sensors six ticks, keep the same rates, and 72 schedules work for both systems.

[Read the working paper](Joint-rates.pdf) · [Download the interactive puzzle](https://github.com/mmokshadevi/sensor-rates/raw/main/Three-sensors.html) · [Inspect the Lean statements](PROOFS.md)

The [interactive file](Three-sensors.html) runs offline. To use it with the companion files, [download the repository](https://github.com/mmokshadevi/sensor-rates/archive/refs/heads/main.zip), extract it and open `Three-sensors.html` in a browser. Try every three-tick schedule, see a hidden input when a design fails, then see what a longer clock buys.

## How much noise can a working clock amplify?

Try one rule on groups of three ticks. B can skip the first two ticks together or skip neither. B always reports on the third tick. Whenever B is active, omit either A or C. Any such schedule works for both filters in the puzzle, even if it never repeats. Give the decoder the schedule and the chosen filter.

For the striped filter, the smallest universal bound on error amplification is **7.23678** to five decimal places. Restricting to repeating schedules with exactly equal rates gives the same supremum. Changing the stripe multiplier from −2 to −1 has an unexpected effect. Each fixed balanced periodic schedule following the rule still works, yet the amplification can grow without limit.

[When two readings go missing together](Paired-clocks.pdf) is a supplement to Section 8. It gives the precise result and the limits of the rule. [Lean](Rounding/Paired.lean) checks the sharp four-reading inequality after reducing the operator to blocks. The reduction and periodic approximation are written proofs. The [companion script](paired_check.py) checks the algebra independently and tests all 18,912 balanced paired schedules of lengths 6, 12 and 18.

The fractional shift in this example led to [A quarter tick off](https://github.com/mmokshadevi/quarter-tick), a separate study of what happens when sample times move. Its uniform Fourier matrix theorem has an end-to-end Lean proof. The two papers use different assumptions, and the general rate-region proof below remains a written argument.

## The mathematical question

For a fixed linear system, which **individual sampling rates** can the output channels have while still permitting stable reconstruction? The signals can occupy different bands. The relationships between them can change with frequency.

A necessary rule is easy to understand. Pick any group of sensors. Suppose all the other sensors could report continuously. The chosen group still has to collect enough measurements to resolve whatever the others cannot see.

In [his 2001 thesis, section 7.1.2](https://mandolinraman.github.io/pubs/thesis.pdf#page=145), Raman Venkataramani asked whether all rates in the resulting outer region could at least be approached. [Venkataramani and Bresler (2004)](https://doi.org/10.1109/TIT.2004.831755) give the necessary joint inequalities.

### Proposed result

Under the hypotheses of Theorems 1 and 2, the group inequalities characterize the **closure** of attainable rate vectors. Strictly feasible rates can be attained exactly. There is also a dual statement about prescribing sample values. The proof covers measurable spectral supports of finite measure, including unbounded ones. The paper states the extra qualifications for unbounded transfer entries and the difference between two notions of interpolation.

There is no uniform promise about noise as the boundary is approached. One of the paper's examples has a limiting budget that no stable design can attain. The rates describe what some choice of sites can do. The puzzle at the top explains why the actual sites matter.

## What was checked

| Part | Evidence |
|---|---|
| Group budgets, a greedy order within less than one unit per group and a phase error below $1/N$ | Lean |
| Exact selection of linear measurements under integral caps, grouped ranks and finite Fourier phases | Lean |
| Three-tick puzzle, including both Fourier multipliers and all 27 schedules | Lean and independent integer calculations |
| Deleting surplus readings while retaining protected measurements | Lean checks the counting argument under explicit selector and large-tile hypotheses. The analytic estimates supplying those hypotheses are proved in writing or cited. |
| General rate regions, localization, infinite-dimensional frames and unbounded supports | Written mathematical proofs. These are **not** end-to-end Lean theorems. |
| Six ticks and beyond | Written derivation, direct exact checks of 3,375 six-tick schedules and an additional check of the construction through 240 ticks |

See [the verified statements](PROOFS.md), [reproduction instructions](REPRODUCE.md), [the source manuscript](Joint-rates.tex) and [the literature comparison](CONTEXT.md).

## Status and origin

This working paper grew out of [Seven Sites](https://github.com/mmokshadevi/seven-sites), an investigation of missing curvature measurements initiated by [@mmokshadevi](https://github.com/mmokshadevi). The argument, code and formalization were developed with Astra in Codex. A second Codex discussion reviewed the reasoning and contributed the protected sampling strategy.

The reference to a 2001 question is historical. We have not established priority or verified that it remained open until this work. Independent mathematical review, earlier equivalent results and counterexamples are welcome.

Original materials are released under [CC0 1.0](LICENSE). External works, software dependencies and [fonts](DejaVu-LICENSE.txt) retain their own terms.
