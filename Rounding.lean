module

public import Rounding.Clocks
public import Rounding.Thinning

/-! Inspect the precise hypotheses and the logical dependencies. -/

#print SensorRates.Rank
#print SensorRates.Base
#print SensorRates.Greedy
#check SensorRates.projected_rates
#print axioms SensorRates.round_groups
#print axioms SensorRates.round_phases
#print axioms SensorRates.lift_caps
#print axioms SensorRates.order_with_caps
#print axioms SensorRates.projected_rates
#check SensorRates.spanning_iff
#check SensorRates.block_ranks
#check SensorRates.fourier_slots
#print axioms SensorRates.spanning_iff
#print axioms SensorRates.finite_measurements
#print axioms SensorRates.block_ranks
#print axioms SensorRates.finite_channels
#print axioms SensorRates.phaseRow_formula
#print axioms SensorRates.fourier_slots
#check SensorRates.Clocks.criterion
#check SensorRates.Clocks.counts
#check SensorRates.Thinning.protected_thinning
#print axioms SensorRates.Clocks.criterion
#print axioms SensorRates.Clocks.counts
#print axioms SensorRates.Clocks.no_common
#print axioms SensorRates.Thinning.bulk_remove
#print axioms SensorRates.Thinning.tile_step
#print axioms SensorRates.Thinning.protected_thinning
