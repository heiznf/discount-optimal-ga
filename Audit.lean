import OneMax

/-! Print the transitive axiom dependencies of every named public proof in this project. -/

-- Average
#print axioms OneMax.Average.fair_const
#print axioms OneMax.Average.fair_add
#print axioms OneMax.Average.fair_mul
#print axioms OneMax.Average.variance
#print axioms OneMax.Average.fair_error
#print axioms OneMax.Average.log_envelope
#print axioms OneMax.Average.uniform_average

-- Bellman
#print axioms OneMax.Bellman.eliminateLoop
#print axioms OneMax.Bellman.costLoop
#print axioms OneMax.Bellman.Model.costStep_iff
#print axioms OneMax.Bellman.Model.singleSwitch
#print axioms OneMax.Bellman.Model.singleSwitchMean

-- Bridge
#print axioms OneMax.ExactLast.scaled
#print axioms OneMax.ExactLast.better_sound
#print axioms OneMax.ExactLast.wins_sound
#print axioms OneMax.ExactLast.switches
#print axioms OneMax.ExactLast.proposition_one_last
#print axioms OneMax.ExactLast.reversal

-- Certificate
#print axioms OneMax.Certificate.loop_pos
#print axioms OneMax.Certificate.tail_bound
#print axioms OneMax.Certificate.compare_with_error
#print axioms OneMax.Certificate.constant_expect
#print axioms OneMax.Certificate.choose_barrier
#print axioms OneMax.Certificate.value_bound
#print axioms OneMax.Certificate.expect_upper
#print axioms OneMax.Certificate.deviation_bound
#print axioms OneMax.Certificate.strict_comparison
#print axioms OneMax.Certificate.exact_exists
#print axioms OneMax.Certificate.certify
#print axioms OneMax.Certificate.cost_enclosure
#print axioms OneMax.Certificate.missing_mass

-- Drift
#print axioms OneMax.Drift.log_remainder
#print axioms OneMax.Drift.potential_drop
#print axioms OneMax.Drift.Blocks.pos
#print axioms OneMax.Drift.dyadic_expenditure
#print axioms OneMax.Drift.dyadic_ordinary
#print axioms OneMax.Drift.total_error
#print axioms OneMax.Drift.uniform_expansion
#print axioms OneMax.Drift.expected_log_error
#print axioms OneMax.Drift.moment_bound
#print axioms OneMax.Drift.absorb
#print axioms OneMax.Drift.one_step
#print axioms OneMax.Drift.block_ordinary
#print axioms OneMax.Drift.block_error
#print axioms OneMax.Drift.visit_bound
#print axioms OneMax.Drift.expansion_from_occupations

-- ExactLast
#print axioms OneMax.ExactLast.figureTwo
#print axioms OneMax.ExactLast.last50
#print axioms OneMax.ExactLast.last100
#print axioms OneMax.ExactLast.last200
#print axioms OneMax.ExactLast.last300

-- Excess
#print axioms OneMax.Bellman.Model.excess_from_gain
#print axioms OneMax.Bellman.Model.action_cap

-- FiniteData
#print axioms OneMax.FiniteData.archivedChecks
#print axioms OneMax.FiniteData.count
#print axioms OneMax.FiniteData.completeGrid
#print axioms OneMax.FiniteData.smallestGap

-- GridLimit
#print axioms OneMax.Threshold.Grid.uniform_of_interior
#print axioms OneMax.Threshold.Grid.max_transfer
#print axioms OneMax.Threshold.Grid.reciprocal_transfer
#print axioms OneMax.Threshold.Grid.gain_of_rate_pos
#print axioms OneMax.Threshold.Grid.normalized_threshold
#print axioms OneMax.Threshold.Grid.threshold_of_interior
#print axioms OneMax.Threshold.Grid.psi_bounds
#print axioms OneMax.Threshold.Grid.psi_cover
#print axioms OneMax.Threshold.Grid.ratio_tails
#print axioms OneMax.Threshold.Grid.error_tails
#print axioms OneMax.Threshold.Grid.last_state_asymptotics
#print axioms OneMax.Threshold.Grid.interior_error
#print axioms OneMax.Threshold.Grid.threshold_of_scalar_limits

-- Horizon
#print axioms OneMax.Horizon.ratio_eq
#print axioms OneMax.Horizon.undiscounted_ratio
#print axioms OneMax.Horizon.linear_iff
#print axioms OneMax.Horizon.short
#print axioms OneMax.Horizon.relative_limit

-- KernelBounds
#print axioms OneMax.KernelBounds.omega_step
#print axioms OneMax.KernelBounds.omega_le_exp
#print axioms OneMax.KernelBounds.omega_one
#print axioms OneMax.KernelBounds.omega_large
#print axioms OneMax.KernelBounds.q_two
#print axioms OneMax.KernelBounds.q_one
#print axioms OneMax.KernelBounds.single_lower
#print axioms OneMax.KernelBounds.reciprocal_one
#print axioms OneMax.KernelBounds.reciprocal_large
#print axioms OneMax.KernelBounds.alternative_of_progress
#print axioms OneMax.KernelBounds.size_of_scale
#print axioms OneMax.KernelBounds.cost_one
#print axioms OneMax.KernelBounds.paired_progress

-- Length
#print axioms OneMax.Length.generating
#print axioms OneMax.Length.normalized
#print axioms OneMax.Length.evaluation_cost

-- LongHorizon
#print axioms OneMax.Bellman.Model.compare_drop
#print axioms OneMax.Bellman.Model.next_linear
#print axioms OneMax.Bellman.Model.next_le
#print axioms OneMax.Bellman.Model.next_scale
#print axioms OneMax.Bellman.Model.eval_step
#print axioms OneMax.Bellman.Model.potential_bounds
#print axioms OneMax.Bellman.Model.long_horizon

-- Moments
#print axioms OneMax.Moments.max_square
#print axioms OneMax.Moments.raw_second
#print axioms OneMax.Moments.square_mean
#print axioms OneMax.Moments.conditional_bounds
#print axioms OneMax.Moments.marginal_variance
#print axioms OneMax.Moments.single_action
#print axioms OneMax.Moments.lemma_one_upper
#print axioms OneMax.Moments.bit_moments
#print axioms OneMax.Moments.short_progress
#print axioms OneMax.Moments.single_coefficient

-- Occupation
#print axioms OneMax.Bellman.Model.total_zero
#print axioms OneMax.Bellman.Model.total_step
#print axioms OneMax.Bellman.Model.cost_evaluates
#print axioms OneMax.Bellman.Model.total_linear
#print axioms OneMax.Bellman.Model.total_mono
#print axioms OneMax.Bellman.Model.poisson
#print axioms OneMax.Bellman.Model.telescope
#print axioms OneMax.Bellman.Model.performance_difference
#print axioms OneMax.Bellman.Model.cost_identity
#print axioms OneMax.Bellman.Model.extra_cost

-- Potential
#print axioms OneMax.Bellman.Model.dominates
#print axioms OneMax.Bellman.Model.sqrt_prod
#print axioms OneMax.Bellman.Model.pointwise
#print axioms OneMax.Bellman.Model.next_constant
#print axioms OneMax.Bellman.Model.next_drop
#print axioms OneMax.Bellman.Model.next_local
#print axioms OneMax.Bellman.Model.drift
#print axioms OneMax.Bellman.Model.time_factor
#print axioms OneMax.Bellman.Model.good_step

-- Psi
#print axioms OneMax.Psi.separate
#print axioms OneMax.Psi.first_grid
#print axioms OneMax.Psi.second_grid
#print axioms OneMax.Psi.exact_targets
#print axioms OneMax.Psi.dyadic_nonconvergence

-- SmallAction
#print axioms OneMax.SmallAction.avg_const
#print axioms OneMax.SmallAction.avg_sub
#print axioms OneMax.SmallAction.avg_scale
#print axioms OneMax.SmallAction.avg_le
#print axioms OneMax.SmallAction.gap_two
#print axioms OneMax.SmallAction.gap_large
#print axioms OneMax.SmallAction.upper_jump
#print axioms OneMax.SmallAction.reward_residual
#print axioms OneMax.SmallAction.contraction
#print axioms OneMax.SmallAction.value_error
#print axioms OneMax.SmallAction.continuation_margin
#print axioms OneMax.SmallAction.strict_deviation
#print axioms OneMax.SmallAction.gap_of_data
#print axioms OneMax.SmallAction.strict_optimality
#print axioms OneMax.SmallAction.comparison
#print axioms OneMax.SmallAction.policy_comparison

-- Threshold
#print axioms OneMax.Threshold.cost_iff
#print axioms OneMax.Threshold.value_iff
#print axioms OneMax.Threshold.bellman_ineq_iff
#print axioms OneMax.Threshold.finite_bellman
#print axioms OneMax.Threshold.comparison
#print axioms OneMax.Threshold.beats_iff
#print axioms OneMax.Threshold.loses_iff
#print axioms OneMax.Threshold.Grid.cost_gt
#print axioms OneMax.Threshold.Grid.rate_lt_one
#print axioms OneMax.Threshold.Grid.rate_pos
#print axioms OneMax.Threshold.Grid.unique_iff
#print axioms OneMax.Threshold.Grid.beaten_iff
#print axioms OneMax.Threshold.Grid.tie_iff
#print axioms OneMax.Threshold.Grid.finite_threshold
#print axioms OneMax.Threshold.Grid.unique_tie_horizon
