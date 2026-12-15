import AstraLive.AnalyticEuler
import AstraLive.AnalyticEulerProof
import AstraLive.CoerciveInverse
import AstraLive.KauersZeilberger1b
import AstraLive.KauersZeilberger1bAnalytic
import AstraLive.KauersZeilberger1bReduction
import AstraLive.Leading
import AstraLive.LocalEuler
import AstraLive.LocalEulerProof
import AstraLive.LogExpansionUniqueness
import AstraLive.LogSeries
import AstraLive.OddRunCorner
import AstraLive.OddRunCornerProof
import AstraLive.OddRunEuler
import AstraLive.OddRunEulerProof
import AstraLive.OddRunKernel
import AstraLive.OddRunKernelProof
import AstraLive.OddRunRadial
import AstraLive.OddRunSymbol
import AstraLive.OddRunSymbolProof
import AstraLive.OddRunTableaux
import AstraLive.OddRunTableauxProof
import AstraLive.OddRunWalk
import AstraLive.OddRunWalkProof
import AstraLive.ScaledLogRemainder
import AstraLive.Solution
import AstraLive.YoungRuns1a.CoerciveInverse
import AstraLive.YoungRuns1a.Conjecture
import AstraLive.YoungRuns1a.CornerValues
import AstraLive.YoungRuns1a.Definitions
import AstraLive.YoungRuns1a.Euler
import AstraLive.YoungRuns1a.Kernel
import AstraLive.YoungRuns1a.KernelDefinition
import AstraLive.YoungRuns1a.LocalModelDefinition
import AstraLive.YoungRuns1a.Radial
import AstraLive.YoungRuns1a.Recurrence
import AstraLive.YoungRuns1a.RunDefinitions
import AstraLive.YoungRuns1a.RunExcursions
import AstraLive.YoungRuns1a.Runs
import AstraLive.YoungRuns1a.SeriesBounds
import AstraLive.YoungRuns1a.Subcritical
import AstraLive.YoungRuns1a.TableauEquation
import AstraLive.YoungRuns1a.Tableaux
import AstraLive.YoungRuns1a.Transfer
import AstraLive.YoungRuns1a.Walks

#check LogObstruction.exact_log_degrees
#print axioms LogObstruction.exact_log_degrees
#check LogObstruction.no_euler_equation
#print axioms LogObstruction.no_euler_equation
#check YoungRuns1a.G_eq_card_ballotWord
#print axioms YoungRuns1a.G_eq_card_ballotWord
#check YoungRuns1a.G_eq_card_excursion
#print axioms YoungRuns1a.G_eq_card_excursion
#check YoungRuns1a.G_eq_card_runExcursion
#print axioms YoungRuns1a.G_eq_card_runExcursion
#check YoungRuns1a.eliminate_run_weights
#print axioms YoungRuns1a.eliminate_run_weights
#check YoungRuns1a.G_series_summable
#print axioms YoungRuns1a.G_series_summable
#check YoungRuns1a.tableauSeries_eulerEquation
#print axioms YoungRuns1a.tableauSeries_eulerEquation
#check YoungRuns1a.radial_log_integral
#print axioms YoungRuns1a.radial_log_integral
#check YoungRuns1a.corner_value_enclosures
#print axioms YoungRuns1a.corner_value_enclosures
#check YoungRuns1a.critical_symbol_bound
#print axioms YoungRuns1a.critical_symbol_bound
#check YoungRuns1a.coercive_inverse
#print axioms YoungRuns1a.coercive_inverse
#check YoungRuns.conjecture1b_of_no_euler_equation
#print axioms YoungRuns.conjecture1b_of_no_euler_equation
#check YoungRuns.H_eq_card_odd_ballot_word
#print axioms YoungRuns.H_eq_card_odd_ballot_word
#check YoungRuns.H_eq_card_odd_excursion
#print axioms YoungRuns.H_eq_card_odd_excursion
#check YoungRuns.path_start
#print axioms YoungRuns.path_start
#check YoungRuns.path_step
#print axioms YoungRuns.path_step
#check YoungRuns.straight_jump_inside
#print axioms YoungRuns.straight_jump_inside
#check YoungRuns.allowed_odd_runs_recombine
#print axioms YoungRuns.allowed_odd_runs_recombine
#check YoungRuns.recurrence_to_stretched_euler
#print axioms YoungRuns.recurrence_to_stretched_euler
#check YoungRuns.coeff_evalEuler
#print axioms YoungRuns.coeff_evalEuler
#check YoungRuns.realize_iterated_euler
#print axioms YoungRuns.realize_iterated_euler
#check YoungRuns.realize_euler_equation
#print axioms YoungRuns.realize_euler_equation
#check YoungRuns.H_weighted_summable
#print axioms YoungRuns.H_weighted_summable
#check YoungRuns.H_recurrence_to_analytic_euler
#print axioms YoungRuns.H_recurrence_to_analytic_euler
#check YoungRuns.eval_fallingEuler
#print axioms YoungRuns.eval_fallingEuler
#check YoungRuns.local_euler_indicial
#print axioms YoungRuns.local_euler_indicial
#check YoungRuns.critical_odd_symbol_gap
#print axioms YoungRuns.critical_odd_symbol_gap
#check YoungRuns.subcritical_odd_symbol_gap
#print axioms YoungRuns.subcritical_odd_symbol_gap
#check YoungRuns.coercive_inverse
#print axioms YoungRuns.coercive_inverse
#check YoungRuns.leading_radial_log_integral
#print axioms YoungRuns.leading_radial_log_integral
#check YoungRuns.log_expansion_unique
#print axioms YoungRuns.log_expansion_unique
#check YoungRuns.scaled_log_remainder_pairing
#print axioms YoungRuns.scaled_log_remainder_pairing
#check YoungRuns.corner_bounds_H
#print axioms YoungRuns.corner_bounds_H
#check YoungRuns.corner_nonvanishing_H
#print axioms YoungRuns.corner_nonvanishing_H
