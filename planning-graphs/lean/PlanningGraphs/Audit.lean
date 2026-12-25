import PlanningGraphs.Upper
import PlanningGraphs.Lower
import PlanningGraphs.Actions
import PlanningGraphs.OneDim
import PlanningGraphs.Gate
import PlanningGraphs.Few
import PlanningGraphs.Rotation
import PlanningGraphs.Counting

/-!
# Audit

Lists the axioms behind every result. Only Lean's three standard axioms may appear:
`propext`, `Classical.choice` and `Quot.sound`. A gap in a proof would show up as `sorryAx`.
-/

open PlanningGraphs

#print axioms upper_bound
#print axioms lower_bound
#print axioms one_dim_lower_bound
#print axioms finite_actions
#print axioms lower_bound_restricted
#print axioms replan_upper_bound
#print axioms replan_lower_bound
#print axioms replan_lower_bound_restricted
#print axioms slow_model
#print axioms counting_planning
#print axioms counting_replanning
#print axioms gate_iff_faithful
#print axioms gate_lower_bound
#print axioms no_finite_graph
#print axioms history_graph
#print axioms two_actions_lower_bound
