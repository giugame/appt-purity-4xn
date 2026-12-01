import APPT.Cuts
import APPT.Extreme
import APPT.Lift
import APPT.Normalized
import APPT.Convex
import Lean.Util.CollectAxioms

/- The default build fails if the theorem dependency graph contains an axiom
outside the three standard Lean foundations used by Mathlib. -/
open Lean in
run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``APPT.four_vectors, ``APPT.cone_complete, ``APPT.ray_extreme,
               ``APPT.primitive, ``APPT.expanded_complete, ``APPT.stats_from_same_rays,
               ``APPT.all_finite, ``APPT.all_signs, ``APPT.central_optimum,
               ``APPT.every_vertex, ``APPT.spectrum_bound, ``APPT.normalized_purity,
               ``APPT.polytope_bound, ``APPT.polytope_attained] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless permitted.contains ax do
        throwError "{name} uses unexpected axiom {ax}"
    logInfo m!"{name}: {axioms}"
