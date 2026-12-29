import Target
import BenentiGeneralTheorem

open BenentiGeneralTheorem

example : ¬ wishpool_target_prop := by
  intro h
  exact every_admissible_fiber_disproof (-4) (-1) 0 1 (by norm_num) (by norm_num) (by norm_num)
    (h (-4) (-1) 0 1 (by norm_num) (by norm_num) (by norm_num))

#print axioms BenentiGeneralOverlap.bounded_opposite_lifts
#print axioms BenentiGeneralAlgebra.normalize_fiber_membership
#print axioms BenentiGeneralNormalization.map_surjective
#print axioms BenentiGeneralTheorem.every_admissible_fiber_disproof
