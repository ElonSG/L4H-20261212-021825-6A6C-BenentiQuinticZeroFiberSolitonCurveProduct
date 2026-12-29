import Target
import BenentiProper
import BenentiSurjective

open BenentiNormalization BenentiEndSeparation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨e : F ≃ₜ Soliton × Soliton⟩ :=
    h (-4) (-1) 0 1 (by norm_num) (by norm_num) (by norm_num)
  exact BenentiProper.no_connected_cocompact_exhaustion map_surjective opposite_lift_core
    (HasPreconnectedComplements.ofHomeomorph e soliton_product_hasPreconnectedComplements)
