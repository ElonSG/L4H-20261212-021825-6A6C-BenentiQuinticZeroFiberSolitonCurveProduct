import BenentiNormalization
import BenentiEndSeparation

namespace BenentiProper

open BenentiNormalization BenentiEndSeparation Set Filter

private theorem normalization_closed :
    IsClosed {z : ℝ × ℝ × ℝ | z.1 * z.2.2 = (z.2.1 + 4) * (z.2.1 + 1)} := by
  apply isClosed_eq <;> fun_prop

private theorem parameters_continuous :
    Continuous (fun z : N => z.val.1) ∧ Continuous (fun z : N => z.val.2.1) ∧
      Continuous (fun z : N => z.val.2.2) := by
  exact ⟨continuous_fst.comp continuous_subtype_val,
    (continuous_fst.comp continuous_snd).comp continuous_subtype_val,
    (continuous_snd.comp continuous_snd).comp continuous_subtype_val⟩

theorem map_continuous : Continuous BenentiNormalization.map := by
  rcases parameters_continuous with ⟨hs,hr,hw⟩
  apply Continuous.subtype_mk
  unfold phase coordU coordV coordA coordB
  fun_prop

theorem box_compact (R S W : ℝ) :
    IsCompact {z : N | |z.val.1| ≤ S ∧ |z.val.2.1| ≤ R ∧ |z.val.2.2| ≤ W} := by
  have hbox :
      IsCompact (Icc (-S) S ×ˢ (Icc (-R) R ×ˢ Icc (-W) W) : Set (ℝ × ℝ × ℝ)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hemb : Topology.IsClosedEmbedding (Subtype.val : N → ℝ × ℝ × ℝ) :=
    normalization_closed.isClosedEmbedding_subtypeVal
  have heq : (Subtype.val : N → ℝ × ℝ × ℝ) ⁻¹'
      (Icc (-S) S ×ˢ (Icc (-R) R ×ˢ Icc (-W) W)) =
      {z : N | |z.val.1| ≤ S ∧ |z.val.2.1| ≤ R ∧ |z.val.2.2| ≤ W} := by
    ext z
    change (-S ≤ z.val.1 ∧ z.val.1 ≤ S) ∧
        ((-R ≤ z.val.2.1 ∧ z.val.2.1 ≤ R) ∧ (-W ≤ z.val.2.2 ∧ z.val.2.2 ≤ W)) ↔ _
    simp only [mem_ofPred_eq, abs_le]
  rw [← heq]
  exact hemb.isCompact_preimage hbox

private theorem abs_le_of_sq_le (x B : ℝ) (h : x^2 ≤ B) : |x| ≤ |B|+1 := by
  have habs : 0 ≤ |x| := abs_nonneg x
  have hb : 0 ≤ |B| := abs_nonneg B
  have hB := le_abs_self B
  have hsq : |x|^2 = x^2 := sq_abs x
  by_contra! hlarge
  have h1 : 1 < |x| := by linarith
  have hh := mul_nonneg (sub_nonneg.mpr h1.le) habs
  nlinarith only [hsq, h, hB, hlarge, hh]

theorem map_compact_preimage {K : Set F} (hK : IsCompact K) :
    IsCompact (BenentiNormalization.map ⁻¹' K) := by
  let U : F → ℝ := fun z => z.val.1.1
  let V : F → ℝ := fun z => z.val.1.2
  let P : F → ℝ := fun z => z.val.2.2
  have hU : Continuous U := (continuous_fst.comp continuous_fst).comp continuous_subtype_val
  have hV : Continuous V := (continuous_snd.comp continuous_fst).comp continuous_subtype_val
  have hP : Continuous P := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  obtain ⟨u0, hu0⟩ := hK.exists_bound_of_continuousOn hU.continuousOn
  obtain ⟨v0, hv0⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  obtain ⟨p0, hp0⟩ := hK.exists_bound_of_continuousOn hP.continuousOn
  let R := |v0| + 1
  let S := |2 * R + (|u0|)| + 1
  let W := |p0| + S * (3 * R + 5 + S^2)
  apply (box_compact R S W).of_isClosed_subset (hK.isClosed.preimage map_continuous)
  intro z hz
  have hrv : z.val.2.1^2 ≤ v0 := by
    have h := hv0 (BenentiNormalization.map z) hz
    change ‖z.val.2.1^2‖ ≤ v0 at h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z.val.2.1)] at h
    exact h
  have hR : |z.val.2.1| ≤ R := abs_le_of_sq_le _ _ hrv
  have hRu : z.val.2.1 ≤ R := (le_abs_self _).trans hR
  have hvalU : |2*z.val.2.1 - z.val.1^2| ≤ |u0| := by
    have h := hu0 (BenentiNormalization.map z) hz
    change ‖2*z.val.2.1-z.val.1^2‖ ≤ u0 at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_abs_self _)
  have hSsq : z.val.1^2 ≤ 2*R + |u0| := by
    have h := (abs_le.mp hvalU).1
    linarith
  have hS : |z.val.1| ≤ S := abs_le_of_sq_le _ _ hSsq
  have hPB : |coordB z| ≤ |p0| := by
    have h := hp0 (BenentiNormalization.map z) hz
    change ‖-coordB z‖ ≤ p0 at h
    rw [Real.norm_eq_abs, abs_neg] at h
    exact h.trans (le_abs_self _)
  have hwEq : z.val.2.2 = -coordB z + z.val.1*(3*z.val.2.1+5-z.val.1^2) := by
    unfold coordB
    ring
  have hSpos : 0 ≤ S := by unfold S; linarith [abs_nonneg (2*R+|u0|)]
  have hS2 : z.val.1^2 ≤ S^2 := by
    rw [← sq_abs z.val.1]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  have hmid : |3*z.val.2.1+5-z.val.1^2| ≤ 3*R+5+S^2 := by
    have hneg : -R ≤ z.val.2.1 := (abs_le.mp hR).1
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg z.val.1]
  have hw : |z.val.2.2| ≤ W := by
    have htri := abs_add_le (-coordB z) (z.val.1*(3*z.val.2.1+5-z.val.1^2))
    rw [abs_neg, abs_mul] at htri
    rw [hwEq]
    have hm := mul_le_mul hS hmid (abs_nonneg _) hSpos
    exact htri.trans (add_le_add hPB hm)
  exact ⟨hS,hR,hw⟩

theorem map_isProper : IsProperMap BenentiNormalization.map :=
  isProperMap_iff_isCompact_preimage.mpr ⟨map_continuous, fun _ hK => map_compact_preimage hK⟩

theorem map_closed : IsClosedMap BenentiNormalization.map := map_isProper.isClosedMap

theorem closed_left : IsClosed left := by
  rcases parameters_continuous with ⟨hs,_,hw⟩
  exact isClosed_le continuous_const (hs.add hw)

theorem closed_right : IsClosed right := by
  rcases parameters_continuous with ⟨hs,_,hw⟩
  exact isClosed_le (hs.add hw) continuous_const

theorem left_union_right : left ∪ right = (univ : Set N) := by
  apply eq_univ_of_forall
  intro z
  exact le_total (0:ℝ) (z.val.1+z.val.2.2)

theorem core_compact : IsCompact core := box_compact 30 30 30

/-- The full line over the repeated root `-4` in the normalization. -/
def repeatedRootLine (w : ℝ) : N := ⟨(0,-4,w), by norm_num⟩

theorem line_continuous : Continuous repeatedRootLine := by
  apply Continuous.subtype_mk
  fun_prop

theorem lineMomentum (w : ℝ) : (BenentiNormalization.map (repeatedRootLine w)).val.2.2 = w := by
  simp [BenentiNormalization.map,phase,coordB,repeatedRootLine]

private theorem compact_pv_bounds {K : Set F} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ z ∈ K, |z.val.2.2| ≤ M := by
  let P : F → ℝ := fun z => z.val.2.2
  have hP : Continuous P := (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  simpa only [P, Real.norm_eq_abs] using hK.exists_bound_of_continuousOn hP.continuousOn

theorem line_escapes_atTop {K : Set F} (hK : IsCompact K) :
    ∀ᶠ t : ℝ in atTop, BenentiNormalization.map (repeatedRootLine t) ∉ K := by
  obtain ⟨M,hM⟩ := compact_pv_bounds hK
  filter_upwards [eventually_gt_atTop M] with t ht hK'
  have hm := hM _ hK'
  rw [lineMomentum] at hm
  exact (not_le_of_gt ht) ((le_abs_self _).trans hm)

theorem line_escapes_atBot {K : Set F} (hK : IsCompact K) :
    ∀ᶠ t : ℝ in atBot, BenentiNormalization.map (repeatedRootLine t) ∉ K := by
  obtain ⟨M,hM⟩ := compact_pv_bounds hK
  filter_upwards [eventually_lt_atBot (-M)] with t ht hK'
  have hm := hM _ hK'
  rw [lineMomentum] at hm
  linarith only [ht, (abs_le.mp hm).1]

theorem left_escape (K : Set F) (hK : IsCompact K) :
    ∃ z ∈ left, BenentiNormalization.map z ∉ K := by
  obtain ⟨M,hM⟩ := compact_pv_bounds hK
  let t := |M|+1
  refine ⟨repeatedRootLine t, ?_, ?_⟩
  · change 0 ≤ 0+t
    have := abs_nonneg M
    linarith
  · intro h
    have hm := hM _ h
    rw [lineMomentum] at hm
    have h := le_abs_self t
    have h' := le_abs_self M
    dsimp [t] at *
    linarith

theorem right_escape (K : Set F) (hK : IsCompact K) :
    ∃ z ∈ right, BenentiNormalization.map z ∉ K := by
  obtain ⟨M,hM⟩ := compact_pv_bounds hK
  let t := -(|M|+1)
  refine ⟨repeatedRootLine t, ?_, ?_⟩
  · change 0+t ≤ 0
    have := abs_nonneg M
    linarith
  · intro h
    have hm := hM _ h
    rw [lineMomentum] at hm
    have h' := le_abs_self M
    have h'' := (abs_le.mp hm).1
    dsimp [t] at *
    linarith

theorem no_connected_cocompact_exhaustion
    (hsurj : Function.Surjective BenentiNormalization.map)
    (hoverlap : ∀ x ∈ left, ∀ y ∈ right,
      BenentiNormalization.map x = BenentiNormalization.map y → x ∈ core ∨ y ∈ core) :
    ¬ HasPreconnectedComplements F :=
  not_hasPreconnectedComplements_of_closed_surjection map_continuous map_closed hsurj
    closed_left closed_right left_union_right core_compact hoverlap left_escape right_escape

end BenentiProper
