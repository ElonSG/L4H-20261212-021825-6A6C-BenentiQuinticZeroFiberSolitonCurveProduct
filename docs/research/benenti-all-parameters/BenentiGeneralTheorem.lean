import BenentiGeneralSurjective
import BenentiGeneralProper

namespace BenentiGeneralTheorem

open Polynomial BenentiChecks BenentiEndSeparation

abbrev OriginalFiber (a b c k : ℝ) := {z : (ℝ × ℝ) × (ℝ × ℝ) //
  companion z.1.1 z.1.2 ∣ potential a b c k - momentum z.1.1 z.2.1 z.2.2 ^ 2}

private noncomputable def shiftScale (c g : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((z.1.1 - 2*c, z.1.2 - c*z.1.1 + c^2), ((z.2.1+c*z.2.2)/g,z.2.2/g))

private noncomputable def unshiftScale (c g : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((z.1.1 + 2*c, z.1.2 + c*z.1.1 + c^2), (g*z.2.1-c*g*z.2.2,g*z.2.2))

private theorem shift_unshift (c g : ℝ) (hg : g ≠ 0) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    shiftScale c g (unshiftScale c g z) = z := by
  rcases z with ⟨⟨u,v⟩,⟨pu,pv⟩⟩
  simp only [shiftScale,unshiftScale,Prod.mk.injEq]
  constructor <;> constructor <;> field_simp <;> ring

private theorem unshift_shift (c g : ℝ) (hg : g ≠ 0) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    unshiftScale c g (shiftScale c g z) = z := by
  rcases z with ⟨⟨u,v⟩,⟨pu,pv⟩⟩
  simp only [shiftScale,unshiftScale,Prod.mk.injEq]
  constructor <;> constructor <;> field_simp <;> ring

private theorem shifted_membership (a b c g : ℝ) (hg : g ≠ 0)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    (companion z.1.1 z.1.2 ∣ potential a b c (g^2) - momentum z.1.1 z.2.1 z.2.2 ^ 2) ↔
    (let y := shiftScale c g z;
      companion y.1.1 y.1.2 ∣ potential (-(c-a)) (-(c-b)) 0 1 -
        momentum y.1.1 y.2.1 y.2.2 ^ 2) := by
  simpa only [shiftScale, neg_sub] using BenentiGeneralAlgebra.normalize_fiber_membership
    a b c g z.1.1 z.1.2 z.2.1 z.2.2 hg

noncomputable def normalizationHomeomorph (a b c g : ℝ) (hg : g ≠ 0) :
    OriginalFiber a b c (g^2) ≃ₜ BenentiGeneralNormalization.F (c-a) (c-b) where
  toFun z := ⟨shiftScale c g z.val, (shifted_membership a b c g hg z.val).mp z.2⟩
  invFun z := ⟨unshiftScale c g z.val, (shifted_membership a b c g hg _).mpr
    (by simpa only [shift_unshift c g hg] using z.2)⟩
  left_inv z := Subtype.ext (unshift_shift c g hg z.val)
  right_inv z := Subtype.ext (shift_unshift c g hg z.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold shiftScale
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold unshiftScale
    fun_prop

theorem normalized_no_preconnected_complements (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ¬ HasPreconnectedComplements (BenentiGeneralNormalization.F p q) :=
  BenentiGeneralProper.no_connected_cocompact_exhaustion
    (BenentiGeneralNormalization.map_surjective hp hq)
    (BenentiGeneralNormalization.opposite_lift_core hp hq)

/-- Each full real companion zero fiber fails the proposed product identification. -/
theorem every_admissible_fiber_disproof (a b c k : ℝ)
    (hab : a < b) (hbc : b < c) (hk : 0 < k) :
    ¬ Nonempty (OriginalFiber a b c k ≃ₜ Soliton × Soliton) := by
  let g := Real.sqrt k
  have hg2 : g ^ 2 = k := Real.sq_sqrt hk.le
  have hg : g ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  rw [← hg2]
  rintro ⟨e⟩
  have e' := (normalizationHomeomorph a b c g hg).symm.trans e
  exact normalized_no_preconnected_complements (c-a) (c-b)
    (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hbc)
    (HasPreconnectedComplements.ofHomeomorph e' soliton_product_hasPreconnectedComplements)

end BenentiGeneralTheorem
