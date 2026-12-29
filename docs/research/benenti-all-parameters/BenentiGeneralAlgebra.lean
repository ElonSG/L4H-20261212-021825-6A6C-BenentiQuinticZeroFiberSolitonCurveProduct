import BenentiChecks

namespace BenentiGeneralAlgebra

open Polynomial BenentiChecks

private theorem shifted_companion (c u v : ℝ) :
    (companion u v).comp (X + C c) = companion (u - 2 * c) (v - c * u + c ^ 2) := by
  simp only [companion, pow_comp, X_comp, sub_comp, mul_comp, C_comp, add_comp,
    map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

private theorem shifted_momentum (c g u pu pv : ℝ) (hg : g ≠ 0) :
    (momentum u pu pv).comp (X + C c) =
      C g * momentum (u - 2 * c) ((pu + c * pv) / g) (pv / g) := by
  have hpv : g * (pv / g) = pv := by field_simp
  have hpu : g * ((pu + c * pv) / g) = pu + c * pv := by field_simp
  simp only [momentum, add_comp, mul_comp, sub_comp, C_comp, X_comp, map_sub, map_mul, map_ofNat]
  rw [mul_add, mul_left_comm (C g) _, ← map_mul, ← map_mul, hpu, hpv]
  simp only [map_add, map_mul]
  ring

private theorem shifted_potential (a b c g : ℝ) :
    (potential a b c (g ^ 2)).comp (X + C c) =
      C (g ^ 2) * potential (a - c) (b - c) 0 1 := by
  simp only [potential, mul_comp, sub_comp, pow_comp, X_comp, C_comp, map_one, map_zero,
    map_sub, one_mul]
  have h₁ : C c - (X + C c) = -X := by ring
  have h₂ : X + C c - C a = X - (C a - C c) := by ring
  have h₃ : X + C c - C b = X - (C b - C c) := by ring
  rw [h₁, h₂, h₃, zero_sub]
  ring

/-- Shift the simple root to zero and divide the momentum by a nonzero square root of the scale. -/
theorem normalize_fiber_membership (a b c g u v pu pv : ℝ) (hg : g ≠ 0) :
    companion u v ∣ potential a b c (g ^ 2) - momentum u pu pv ^ 2 ↔
    companion (u - 2 * c) (v - c * u + c ^ 2) ∣
      potential (a - c) (b - c) 0 1 -
        momentum (u - 2 * c) ((pu + c * pv) / g) (pv / g) ^ 2 := by
  let Q := companion u v
  let R := potential a b c (g ^ 2) - momentum u pu pv ^ 2
  have hcancel : (Q.comp (X + C c)).comp (X - C c) = Q := by
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hd := dvd_comp_X_add_C_iff (Q.comp (X + C c)) R c
  rw [hcancel] at hd
  rw [← hd]
  dsimp [Q, R]
  rw [shifted_companion, sub_comp, shifted_potential, pow_comp, shifted_momentum c g u pu pv hg,
    mul_pow, ← map_pow, ← mul_sub]
  exact (isUnit_C.mpr (pow_ne_zero 2 hg).isUnit).dvd_mul_left

/-- Monic division of the normalized quintic formulas, before specializing either double root. -/
theorem remainder_identity (p q s r w : ℝ) (h : s * w = (r + p) * (r + q)) :
    (X + C p) * (X + C q) * (C r - X) -
      C s * (C (r * w - s * r ^ 2) + C (-w + s * (3 * r + (p + q) - s ^ 2)) * X) =
    companion (2 * r - s ^ 2) (r ^ 2) * (-X + C (s ^ 2 - r - (p + q))) := by
  apply Polynomial.funext
  intro x
  simp [companion, eval_sub, eval_add, eval_mul, eval_pow, eval_neg]
  linear_combination (x - r) * h

/-- A lift over a nodal companion root. Here the normalized double roots are `-d²` and `j'`. -/
theorem node_lift_coordinates (d j' z : ℝ) :
    let s := d + z
    let r := d * z
    let w := d * (r - j')
    let x := -z ^ 2
    let L := z * (x - j')
    s * w = (r + d ^ 2) * (r - j') ∧
      2 * r - s ^ 2 = -d ^ 2 + x ∧ r ^ 2 = -d ^ 2 * x ∧
      r * w - s * r ^ 2 = d ^ 2 * L ∧
      -w + s * (3 * r + (d ^ 2 - j') - s ^ 2) = L := by
  dsimp only
  constructor <;> [ring; skip]
  constructor <;> [ring; skip]
  constructor <;> [ring; skip]
  constructor <;> ring

end BenentiGeneralAlgebra
