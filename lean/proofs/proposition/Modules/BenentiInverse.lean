import BenentiChecks

namespace BenentiInverse

open Polynomial BenentiChecks

private theorem companion_degree (u v : ℝ) : (companion u v).natDegree = 2 := by
  unfold companion
  rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact (by simpa using natDegree_C_mul_X_pow_le u 1 : (C u * X).natDegree ≤ 1).trans_lt one_lt_two

private theorem companion_monic (u v : ℝ) : (companion u v).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 2 (companion_degree u v).le
  simp [companion, coeff_X_pow]

private theorem mk_linear_unique (u v a b : ℝ)
    (h : AdjoinRoot.mk (companion u v) (C a + C b * X) = 0) : a = 0 ∧ b = 0 := by
  have hz : C a + C b * X = 0 := by
    by_contra hne
    apply (companion_monic u v).not_dvd_of_natDegree_lt hne _ (AdjoinRoot.mk_eq_zero.mp h)
    rw [companion_degree, add_comm]
    exact natDegree_linear_le.trans_lt one_lt_two
  constructor
  · simpa [coeff_add, coeff_C_mul_X] using congrArg (fun p : ℝ[X] => p.coeff 0) hz
  · simpa [coeff_add, coeff_C_mul_X] using congrArg (fun p : ℝ[X] => p.coeff 1) hz

theorem mk_linear_inj (u v a b c d : ℝ)
    (h : AdjoinRoot.mk (companion u v) (C a + C b * X) =
      AdjoinRoot.mk (companion u v) (C c + C d * X)) : a = c ∧ b = d := by
  have hv : C (a-c) + C (b-d) * X = C a + C b * X - (C c + C d * X) := by
    simp only [map_sub]
    ring
  have he := mk_linear_unique u v (a-c) (b-d) (by rw [hv, map_sub, h, sub_self])
  exact ⟨sub_eq_zero.mp he.1, sub_eq_zero.mp he.2⟩

private theorem companion_linear_isCoprime (u v j : ℝ) (h : (companion u v).eval j ≠ 0) :
    IsCoprime (companion u v) (X - C j) := by
  obtain ⟨p, hp⟩ := X_sub_C_dvd_sub_C_eval (a := j) (p := companion u v)
  refine ⟨C ((companion u v).eval j)⁻¹, -C ((companion u v).eval j)⁻¹ * p, ?_⟩
  calc
    _ = C ((companion u v).eval j)⁻¹ * (companion u v - (X - C j) * p) := by ring
    _ = C ((companion u v).eval j)⁻¹ * C ((companion u v).eval j) := by
      rw [← hp]
      ring_nf
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h, map_one]

private theorem square_linear (u v z0 z1 : ℝ) :
    AdjoinRoot.mk (companion u v) ((C z0 + C z1 * X) ^ 2) =
      AdjoinRoot.mk (companion u v)
        (C (z0 ^ 2 - z1 ^ 2 * v) + C (2*z0*z1+z1^2*u) * X) := by
  have hpoly : (C z0 + C z1 * X) ^ 2 =
      C (z0 ^ 2 - z1 ^ 2 * v) + C (2*z0*z1+z1^2*u) * X +
        C (z1 ^ 2) * companion u v := by
    simp only [companion, map_sub, map_add, map_pow, map_mul, map_ofNat]
    ring
  rw [hpoly, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero]

noncomputable def rootFactors : ℝ[X] := (X - C (-4)) * (X - C (-1))

private theorem potential_eq : potential (-4) (-1) 0 1 = -X * rootFactors ^ 2 := by
  unfold potential rootFactors
  rw [map_one, map_zero, one_mul, zero_sub, mul_pow]
  ring

/-- Cancel the two fixed linear factors only when neither divides the companion. -/
theorem obtain_root_coordinates (u v pu pv : ℝ)
    (h : companion u v ∣ potential (-4) (-1) 0 1 - momentum u pu pv ^ 2)
    (h4 : (companion u v).eval (-4) ≠ 0) (h1 : (companion u v).eval (-1) ≠ 0) :
    ∃ z0 z1 : ℝ, z0 ^ 2 - z1 ^ 2 * v = 0 ∧ 2*z0*z1+z1^2*u = -1 ∧
      AdjoinRoot.mk (companion u v) (rootFactors * (C z0 + C z1 * X)) =
        AdjoinRoot.mk (companion u v) (momentum u pu pv) := by
  let q := companion u v
  let m := momentum u pu pv
  let k := AdjoinRoot.mk q
  obtain ⟨a, b, hab⟩ := (companion_linear_isCoprime u v (-4) h4).mul_right
    (companion_linear_isCoprime u v (-1) h1)
  change a * q + b * rootFactors = 1 at hab
  have hb : k b * k rootFactors = 1 := by
    have hk := congrArg k hab
    change _ = _ at hk
    dsimp only [k] at hk ⊢
    simpa only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] using hk
  let p := (b * m) %ₘ q
  have hpdeg : p.natDegree ≤ 1 := by
    have hq : q ≠ 1 := by
      intro he
      have hc := congrArg Polynomial.natDegree he
      change (companion u v).natDegree = _ at hc
      rw [companion_degree, natDegree_one] at hc
      contradiction
    have hlt := natDegree_modByMonic_lt (b * m) (companion_monic u v) hq
    rw [companion_degree] at hlt
    exact Nat.le_of_lt_succ hlt
  obtain ⟨z1, z0, hz⟩ := exists_eq_X_add_C_of_natDegree_le_one hpdeg
  let Z : ℝ[X] := C z0 + C z1 * X
  have hZ : k Z = k b * k m := by
    have hrem : k p = k (b * m) := AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
    rw [map_mul] at hrem
    simpa only [hz, Z, add_comm] using hrem
  have hphase : k rootFactors * k Z = k m := by
    rw [hZ, ← mul_assoc, mul_comm (k rootFactors) (k b), hb, one_mul]
  have hSq : -(k X) * (k rootFactors) ^ 2 = (k m) ^ 2 := by
    have he := AdjoinRoot.mk_eq_zero.mpr h
    rw [map_sub, sub_eq_zero, potential_eq, map_mul, map_neg, map_pow, map_pow] at he
    exact he
  have hZsq : (k Z) ^ 2 = -(k X) := by
    calc
      (k Z)^2 = (k b)^2 * (k m)^2 := by rw [hZ, mul_pow]
      _ = -(k X) * (k b * k rootFactors)^2 := by rw [← hSq]; ring
      _ = -(k X) := by rw [hb]; ring
  have hlin : k (C (z0 ^ 2 - z1 ^ 2 * v) + C (2*z0*z1+z1^2*u) * X) =
      k (C 0 + C (-1) * X) := by
    rw [← square_linear, map_pow, hZsq]
    simp
  have hc := mk_linear_inj _ _ _ _ _ _ hlin
  exact ⟨z0,z1,hc.1,hc.2, by rw [map_mul]; exact hphase⟩

end BenentiInverse
