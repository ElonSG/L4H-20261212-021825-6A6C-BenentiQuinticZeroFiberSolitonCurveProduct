import Mathlib

namespace BenentiChecks

open Polynomial

noncomputable def companion (u v : ℝ) : Polynomial ℝ := X ^ 2 - C u * X + C v

noncomputable def momentum (u pu pv : ℝ) : Polynomial ℝ := C pu + (C u - X) * C pv

noncomputable def potential (a b c k : ℝ) : Polynomial ℝ :=
  C k * (C c - X) * (X - C a) ^ 2 * (X - C b) ^ 2

theorem companion_pair (a x : ℝ) :
    companion (a + x) (a * x) = (X - C a) * (X - C x) := by
  simp only [companion, map_add, map_mul]
  ring

theorem momentum_at_first_root (a x l : ℝ) :
    momentum (a + x) (l * x) (-l) = C l * (X - C a) := by
  simp only [momentum, map_add, map_mul, map_neg]
  ring

theorem first_node_stratum (a b c k x l : ℝ) :
    companion (a + x) (a * x) ∣
      potential a b c k - momentum (a + x) (l * x) (-l) ^ 2 ↔
    x = a ∨ l ^ 2 = k * (c - x) * (x - b) ^ 2 := by
  rw [companion_pair, momentum_at_first_root]
  have hfactor : potential a b c k - (C l * (X - C a)) ^ 2 =
      (X - C a) * ((X - C a) * (C k * (C c - X) * (X - C b) ^ 2 - C l ^ 2)) := by
    unfold potential
    ring
  rw [hfactor, mul_dvd_mul_iff_left (X_sub_C_ne_zero a), dvd_iff_isRoot]
  simp [IsRoot, eval_mul, eval_sub, eval_pow, sub_eq_zero, eq_comm]

theorem node_momentum_vanishes (a b c k u v pu pv : ℝ)
    (h : companion u v ∣ potential a b c k - momentum u pu pv ^ 2)
    (ha : (companion u v).eval a = 0) : pu = (a - u) * pv := by
  obtain ⟨e, he⟩ := h
  have hvalue := congrArg (fun p : Polynomial ℝ => p.eval a) he
  simp [eval_sub, eval_mul, eval_pow, potential, momentum, ha] at hvalue
  nlinarith only [hvalue, sq_nonneg (pu + (u - a) * pv)]

theorem node_configuration (a u v : ℝ) (ha : (companion u v).eval a = 0) :
    v = a * (u - a) := by
  simp [companion, eval_sub, eval_add, eval_mul, eval_pow] at ha
  nlinarith only [ha]

theorem node_stratum_exhaustive (a b c k u v pu pv : ℝ)
    (ha : (companion u v).eval a = 0) :
    companion u v ∣ potential a b c k - momentum u pu pv ^ 2 ↔
    v = a * (u - a) ∧ pu = -(u - a) * pv ∧
    (u - a = a ∨ pv ^ 2 = k * (c - (u - a)) * ((u - a) - b) ^ 2) := by
  have hv := node_configuration a u v ha
  constructor
  · intro h
    have hp := node_momentum_vanishes a b c k u v pu pv h ha
    refine ⟨hv, by linarith only [hp], ?_⟩
    have hr := (first_node_stratum a b c k (u-a) (-pv)).mp
    have hu : a + (u - a) = u := by ring
    have hm : -pv * (u - a) = pu := by linarith only [hp]
    rw [hu, ← hv, hm, neg_neg] at hr
    simpa using hr h
  · rintro ⟨_, hp, hr⟩
    have hu : a + (u - a) = u := by ring
    have hm : -pv * (u - a) = pu := by linarith only [hp]
    have he := (first_node_stratum a b c k (u-a) (-pv)).mpr
    rw [hu, ← hv, hm, neg_neg] at he
    exact he (by simpa using hr)

theorem normalization_coefficients (c u v z0 z1 : ℝ)
    (h0 : z0 ^ 2 - z1 ^ 2 * v = c) (h1 : 2 * z0 * z1 + z1 ^ 2 * u = -1) :
    let s := 2 * z0 + z1 * u
    let r := z0 ^ 2 + z0 * z1 * u + z1 ^ 2 * v
    s ≠ 0 ∧ s * z1 = -1 ∧ s * z0 = c + r ∧
      u = 2 * c + 2 * r - s ^ 2 ∧ v = (c + r) ^ 2 - c * s ^ 2 := by
  dsimp only
  let s := 2 * z0 + z1 * u
  let r := z0 ^ 2 + z0 * z1 * u + z1 ^ 2 * v
  change s ≠ 0 ∧ s * z1 = -1 ∧ s * z0 = c + r ∧
    u = 2 * c + 2 * r - s ^ 2 ∧ v = (c + r) ^ 2 - c * s ^ 2
  have hs1 : s * z1 = -1 := by
    dsimp [s]
    linear_combination h1
  have hs : s ≠ 0 := by
    intro hx
    rw [hx, zero_mul] at hs1
    norm_num at hs1
  have hs0 : s * z0 = c + r := by
    dsimp [s, r]
    linear_combination h0
  have hs2 : s ^ 2 = 2 * (s * z0) + (s * z1) * u := by
    dsimp [s]
    ring
  have hv : (c + r) ^ 2 - c * s ^ 2 = v := calc
    _ = s ^ 2 * (z0 ^ 2 - c) := by rw [← hs0]; ring
    _ = (s * z1) ^ 2 * v := by
      have hz : z0 ^ 2 - c = z1 ^ 2 * v := by linarith only [h0]
      rw [hz]
      ring
    _ = v := by rw [hs1]; ring
  exact ⟨hs, hs1, hs0, by linarith only [hs2, hs0, congrArg (· * u) hs1], hv.symm⟩

end BenentiChecks
