import BenentiChecks
import BenentiSignOverlap

namespace BenentiNormalization

open Polynomial BenentiChecks

abbrev N := {z : ℝ × ℝ × ℝ // z.1 * z.2.2 = (z.2.1 + 4) * (z.2.1 + 1)}

abbrev F := {z : (ℝ × ℝ) × (ℝ × ℝ) // companion z.1.1 z.1.2 ∣
  potential (-4) (-1) 0 1 - momentum z.1.1 z.2.1 z.2.2 ^ 2}

noncomputable def coordU (z : N) : ℝ := 2 * z.val.2.1 - z.val.1 ^ 2
noncomputable def coordV (z : N) : ℝ := z.val.2.1 ^ 2
noncomputable def coordA (z : N) : ℝ := z.val.2.1 * z.val.2.2 - z.val.1 * z.val.2.1 ^ 2
noncomputable def coordB (z : N) : ℝ := -z.val.2.2 + z.val.1 * (3 * z.val.2.1 + 5 - z.val.1 ^ 2)

noncomputable def phase (z : N) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((coordU z, coordV z), (coordA z + coordU z * coordB z, -coordB z))

theorem momentum_coord (z : N) :
    momentum (coordU z) (coordA z + coordU z * coordB z) (-coordB z) =
      C (coordA z) + C (coordB z) * X := by
  simp only [momentum, map_add, map_mul, map_neg]
  ring

noncomputable def rootFactors : Polynomial ℝ := (X + C 4) * (X + C 1)

theorem potential_eq : potential (-4) (-1) 0 1 = -X * rootFactors ^ 2 := by
  simp [potential, rootFactors, map_neg]
  ring

theorem squared_linear_relation (s r : ℝ) :
    (C r - (X : Polynomial ℝ)) ^ 2 + C (s ^ 2) * X = companion (2 * r - s ^ 2) (r ^ 2) := by
  simp only [companion, map_sub, map_mul, map_ofNat, map_pow]
  ring

theorem remainder_identity (z : N) :
    rootFactors * (C z.val.2.1 - X) - C z.val.1 * (C (coordA z) + C (coordB z) * X) =
      companion (coordU z) (coordV z) * (-X + C (z.val.1 ^ 2 - z.val.2.1 - 5)) := by
  rcases z with ⟨⟨s, r, w⟩, hn⟩
  apply Polynomial.funext
  intro t
  simp [rootFactors, coordA, coordB, coordU, coordV, companion, eval_sub, eval_add, eval_mul,
    eval_pow, eval_neg]
  change s * w = (r + 4) * (r + 1) at hn
  linear_combination (t - r) * hn

private theorem phase_mem_of_s_zero (z : N) (hz : z.val.1 = 0) : phase z ∈
    {x : (ℝ × ℝ) × (ℝ × ℝ) | companion x.1.1 x.1.2 ∣
      potential (-4) (-1) 0 1 - momentum x.1.1 x.2.1 x.2.2 ^ 2} := by
  rcases z with ⟨⟨s, r, w⟩, hn⟩
  change s = 0 at hz
  subst s
  change (0 : ℝ) * w = (r + 4) * (r + 1) at hn
  have hz : (r + 4) * (r + 1) = 0 := by simpa using hn.symm
  have hr : r = -4 ∨ r = -1 := (mul_eq_zero.mp hz).imp
    (fun h => by linarith only [h]) (fun h => by linarith only [h])
  change companion (coordU _) (coordV _) ∣
    potential (-4) (-1) 0 1 - momentum (coordU _) (coordA _ + coordU _ * coordB _) (-coordB _) ^ 2
  rw [momentum_coord]
  have hu : coordU (⟨(0,r,w),hn⟩ : N) = r + r := by simp [coordU]; ring
  have hv : coordV (⟨(0,r,w),hn⟩ : N) = r * r := by simp [coordV, pow_two]
  have ha : coordA (⟨(0,r,w),hn⟩ : N) = r * w := by simp [coordA]
  have hb : coordB (⟨(0,r,w),hn⟩ : N) = -w := by simp [coordB]
  rw [hu, hv, companion_pair, ← pow_two, ha, hb]
  have hm : C (r * w) + C (-w) * X = C (-w) * (X - C r) := by
    simp only [map_mul, map_neg]
    ring
  rw [hm, mul_pow]
  apply dvd_sub
  · rcases hr with rfl | rfl <;> unfold potential
    · refine ⟨C 1 * (C 0 - X) * (X - C (-1)) ^ 2, ?_⟩
      ring
    · refine ⟨C 1 * (C 0 - X) * (X - C (-4)) ^ 2, ?_⟩
      ring
  · exact dvd_mul_left _ _

theorem phase_mem (z : N) : phase z ∈
    {x : (ℝ × ℝ) × (ℝ × ℝ) | companion x.1.1 x.1.2 ∣
      potential (-4) (-1) 0 1 - momentum x.1.1 x.2.1 x.2.2 ^ 2} := by
  by_cases hs : z.val.1 = 0
  · exact phase_mem_of_s_zero z hs
  let q := companion (coordU z) (coordV z)
  let m := C (coordA z) + C (coordB z) * X
  let scale : Polynomial ℝ := C z.val.1
  let linear : Polynomial ℝ := C z.val.2.1 - X
  have hrem : q ∣ rootFactors * linear - scale * m :=
    ⟨_, remainder_identity z⟩
  have hsq : q ∣ (rootFactors * linear) ^ 2 - (scale * m) ^ 2 := by
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right hrem _
  have hlin : linear ^ 2 + scale ^ 2 * X = q := by
    simpa [linear, scale, q, coordU, coordV] using squared_linear_relation z.val.1 z.val.2.1
  change q ∣ potential (-4) (-1) 0 1 -
    momentum (coordU z) (coordA z + coordU z * coordB z) (-coordB z) ^ 2
  rw [momentum_coord]
  change q ∣ potential (-4) (-1) 0 1 - m ^ 2
  have hscaled : q ∣ scale ^ 2 * (potential (-4) (-1) 0 1 - m ^ 2) := by
    have hrew : scale ^ 2 * (potential (-4) (-1) 0 1 - m ^ 2) =
        ((rootFactors * linear) ^ 2 - (scale * m) ^ 2) - rootFactors ^ 2 * q := by
      rw [potential_eq, ← hlin]
      ring
    rw [hrew]
    exact dvd_sub hsq (dvd_mul_left _ _)
  have hinv : C (z.val.1⁻¹ ^ 2) * (scale ^ 2 * (potential (-4) (-1) 0 1 - m ^ 2)) =
      potential (-4) (-1) 0 1 - m ^ 2 := by
    rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hs]
    simp
  rw [← hinv]
  exact dvd_mul_of_dvd_right hscaled _

noncomputable def map (z : N) : F := ⟨phase z, phase_mem z⟩

noncomputable def left : Set N := {z | 0 ≤ z.val.1 + z.val.2.2}
noncomputable def right : Set N := {z | z.val.1 + z.val.2.2 ≤ 0}
noncomputable def core : Set N := {z | |z.val.1| ≤ 30 ∧ |z.val.2.1| ≤ 30 ∧ |z.val.2.2| ≤ 30}

theorem opposite_lift_core (x : N) (hx : x ∈ left) (y : N) (hy : y ∈ right) (hmap : map x = map y) :
    x ∈ core ∨ y ∈ core := by
  have hphase : phase x = phase y := congrArg Subtype.val hmap
  have hu : coordU x = coordU y := congrArg (fun z => z.1.1) hphase
  have hv : coordV x = coordV y := congrArg (fun z => z.1.2) hphase
  have hB : coordB x = coordB y := neg_injective (congrArg (fun z => z.2.2) hphase)
  have hA : coordA x = coordA y := by
    have h := congrArg (fun z => z.2.1) hphase
    change coordA x + coordU x * coordB x = coordA y + coordU y * coordB y at h
    rw [hu, hB] at h
    exact add_right_cancel h
  exact Or.inl (BenentiSignOverlap.bounded_opposite_lifts x.2 y.2 hu hv hA hB hx hy)

end BenentiNormalization
