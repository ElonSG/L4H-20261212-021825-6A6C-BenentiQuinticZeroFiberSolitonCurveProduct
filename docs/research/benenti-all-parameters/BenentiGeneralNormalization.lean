import BenentiChecks
import BenentiGeneralOverlap
import BenentiGeneralAlgebra

namespace BenentiGeneralNormalization

open Polynomial BenentiChecks

variable {p q : ℝ}

abbrev N (p q : ℝ) := {z : ℝ × ℝ × ℝ // z.1 * z.2.2 = (z.2.1 + p) * (z.2.1 + q)}

abbrev F (p q : ℝ) := {z : (ℝ × ℝ) × (ℝ × ℝ) // companion z.1.1 z.1.2 ∣
  potential (-p) (-q) 0 1 - momentum z.1.1 z.2.1 z.2.2 ^ 2}

noncomputable def coordU (z : N p q) : ℝ := 2 * z.val.2.1 - z.val.1 ^ 2
noncomputable def coordV (z : N p q) : ℝ := z.val.2.1 ^ 2
noncomputable def coordA (z : N p q) : ℝ := z.val.2.1 * z.val.2.2 - z.val.1 * z.val.2.1 ^ 2
noncomputable def coordB (z : N p q) : ℝ := -z.val.2.2 + z.val.1 * (3 * z.val.2.1 + (p + q) - z.val.1 ^ 2)

noncomputable def phase (z : N p q) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((coordU z, coordV z), (coordA z + coordU z * coordB z, -coordB z))

theorem momentum_coord (z : N p q) :
    momentum (coordU z) (coordA z + coordU z * coordB z) (-coordB z) =
      C (coordA z) + C (coordB z) * X := by
  simp only [momentum, map_add, map_mul, map_neg]
  ring

noncomputable def rootFactors (p q : ℝ) : Polynomial ℝ := (X + C p) * (X + C q)

theorem potential_eq (p q : ℝ) : potential (-p) (-q) 0 1 = -X * (rootFactors p q) ^ 2 := by
  simp [potential, rootFactors, map_neg]
  ring

theorem squared_linear_relation (s r : ℝ) :
    (C r - (X : Polynomial ℝ)) ^ 2 + C (s ^ 2) * X = companion (2 * r - s ^ 2) (r ^ 2) := by
  simp only [companion, map_sub, map_mul, map_ofNat, map_pow]
  ring

theorem remainder_identity (z : N p q) :
    rootFactors p q * (C z.val.2.1 - X) - C z.val.1 * (C (coordA z) + C (coordB z) * X) =
      companion (coordU z) (coordV z) * (-X + C (z.val.1 ^ 2 - z.val.2.1 - (p + q))) := by
  exact BenentiGeneralAlgebra.remainder_identity p q z.val.1 z.val.2.1 z.val.2.2 z.2

private theorem phase_mem_of_s_zero (z : N p q) (hz : z.val.1 = 0) : phase z ∈
    {x : (ℝ × ℝ) × (ℝ × ℝ) | companion x.1.1 x.1.2 ∣
      potential (-p) (-q) 0 1 - momentum x.1.1 x.2.1 x.2.2 ^ 2} := by
  rcases z with ⟨⟨s, r, w⟩, hn⟩
  change s = 0 at hz
  subst s
  change (0 : ℝ) * w = (r + p) * (r + q) at hn
  have hz : (r + p) * (r + q) = 0 := by simpa using hn.symm
  have hr : r = -p ∨ r = -q := (mul_eq_zero.mp hz).imp
    (fun h => by linarith only [h]) (fun h => by linarith only [h])
  change companion (coordU _) (coordV _) ∣
    potential (-p) (-q) 0 1 - momentum (coordU _) (coordA _ + coordU _ * coordB _) (-coordB _) ^ 2
  rw [momentum_coord]
  have hu : coordU (⟨(0,r,w),hn⟩ : N p q) = r + r := by simp [coordU]; ring
  have hv : coordV (⟨(0,r,w),hn⟩ : N p q) = r * r := by simp [coordV, pow_two]
  have ha : coordA (⟨(0,r,w),hn⟩ : N p q) = r * w := by simp [coordA]
  have hb : coordB (⟨(0,r,w),hn⟩ : N p q) = -w := by simp [coordB]
  rw [hu, hv, companion_pair, ← pow_two, ha, hb]
  have hm : C (r * w) + C (-w) * X = C (-w) * (X - C r) := by
    simp only [map_mul, map_neg]
    ring
  rw [hm, mul_pow]
  apply dvd_sub
  · rcases hr with rfl | rfl <;> unfold potential
    · refine ⟨C 1 * (C 0 - X) * (X - C (-q)) ^ 2, ?_⟩
      ring
    · refine ⟨C 1 * (C 0 - X) * (X - C (-p)) ^ 2, ?_⟩
      ring
  · exact dvd_mul_left _ _

theorem phase_mem (z : N p q) : phase z ∈
    {x : (ℝ × ℝ) × (ℝ × ℝ) | companion x.1.1 x.1.2 ∣
      potential (-p) (-q) 0 1 - momentum x.1.1 x.2.1 x.2.2 ^ 2} := by
  by_cases hs : z.val.1 = 0
  · exact phase_mem_of_s_zero z hs
  let Q := companion (coordU z) (coordV z)
  let m := C (coordA z) + C (coordB z) * X
  let scale : Polynomial ℝ := C z.val.1
  let linear : Polynomial ℝ := C z.val.2.1 - X
  have hrem : Q ∣ rootFactors p q * linear - scale * m :=
    ⟨_, remainder_identity z⟩
  have hsq : Q ∣ (rootFactors p q * linear) ^ 2 - (scale * m) ^ 2 := by
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right hrem _
  have hlin : linear ^ 2 + scale ^ 2 * X = Q := by
    simpa [linear, scale, Q, coordU, coordV] using squared_linear_relation z.val.1 z.val.2.1
  change Q ∣ potential (-p) (-q) 0 1 -
    momentum (coordU z) (coordA z + coordU z * coordB z) (-coordB z) ^ 2
  rw [momentum_coord]
  change Q ∣ potential (-p) (-q) 0 1 - m ^ 2
  have hscaled : Q ∣ scale ^ 2 * (potential (-p) (-q) 0 1 - m ^ 2) := by
    have hrew : scale ^ 2 * (potential (-p) (-q) 0 1 - m ^ 2) =
        ((rootFactors p q * linear) ^ 2 - (scale * m) ^ 2) - (rootFactors p q) ^ 2 * Q := by
      rw [potential_eq, ← hlin]
      ring
    rw [hrew]
    exact dvd_sub hsq (dvd_mul_left _ _)
  have hinv : C (z.val.1⁻¹ ^ 2) * (scale ^ 2 * (potential (-p) (-q) 0 1 - m ^ 2)) =
      potential (-p) (-q) 0 1 - m ^ 2 := by
    rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hs]
    simp
  rw [← hinv]
  exact dvd_mul_of_dvd_right hscaled _

noncomputable def map (z : N p q) : F p q := ⟨phase z, phase_mem z⟩

noncomputable def left {p q : ℝ} : Set (N p q) := {z | 0 ≤ z.val.1 + z.val.2.2}
noncomputable def right {p q : ℝ} : Set (N p q) := {z | z.val.1 + z.val.2.2 ≤ 0}
noncomputable def core {p q : ℝ} : Set (N p q) :=
  let M := p + q + 1
  {z | |z.val.1| ≤ M ^ 2 + M ∧ |z.val.2.1| ≤ M ^ 3 ∧ |z.val.2.2| ≤ M ^ 3 + M ^ 2}

theorem opposite_lift_core {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : N p q) (hx : x ∈ left) (y : N p q) (hy : y ∈ right) (hmap : map x = map y) :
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
  exact Or.inl (BenentiGeneralOverlap.bounded_opposite_lifts hp hq x.2 y.2 hu hv hA hB hx hy)

end BenentiGeneralNormalization
