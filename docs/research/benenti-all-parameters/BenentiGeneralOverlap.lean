import Mathlib

namespace BenentiGeneralOverlap

private theorem square_roots {x p q : ℝ}
    (h : x ^ 2 * (p + q - x ^ 2) = p * q) : x ^ 2 = p ∨ x ^ 2 = q := by
  have hz : (x ^ 2 - p) * (x ^ 2 - q) = 0 := by nlinarith only [h]
  exact (mul_eq_zero.mp hz).imp (fun h => by linarith only [h]) (fun h => by linarith only [h])

private theorem same_lift_bound {p q s r w : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hn : s * w = (r + p) * (r + q)) (hz : s + w = 0) :
    |s| ≤ p + q + 1 ∧ |r| ≤ p + q + 1 ∧ |w| ≤ (p + q + 1) ^ 2 := by
  have hw : w = -s := by linarith only [hz]
  have hsq : s ^ 2 + (r + (p + q) / 2) ^ 2 = (p - q) ^ 2 / 4 := by
    rw [hw] at hn
    nlinarith only [hn]
  have hpq : 0 ≤ p * q := mul_nonneg hp.le hq.le
  have hs : |s| ≤ (p + q) / 2 := abs_le_of_sq_le_sq
    (by nlinarith only [hsq, hpq, sq_nonneg (r + (p + q) / 2)])
    (by linarith only [hp, hq])
  have hr : |r + (p + q) / 2| ≤ (p + q) / 2 := abs_le_of_sq_le_sq
    (by nlinarith only [hsq, hpq, sq_nonneg s])
    (by linarith only [hp, hq])
  have hr' := abs_le.mp hr
  refine ⟨by linarith only [hs, hp, hq], abs_le.mpr ?_, ?_⟩
  · constructor <;> linarith only [hr'.1, hr'.2, hp, hq]
  · rw [hw, abs_neg]
    nlinarith only [hs, hp, hq, sq_nonneg (p + q)]

private theorem equal_r_bound {p q s r w s' w' : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hn : s * w = (r + p) * (r + q)) (hn' : s' * w' = (r + p) * (r + q))
    (hu : s ^ 2 = s' ^ 2)
    (ha : r * w - s * r ^ 2 = r * w' - s' * r ^ 2)
    (hb : -w + s * (3 * r + (p + q) - s ^ 2) = -w' + s' * (3 * r + (p + q) - s' ^ 2))
    (hpos : 0 ≤ s + w) (hneg : s' + w' ≤ 0) :
    |s| ≤ p + q + 1 ∧ |r| ≤ p + q + 1 ∧ |w| ≤ (p + q + 1) ^ 2 := by
  let M := p + q + 1
  have hM : 0 < M := by dsimp [M]; linarith only [hp, hq]
  change |s| ≤ M ∧ |r| ≤ M ∧ |w| ≤ M ^ 2
  by_cases hs : s' = s
  · subst s'
    have hww : w' = w := by linarith only [hb]
    subst w'
    exact same_lift_bound hp hq hn (le_antisymm hneg hpos)
  have hs' : s' = -s := by
    have hz : (s' - s) * (s' + s) = 0 := by nlinarith only [hu]
    have hh := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)
    linarith only [hh]
  subst s'
  have hsn : s ≠ 0 := by intro h; exact hs (by simp only [h, neg_zero])
  have hz : s * (w + w') = 0 := by nlinarith only [hn, hn']
  have hw' : w' = -w := by
    have hh := (mul_eq_zero.mp hz).resolve_left hsn
    linarith only [hh]
  subst w'
  have hwa : r * (w - s * r) = 0 := by nlinarith only [ha]
  have hwb : w = s * (3 * r + (p + q) - s ^ 2) := by nlinarith only [hb]
  rcases mul_eq_zero.mp hwa with hr | hw
  · subst r
    have hh : s ^ 2 * (p + q - s ^ 2) = p * q := by rw [hwb] at hn; nlinarith only [hn]
    have hcases := square_roots hh
    have hsq : s ^ 2 ≤ p + q := by rcases hcases with h | h <;> linarith only [h, hp, hq]
    have hsbound : |s| ≤ M := abs_le_of_sq_le_sq
      (by dsimp [M]; nlinarith only [hsq, hp, hq, sq_nonneg (p + q)]) hM.le
    have hcomp : |p + q - s ^ 2| ≤ M := by
      rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
      dsimp [M]
      linarith only [sq_nonneg s]
    refine ⟨hsbound, by simpa only [abs_zero] using hM.le, ?_⟩
    rw [hwb]
    simp only [mul_zero, zero_add, abs_mul, pow_two]
    simpa only [pow_two] using mul_le_mul hsbound hcomp (abs_nonneg _) hM.le
  · have hw' : w = s * r := by linarith only [hw]
    have hz : s * (s ^ 2 - 2 * r - (p + q)) = 0 := by nlinarith only [hw', hwb]
    have hsq : s ^ 2 = 2 * r + (p + q) := by
      have hh := (mul_eq_zero.mp hz).resolve_left hsn
      linarith only [hh]
    have hr2 : r ^ 2 = p * q := by
      rw [hw'] at hn
      have heq : s * (s * r) = (2 * r + (p + q)) * r := by rw [← hsq]; ring
      nlinarith only [heq, hn]
    have hhalf : |r| ≤ (p + q) / 2 := abs_le_of_sq_le_sq
      (by nlinarith only [hr2, sq_nonneg (p - q)]) (by linarith only [hp, hq])
    have hrbound : |r| ≤ M := by dsimp [M]; linarith only [hhalf, hp, hq]
    have hsbound : |s| ≤ M := abs_le_of_sq_le_sq
      (by
        dsimp [M]
        nlinarith only [hq, hp, hsq, (abs_le.mp hhalf).2, sq_nonneg (p + q)]) hM.le
    refine ⟨hsbound, hrbound, ?_⟩
    rw [hw', abs_mul, pow_two]
    exact mul_le_mul hsbound hrbound (abs_nonneg _) hM.le

private theorem opposite_r_bound {p q s r w s' w' : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hn : s * w = (r + p) * (r + q)) (hr : r ≠ 0)
    (hu : 2 * r - s ^ 2 = 2 * (-r) - s' ^ 2)
    (ha : r * w - s * r ^ 2 = -r * w' - s' * (-r) ^ 2)
    (hb : -w + s * (3 * r + (p + q) - s ^ 2) = -w' + s' * (3 * (-r) + (p + q) - s' ^ 2))
    (hpos : 0 ≤ s + w) (hneg : s' + w' ≤ 0) :
    let M := p + q + 1
    |s| ≤ M ^ 2 + M ∧ |r| ≤ M ^ 3 ∧ |w| ≤ M ^ 3 + M ^ 2 := by
  dsimp only
  let M := p + q + 1
  have hM : 0 < M := by dsimp [M]; linarith only [hp, hq]
  change |s| ≤ M ^ 2 + M ∧ |r| ≤ M ^ 3 ∧ |w| ≤ M ^ 3 + M ^ 2
  let d := (s - s') / 2
  let z := (s + s') / 2
  have hs : s = z + d := by dsimp [z, d]; ring
  have hs' : s' = z - d := by dsimp [z, d]; ring
  have hrd : r = d * z := by dsimp [z, d]; nlinarith only [hu]
  have hz : r * (w + w' - (s - s') * r) = 0 := by nlinarith only [ha]
  have hsum : w + w' = 2 * d ^ 2 * z := by
    have h0 := (mul_eq_zero.mp hz).resolve_left hr
    rw [hs, hs', hrd] at h0
    nlinarith only [h0]
  have hdiff : w - w' = 2 * d * (p + q - d ^ 2) := by
    rw [hs, hs', hrd] at hb
    nlinarith only [hb]
  have hw : w = d ^ 2 * z + d * (p + q - d ^ 2) := by linarith only [hsum, hdiff]
  have hw' : w' = d ^ 2 * z - d * (p + q - d ^ 2) := by linarith only [hsum, hdiff]
  have hsquare : d ^ 2 * (p + q - d ^ 2) = p * q := by
    rw [hs, hw, hrd] at hn
    nlinarith only [hn]
  have hd := square_roots hsquare
  have hdH : d ^ 2 ≤ p + q := by rcases hd with h | h <;> linarith only [h, hp, hq]
  have hdM : d ^ 2 ≤ M := by dsimp [M]; linarith only [hdH]
  have hdb : |d| ≤ M := abs_le_of_sq_le_sq
    (by dsimp [M]; nlinarith only [hdH, hp, hq, sq_nonneg (p + q)]) hM.le
  have hcoef : 0 ≤ M - d ^ 2 := sub_nonneg.mpr hdM
  have hfactor : (1 + d ^ 2) * z ≤ d * (M - d ^ 2) ∧
      -(d * (M - d ^ 2)) ≤ (1 + d ^ 2) * z := by
    rw [hs, hw] at hpos
    rw [hs', hw'] at hneg
    constructor <;> dsimp [M] <;> nlinarith only [hpos, hneg]
  have hbound : |(1 + d ^ 2) * z| ≤ d * (M - d ^ 2) := abs_le.mpr hfactor.symm
  have hzb : |z| ≤ M ^ 2 := calc
    _ = 1 * |z| := by rw [one_mul]
    _ ≤ (1 + d ^ 2) * |z| := mul_le_mul_of_nonneg_right
      (by linarith only [sq_nonneg d]) (abs_nonneg z)
    _ = |(1 + d ^ 2) * z| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + d ^ 2)]
    _ ≤ d * (M - d ^ 2) := hbound
    _ ≤ |d| * (M - d ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hcoef
    _ ≤ M * M := mul_le_mul hdb (by linarith only [sq_nonneg d]) hcoef hM.le
    _ = M ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    exact (abs_add_le _ _).trans (add_le_add hzb hdb)
  · rw [hrd, abs_mul]
    calc
      _ ≤ M * M ^ 2 := mul_le_mul hdb hzb (abs_nonneg _) hM.le
      _ = M ^ 3 := by ring
  · rw [hw]
    have h := abs_add_le (d ^ 2 * z) (d * (p + q - d ^ 2))
    rw [abs_mul, abs_mul (a := d), abs_of_nonneg (sq_nonneg d),
      abs_of_nonneg (sub_nonneg.mpr hdH)] at h
    apply h.trans
    calc
      _ ≤ M * M ^ 2 + M * M := add_le_add
        (mul_le_mul hdM hzb (abs_nonneg _) hM.le)
        (mul_le_mul hdb (by dsimp [M]; linarith only [sq_nonneg d])
          (sub_nonneg.mpr hdH) hM.le)
      _ = M ^ 3 + M ^ 2 := by ring

/-- The box for the overlap of the two closed half-images depends only on the sum of the
squared root parameters. The first lift lies in that box whenever both images agree. -/
theorem bounded_opposite_lifts {p q s r w s' r' w' : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hn : s * w = (r + p) * (r + q)) (hn' : s' * w' = (r' + p) * (r' + q))
    (hu : 2 * r - s ^ 2 = 2 * r' - s' ^ 2) (hv : r ^ 2 = r' ^ 2)
    (ha : r * w - s * r ^ 2 = r' * w' - s' * r' ^ 2)
    (hb : -w + s * (3 * r + (p + q) - s ^ 2) = -w' + s' * (3 * r' + (p + q) - s' ^ 2))
    (hpos : 0 ≤ s + w) (hneg : s' + w' ≤ 0) :
    let M := p + q + 1
    |s| ≤ M ^ 2 + M ∧ |r| ≤ M ^ 3 ∧ |w| ≤ M ^ 3 + M ^ 2 := by
  have hz : (r' - r) * (r' + r) = 0 := by nlinarith only [hv]
  by_cases heq : r' = r
  · subst r'
    obtain ⟨hs, hr, hw⟩ := equal_r_bound hp hq hn hn' (by linarith only [hu]) ha hb hpos hneg
    have hM : (1 : ℝ) ≤ p + q + 1 := by linarith only [hp, hq]
    have hM3 : (p + q + 1) ≤ (p + q + 1) ^ 3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hM (show 1 ≤ 3 by decide))
    exact ⟨hs.trans (by linarith only [sq_nonneg (p + q + 1)]),
      hr.trans hM3, hw.trans (by
        have hM3' : 0 ≤ (p + q + 1) ^ 3 := by positivity
        linarith only [hM3'])⟩
  · have hopp : r' = -r := by
      have h := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr heq)
      linarith only [h]
    subst r'
    have hr : r ≠ 0 := by intro h; exact heq (by simp only [h, neg_zero])
    exact opposite_r_bound hp hq hn hr hu ha hb hpos hneg

end BenentiGeneralOverlap
