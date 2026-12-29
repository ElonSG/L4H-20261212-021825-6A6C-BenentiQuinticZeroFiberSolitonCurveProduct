import Mathlib

namespace BenentiSignOverlap

private theorem square_eq_one_or_four (d : ℝ) (hd : d ^ 2 * (5 - d ^ 2) = 4) :
    d ^ 2 = 1 ∨ d ^ 2 = 4 := by
  have hz : (d ^ 2 - 1) * (d ^ 2 - 4) = 0 := by nlinarith only [hd]
  exact (mul_eq_zero.mp hz).imp (fun h => by linarith only [h]) (fun h => by linarith only [h])

private theorem small_same {s r w : ℝ} (hn : s * w = (r + 4) * (r + 1))
    (hz : s + w = 0) : |s| ≤ 30 ∧ |r| ≤ 30 ∧ |w| ≤ 30 := by
  have hw : w = -s := by linarith only [hz]
  have hid : s ^ 2 + (r + 5 / 2) ^ 2 = 9 / 4 := by rw [hw] at hn; nlinarith only [hn]
  have hs : |s| ≤ 3 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith only [hid, sq_nonneg (r + 5 / 2)]
  have hr : |r| ≤ 4 := by
    rw [abs_le]
    constructor <;> nlinarith only [hid, sq_nonneg s]
  exact ⟨by linarith only [hs], by linarith only [hr], by rw [hw, abs_neg]; linarith only [hs]⟩

private theorem small_same_r {s r w s' w' : ℝ}
    (hn : s * w = (r + 4) * (r + 1)) (hn' : s' * w' = (r + 4) * (r + 1))
    (hu : s ^ 2 = s' ^ 2)
    (ha : r * w - s * r ^ 2 = r * w' - s' * r ^ 2)
    (hb : -w + s * (3 * r + 5 - s ^ 2) = -w' + s' * (3 * r + 5 - s' ^ 2))
    (hpos : 0 ≤ s + w) (hneg : s' + w' ≤ 0) :
    |s| ≤ 30 ∧ |r| ≤ 30 ∧ |w| ≤ 30 := by
  have hz : (s' - s) * (s' + s) = 0 := by nlinarith only [hu]
  rcases mul_eq_zero.mp hz with hsame | hopp
  · have hss : s' = s := by linarith only [hsame]
    subst s'
    have hww : w' = w := by linarith only [hb]
    subst w'
    exact small_same hn (le_antisymm hneg hpos)
  · have hss : s' = -s := by linarith only [hopp]
    subst s'
    by_cases hs : s = 0
    · subst s
      have hww : w' = w := by simpa using hb.symm
      subst w'
      exact small_same hn (by linarith only [hpos, hneg])
    · have hz : s * (w + w') = 0 := by nlinarith only [hn, hn']
      have hww : w' = -w := by
        rcases mul_eq_zero.mp hz with hzero | hsum
        · exact (hs hzero).elim
        · linarith only [hsum]
      subst w'
      have hwa : r * (w - s * r) = 0 := by nlinarith only [ha]
      have hwb : w = s * (3 * r + 5 - s ^ 2) := by nlinarith only [hb]
      rcases mul_eq_zero.mp hwa with hr | hw
      · subst r
        have hh : s ^ 2 * (5 - s ^ 2) = 4 := by rw [hwb] at hn; nlinarith only [hn]
        have hcases := square_eq_one_or_four s hh
        have hsbound : |s| ≤ 2 := by
          rw [abs_le]
          rcases hcases with h | h <;> constructor <;> nlinarith only [h]
        have hweq : w = 4 * s ∨ w = s := hcases.imp
          (fun h => by rw [h] at hwb; linarith only [hwb])
          (fun h => by rw [h] at hwb; linarith only [hwb])
        have hwbound : |w| ≤ 8 := by
          rcases hweq with rfl | rfl
          · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
            linarith only [hsbound]
          · linarith only [hsbound]
        exact ⟨by linarith only [hsbound], by norm_num, by linarith only [hwbound]⟩
      · have hw' : w = s * r := by linarith only [hw]
        have hz : s * (s ^ 2 - 2 * r - 5) = 0 := by nlinarith only [hw', hwb]
        have hsq : s ^ 2 = 2 * r + 5 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact (hs h).elim
          · linarith only [h]
        have hr2 : r ^ 2 = 4 := by
          rw [hw'] at hn
          have heq : s * (s * r) = (2 * r + 5) * r := by rw [← hsq]; ring
          nlinarith only [heq, hn]
        have hrbound : |r| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith only [hr2]
        have hsbound : |s| ≤ 3 := by
          have hrle := (abs_le.mp hrbound).2
          rw [abs_le]
          constructor <;> nlinarith only [hrle, hsq]
        have hwbound : |w| ≤ 6 := by
          rw [hw', abs_mul]
          calc
            |s| * |r| ≤ 3 * 2 := mul_le_mul hsbound hrbound (abs_nonneg r) (by norm_num)
            _ = 6 := by norm_num
        exact ⟨by linarith only [hsbound], by linarith only [hrbound], by linarith only [hwbound]⟩

private theorem small_opposite_r {s r w s' w' : ℝ}
    (hn : s * w = (r + 4) * (r + 1)) (hr : r ≠ 0)
    (hu : 2 * r - s ^ 2 = 2 * (-r) - s' ^ 2)
    (ha : r * w - s * r ^ 2 = -r * w' - s' * (-r) ^ 2)
    (hb : -w + s * (3 * r + 5 - s ^ 2) = -w' + s' * (3 * (-r) + 5 - s' ^ 2))
    (hpos : 0 ≤ s + w) (hneg : s' + w' ≤ 0) :
    |s| ≤ 30 ∧ |r| ≤ 30 ∧ |w| ≤ 30 := by
  let d := (s - s') / 2
  let z := (s + s') / 2
  have hs : s = z + d := by dsimp [z, d]; ring
  have hs' : s' = z - d := by dsimp [z, d]; ring
  have hrd : r = d * z := by dsimp [z, d]; nlinarith only [hu]
  have hz : r * (w + w' - (s - s') * r) = 0 := by nlinarith only [ha]
  have hsum : w + w' = 2 * d ^ 2 * z := by
    rcases mul_eq_zero.mp hz with hr0 | h0
    · exact (hr hr0).elim
    · rw [hs, hs', hrd] at h0
      nlinarith only [h0]
  have hdiff : w - w' = 2 * d * (5 - d ^ 2) := by
    rw [hs, hs', hrd] at hb
    nlinarith only [hb]
  have hw : w = d ^ 2 * z + d * (5 - d ^ 2) := by linarith only [hsum, hdiff]
  have hw' : w' = d ^ 2 * z - d * (5 - d ^ 2) := by linarith only [hsum, hdiff]
  have hsquare : d ^ 2 * (5 - d ^ 2) = 4 := by
    rw [hs, hw, hrd] at hn
    nlinarith only [hn]
  have hd := square_eq_one_or_four d hsquare
  have hplus : 0 ≤ (1 + d ^ 2) * z + d * (6 - d ^ 2) := by
    rw [hs, hw] at hpos
    nlinarith only [hpos]
  have hminus : (1 + d ^ 2) * z - d * (6 - d ^ 2) ≤ 0 := by
    rw [hs', hw'] at hneg
    nlinarith only [hneg]
  have hdb : |d| ≤ 2 := by
    rw [abs_le]
    rcases hd with h | h <;> constructor <;> nlinarith only [h]
  have hzb : |z| ≤ 5 := by
    rw [abs_le]
    have hdb' := abs_le.mp hdb
    rcases hd with h | h <;> rw [h] at hplus hminus <;>
      constructor <;> linarith only [hplus, hminus, hdb'.1, hdb'.2]
  have hsb : |s| ≤ 7 := by
    rw [hs]
    have h := abs_add_le z d
    linarith only [h, hzb, hdb]
  have hrb : |r| ≤ 10 := by
    rw [hrd, abs_mul]
    calc
      |d| * |z| ≤ 2 * 5 := mul_le_mul hdb hzb (abs_nonneg z) (by norm_num)
      _ = 10 := by norm_num
  have hwb : |w| ≤ 28 := by
    rw [hw]
    have h := abs_add_le (d ^ 2 * z) (d * (5 - d ^ 2))
    rw [abs_mul, abs_mul (a := d), abs_of_nonneg (sq_nonneg d)] at h
    rcases hd with hd | hd <;> rw [hd] at h ⊢ <;> norm_num at h ⊢ <;>
      linarith only [h, hzb, hdb]
  exact ⟨by linarith only [hsb], by linarith only [hrb], by linarith only [hwb]⟩

/-- Equal projected phase points can have opposite lift signs only in a bounded box. -/
theorem bounded_opposite_lifts {s r w s' r' w' : ℝ}
    (hn : s * w = (r + 4) * (r + 1)) (hn' : s' * w' = (r' + 4) * (r' + 1))
    (hu : 2 * r - s ^ 2 = 2 * r' - s' ^ 2) (hv : r ^ 2 = r' ^ 2)
    (ha : r * w - s * r ^ 2 = r' * w' - s' * r' ^ 2)
    (hb : -w + s * (3 * r + 5 - s ^ 2) = -w' + s' * (3 * r' + 5 - s' ^ 2))
    (hpos : 0 ≤ s + w) (hneg : s' + w' ≤ 0) :
    |s| ≤ 30 ∧ |r| ≤ 30 ∧ |w| ≤ 30 := by
  have hz : (r' - r) * (r' + r) = 0 := by nlinarith only [hv]
  by_cases heq : r' = r
  · subst r'
    exact small_same_r hn hn' (by linarith only [hu]) ha hb hpos hneg
  · have hopp : r' = -r := by
      rcases mul_eq_zero.mp hz with h | h
      · exact (heq (by linarith only [h])).elim
      · linarith only [h]
    subst r'
    have hr : r ≠ 0 := by
      intro h
      exact heq (by simp only [h, neg_zero])
    exact small_opposite_r hn hr hu ha hb hpos hneg

end BenentiSignOverlap
