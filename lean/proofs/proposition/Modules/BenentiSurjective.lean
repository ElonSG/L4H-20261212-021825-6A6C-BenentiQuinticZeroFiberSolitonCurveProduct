import BenentiInverse
import BenentiNormalization

namespace BenentiNormalization

open Polynomial BenentiChecks

private theorem momentum_affine (u pu pv : ℝ) :
    momentum u pu pv = C (pu + u * pv) + C (-pv) * X := by
  simp only [momentum, map_add, map_mul, map_neg]
  ring

private theorem affine_phase_unique (u v : ℝ) (pu pv pu' pv' : ℝ)
    (h : AdjoinRoot.mk (companion u v) (momentum u pu pv) =
      AdjoinRoot.mk (companion u v) (momentum u pu' pv')) : pu = pu' ∧ pv = pv' := by
  rw [momentum_affine, momentum_affine] at h
  have ⟨hA,hB⟩ := BenentiInverse.mk_linear_inj _ _ _ _ _ _ h
  have hp : pv = pv' := neg_injective hB
  exact ⟨by rwa [hp, add_left_inj] at hA, hp⟩

private theorem phase_by_root_coordinates (u v pu pv z0 z1 : ℝ)
    (h0 : z0 ^ 2 - z1 ^ 2 * v = 0) (h1 : 2*z0*z1 + z1^2*u = -1)
    (hZ : AdjoinRoot.mk (companion u v) (BenentiInverse.rootFactors * (C z0 + C z1 * X)) =
      AdjoinRoot.mk (companion u v) (momentum u pu pv)) :
    ∃ z : N, phase z = ((u,v),(pu,pv)) := by
  obtain ⟨hs, hs1, hs0, hu, hv⟩ := normalization_coefficients 0 u v z0 z1 h0 h1
  let s := 2 * z0 + z1 * u
  let r := z0 ^ 2 + z0 * z1 * u + z1 ^ 2 * v
  have hs0' : s * z0 = r := by simpa [s,r] using hs0
  have hu' : u = 2 * r - s ^ 2 := by simpa [s,r] using hu
  have hv' : v = r ^ 2 := by simpa [s,r] using hv
  let w := (r+4)*(r+1)/s
  let z : N := ⟨(s,r,w), by
    change s * ((r+4)*(r+1)/s) = (r+4)*(r+1)
    rw [mul_comm s, div_mul_cancel₀ _ hs]⟩
  have hU : coordU z = u := hu'.symm
  have hV : coordV z = v := hv'.symm
  let k := AdjoinRoot.mk (companion u v)
  have hc : C s * (C z0 + C z1 * X) = C r - X := by
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, hs0', hs1, map_neg, map_one]
    ring
  have hrem := remainder_identity z
  have hrem' : rootFactors * (C r - X) - C s * (C (coordA z) + C (coordB z) * X) =
      companion u v * (-X + C (s ^ 2 - r - 5)) := by
    simpa only [hU,hV] using hrem
  have hfactors : rootFactors = BenentiInverse.rootFactors := by
    simp [rootFactors, BenentiInverse.rootFactors, map_neg]
  have hscaled : k (C s * momentum u pu pv) =
      k (C s * (C (coordA z) + C (coordB z) * X)) := by
    have he := congrArg k hrem'
    rw [map_sub, map_mul k (companion u v), AdjoinRoot.mk_self, zero_mul, sub_eq_zero] at he
    rw [← hc, hfactors, ← mul_left_comm (C s), map_mul, hZ] at he
    exact he
  have hem : k (momentum u pu pv) = k (C (coordA z) + C (coordB z) * X) := by
    rw [map_mul, map_mul] at hscaled
    have hunit : k (C s⁻¹) * k (C s) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hs, map_one, map_one]
    have hmul := congrArg (fun a => k (C s⁻¹) * a) hscaled
    simpa only [← mul_assoc, hunit, one_mul] using hmul
  have hmatch := momentum_coord z
  rw [hU] at hmatch
  rw [← hmatch] at hem
  have ⟨hp,hq⟩ := affine_phase_unique u v _ _ _ _ hem
  refine ⟨z, ?_⟩
  simp only [phase, hU, hV, ← hp, ← hq]


private theorem phase_at_double_node (j w : ℝ) (hj : j = -4 ∨ j = -1) :
    ∃ z : N, phase z = ((j+j,j*j),(-j*w,w)) := by
  have hz : (0:ℝ) * w = (j+4)*(j+1) := by rcases hj with rfl | rfl <;> norm_num
  refine ⟨⟨(0,j,w),hz⟩, ?_⟩
  simp [phase, coordU, coordV, coordA, coordB, pow_two]
  constructor <;> ring

private theorem phase_at_simple_node (d j' x l : ℝ)
    (hj' : (d = 1 ∧ j' = -4) ∨ (d = 2 ∧ j' = -1))
    (hx : l ^ 2 = -x * (x - j') ^ 2) (hx0 : x ≤ 0) :
    ∃ z : N, phase z = ((-d^2+x,-d^2*x),(l*x,-l)) := by
  have hex : ∃ t : ℝ, x = -t^2 ∧ l = t * (x-j') := by
    by_cases hj : x = j'
    · have hl : l = 0 := by rw [hj, sub_self] at hx; nlinarith only [hx]
      refine ⟨Real.sqrt (-x), ?_, ?_⟩
      · rw [Real.sq_sqrt (by linarith)]
        ring
      · rw [hl,hj,sub_self,mul_zero]
    · let t := l / (x - j')
      have ht : t * (x-j') = l := by dsimp [t]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
      have hsq : (t^2 + x) * (x-j')^2 = 0 := by
        have ht' := congrArg (· ^ 2) ht
        rw [mul_pow] at ht'
        linear_combination ht' + hx
      have ht0 : t^2 + x = 0 :=
        (mul_eq_zero.mp hsq).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hj))
      exact ⟨t, by linarith, ht.symm⟩
  obtain ⟨t,rfl,hl⟩ := hex
  let s := d + t
  let r := d*t
  let w := d*(r-j')
  have hs : s*w = (r+4)*(r+1) := by
    rcases hj' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> dsimp [s,r,w] <;> ring
  refine ⟨⟨(s,r,w),hs⟩, ?_⟩
  subst l
  change (((2*r-s^2,r^2),
    (r*w-s*r^2+(2*r-s^2)*(-w+s*(3*r+5-s^2)), -(-w+s*(3*r+5-s^2))))) = _
  rcases hj' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> dsimp [s,r,w] <;>
    simp only [Prod.mk.injEq] <;> constructor <;> constructor <;> ring

private theorem phase_at_node (d j' u v pu pv : ℝ)
    (hj' : (d = 1 ∧ j' = -4) ∨ (d = 2 ∧ j' = -1))
    (hn : (companion u v).eval (-d^2) = 0)
    (hm : companion u v ∣ potential (-4) (-1) 0 1 - momentum u pu pv ^ 2) :
    ∃ z : N, phase z = ((u,v),(pu,pv)) := by
  let j : ℝ := -d^2
  let x : ℝ := u-j
  have hd : d = 1 ∨ d = 2 := hj'.imp And.left And.left
  have hj : j = -4 ∨ j = -1 := by rcases hd with rfl | rfl <;> norm_num [j]
  have hh := (node_stratum_exhaustive j j' 0 1 u v pu pv hn).mp
  have hpot : potential j j' 0 1 = potential (-4) (-1) 0 1 := by
    rcases hj' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [j, potential]
    all_goals ring
  rw [hpot] at hh
  obtain ⟨hv,hp,hr⟩ := hh hm
  have hu : j + x = u := by dsimp [x]; ring
  change v = j * x at hv
  change pu = -x * pv at hp
  rcases hr with he | he
  · change x = j at he
    have ⟨z,hz⟩ := phase_at_double_node j pv hj
    have hu' : j+j = u := he ▸ hu
    have hv' : j*j = v := he ▸ hv.symm
    have hp' : -j*pv = pu := he ▸ hp.symm
    exact ⟨z, by simpa only [hu',hv',hp'] using hz⟩
  · change pv ^ 2 = 1 * (0-x) * (x-j')^2 at he
    have he' : (-pv)^2 = -x*(x-j')^2 := by linarith only [he]
    have hx0 : x ≤ 0 := by
      by_contra! hx
      have hjneg : j' < 0 := by rcases hj' with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
      have hsq : 0 < (x-j')^2 := sq_pos_of_ne_zero (by linarith)
      have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos hx) hsq
      linarith only [hneg,he',sq_nonneg (-pv)]
    obtain ⟨z,hz⟩ := phase_at_simple_node d j' x (-pv) hj' he' hx0
    have hp' : -pv*x = pu := by linarith only [hp]
    exact ⟨z, by simpa only [← show j = -d^2 by rfl, hu, ← hv, hp', neg_neg] using hz⟩

theorem map_surjective : Function.Surjective map := by
  rintro ⟨⟨⟨u,v⟩,⟨pu,pv⟩⟩, hm⟩
  change companion u v ∣ potential (-4) (-1) 0 1 - momentum u pu pv ^ 2 at hm
  have hlift : ∃ z : N, phase z = ((u,v),(pu,pv)) := by
    by_cases h4 : (companion u v).eval (-4) = 0
    · exact phase_at_node 2 (-1) _ _ _ _ (Or.inr ⟨rfl,rfl⟩) (by norm_num; exact h4) hm
    by_cases h1 : (companion u v).eval (-1) = 0
    · exact phase_at_node 1 (-4) _ _ _ _ (Or.inl ⟨rfl,rfl⟩) (by norm_num; exact h1) hm
    obtain ⟨z0,z1,h0,h1',hZ⟩ := BenentiInverse.obtain_root_coordinates u v pu pv hm h4 h1
    exact phase_by_root_coordinates u v pu pv z0 z1 h0 h1' hZ
  obtain ⟨z,hz⟩ := hlift
  exact ⟨z, Subtype.ext hz⟩

end BenentiNormalization
