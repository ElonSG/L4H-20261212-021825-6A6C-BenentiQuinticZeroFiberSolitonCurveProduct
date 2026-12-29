import BenentiGeneralInverse
import BenentiGeneralNormalization

namespace BenentiGeneralNormalization

open Polynomial BenentiChecks

variable {p q : ℝ}

private theorem momentum_affine (u pu pv : ℝ) :
    momentum u pu pv = C (pu + u * pv) + C (-pv) * X := by
  simp only [momentum, map_add, map_mul, map_neg]
  ring

private theorem affine_phase_unique (u v : ℝ) (pu pv pu' pv' : ℝ)
    (h : AdjoinRoot.mk (companion u v) (momentum u pu pv) =
      AdjoinRoot.mk (companion u v) (momentum u pu' pv')) : pu = pu' ∧ pv = pv' := by
  rw [momentum_affine, momentum_affine] at h
  have ⟨hA,hB⟩ := BenentiGeneralInverse.mk_linear_inj _ _ _ _ _ _ h
  have hp : pv = pv' := neg_injective hB
  exact ⟨by rwa [hp, add_left_inj] at hA, hp⟩

private theorem phase_by_root_coordinates (u v pu pv z0 z1 : ℝ)
    (h0 : z0 ^ 2 - z1 ^ 2 * v = 0) (h1 : 2*z0*z1 + z1^2*u = -1)
    (hZ : AdjoinRoot.mk (companion u v) (BenentiGeneralInverse.rootFactors p q * (C z0 + C z1 * X)) =
      AdjoinRoot.mk (companion u v) (momentum u pu pv)) :
    ∃ z : N p q, phase z = ((u,v),(pu,pv)) := by
  obtain ⟨hs, hs1, hs0, hu, hv⟩ := normalization_coefficients 0 u v z0 z1 h0 h1
  let s := 2 * z0 + z1 * u
  let r := z0 ^ 2 + z0 * z1 * u + z1 ^ 2 * v
  have hs0' : s * z0 = r := by simpa [s,r] using hs0
  have hu' : u = 2 * r - s ^ 2 := by simpa [s,r] using hu
  have hv' : v = r ^ 2 := by simpa [s,r] using hv
  let w := (r+p)*(r+q)/s
  let z : N p q := ⟨(s,r,w), by
    change s * ((r+p)*(r+q)/s) = (r+p)*(r+q)
    rw [mul_comm s, div_mul_cancel₀ _ hs]⟩
  have hU : coordU z = u := hu'.symm
  have hV : coordV z = v := hv'.symm
  let k := AdjoinRoot.mk (companion u v)
  have hc : C s * (C z0 + C z1 * X) = C r - X := by
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, hs0', hs1, map_neg, map_one]
    ring
  have hrem := remainder_identity z
  have hrem' : rootFactors p q * (C r - X) - C s * (C (coordA z) + C (coordB z) * X) =
      companion u v * (-X + C (s ^ 2 - r - (p + q))) := by
    simpa only [hU,hV] using hrem
  have hfactors : rootFactors p q = BenentiGeneralInverse.rootFactors p q := by
    simp [rootFactors, BenentiGeneralInverse.rootFactors, map_neg]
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


private theorem phase_at_repeated_root (j w : ℝ) (hroot : (j + p) * (j + q) = 0) :
    ∃ z : N p q, phase z = ((j+j,j*j),(-j*w,w)) := by
  refine ⟨⟨(0,j,w),by simpa using hroot.symm⟩, ?_⟩
  simp [phase, coordU, coordV, coordA, coordB, pow_two]
  constructor <;> ring

private theorem phase_at_node (j j' u v pu pv : ℝ)
    (hj : j ≤ 0) (hj' : j' < 0)
    (hroots : ∀ r : ℝ, (r - j) * (r - j') = (r + p) * (r + q))
    (hm : companion u v ∣ potential j j' 0 1 - momentum u pu pv ^ 2)
    (hn : (companion u v).eval j = 0) :
    ∃ z : N p q, phase z = ((u,v),(pu,pv)) := by
  let x : ℝ := u - j
  obtain ⟨hv,hp,hr⟩ := (node_stratum_exhaustive j j' 0 1 u v pu pv hn).mp hm
  have hu : j + x = u := by dsimp [x]; ring
  change v = j * x at hv
  change pu = -x * pv at hp
  rcases hr with he | he
  · change x = j at he
    have hroot : (j + p) * (j + q) = 0 := by rw [← hroots, sub_self, zero_mul]
    obtain ⟨z,hz⟩ := phase_at_repeated_root j pv hroot
    have hu' : j + j = u := he ▸ hu
    have hv' : j * j = v := he ▸ hv.symm
    have hp' : -j * pv = pu := he ▸ hp.symm
    exact ⟨z, by simpa only [hu',hv',hp'] using hz⟩
  · change pv ^ 2 = 1 * (0 - x) * (x - j') ^ 2 at he
    have hL : (-pv)^2 = -x * (x - j') ^ 2 := by linarith only [he]
    have hex : ∃ t : ℝ, x = -t ^ 2 ∧ -pv = t * (x - j') := by
      by_cases hjx : x = j'
      · have hl : -pv = 0 := by rw [hjx, sub_self] at hL; nlinarith only [hL]
        refine ⟨Real.sqrt (-x), ?_, ?_⟩
        · rw [Real.sq_sqrt (by linarith only [hjx, hj'])]
          ring
        · rw [hl, hjx, sub_self, mul_zero]
      · let t := -pv / (x - j')
        have ht : t * (x - j') = -pv := div_mul_cancel₀ _ (sub_ne_zero.mpr hjx)
        have hsq : (t ^ 2 + x) * (x - j') ^ 2 = 0 := by
          have ht' := congrArg (· ^ 2) ht
          rw [mul_pow] at ht'
          linear_combination ht' + hL
        have hzero := (mul_eq_zero.mp hsq).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hjx))
        exact ⟨t, by linarith only [hzero], ht.symm⟩
    obtain ⟨t,hx,hl⟩ := hex
    let d := Real.sqrt (-j)
    have hd : d ^ 2 = -j := Real.sq_sqrt (neg_nonneg.mpr hj)
    obtain ⟨hs,hU,hV,hA,hB⟩ := BenentiGeneralAlgebra.node_lift_coordinates d j' t
    have hsum : p + q = -j - j' := by
      nlinarith only [hroots 0, hroots 1]
    let z : N p q := ⟨(d+t,d*t,d*(d*t-j')), by
      change (d+t)*(d*(d*t-j')) = _
      rw [← hroots, ← neg_eq_of_add_eq_zero_left (show j + d ^ 2 = 0 by linarith only [hd])]
      simpa only [sub_neg_eq_add] using hs⟩
    have hU' : coordU z = u := by
      dsimp [coordU,z]
      linarith only [hU, hd, hx, hu]
    have hV' : coordV z = v := by
      dsimp [coordV,z]
      rw [hd, ← hx] at hV
      linarith only [hV,hv]
    have hA' : coordA z = j * pv := by
      dsimp [coordA,z]
      rw [hd, ← hx, ← hl] at hA
      linarith only [hA]
    have hB' : coordB z = -pv := by
      dsimp [coordB,z]
      rw [hsum, ← hd]
      rwa [← hx, ← hl] at hB
    refine ⟨z, ?_⟩
    simp only [phase,hU',hV',hA',hB',neg_neg,Prod.mk.injEq,true_and,and_true]
    nlinarith only [hp, show x = u - j by rfl]

theorem map_surjective (hp : 0 < p) (hq : 0 < q) :
    Function.Surjective (map (p := p) (q := q)) := by
  rintro ⟨⟨⟨u,v⟩,⟨pu,pv⟩⟩, hm⟩
  change companion u v ∣ potential (-p) (-q) 0 1 - momentum u pu pv ^ 2 at hm
  have hlift : ∃ z : N p q, phase z = ((u,v),(pu,pv)) := by
    by_cases hfirst : (companion u v).eval (-p) = 0
    · exact phase_at_node (-p) (-q) _ _ _ _ (by linarith only [hp]) (by linarith only [hq])
        (by intro r; ring) hm hfirst
    by_cases hsecond : (companion u v).eval (-q) = 0
    · have hswap : potential (-p) (-q) 0 1 = potential (-q) (-p) 0 1 := by unfold potential; ring
      rw [hswap] at hm
      exact phase_at_node (-q) (-p) _ _ _ _ (by linarith only [hq]) (by linarith only [hp])
        (by intro r; ring) hm hsecond
    obtain ⟨z0,z1,h0,h1,hZ⟩ := BenentiGeneralInverse.obtain_root_coordinates p q u v pu pv hm hfirst hsecond
    exact phase_by_root_coordinates u v pu pv z0 z1 h0 h1 hZ
  obtain ⟨z,hz⟩ := hlift
  exact ⟨z, Subtype.ext hz⟩

end BenentiGeneralNormalization
