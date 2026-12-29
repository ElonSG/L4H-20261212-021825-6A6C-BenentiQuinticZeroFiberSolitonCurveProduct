import Mathlib

namespace BenentiEndSeparation

open Set

/-- Each compact subset lies in a larger compact subset with preconnected complement. -/
def HasPreconnectedComplements (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ IsPreconnected Lᶜ

theorem HasPreconnectedComplements.ofHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : HasPreconnectedComplements Y) : HasPreconnectedComplements X := by
  intro K hK
  obtain ⟨L, hL, hKL, hcomp⟩ := h (e '' K) (hK.image e.continuous)
  refine ⟨e ⁻¹' L, ?_, ?_, ?_⟩
  · simpa only [Homeomorph.image_symm] using hL.image e.symm.continuous
  · exact fun x hx => hKL (mem_image_of_mem e hx)
  · rw [← preimage_compl]
    exact (e.isPreconnected_preimage).2 hcomp

theorem complement_self_product_preconnected {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {A : Set X} (outside : Aᶜ.Nonempty) :
    IsPreconnected (A ×ˢ A)ᶜ := by
  obtain ⟨base, hbase⟩ := outside
  apply isPreconnected_of_forall (base, base)
  rintro ⟨x, y⟩ hxy
  have hout : x ∉ A ∨ y ∉ A := by
    rw [← not_and_or]
    exact hxy
  rcases hout with hx | hy
  · let horizontal : Set (X × X) := (univ : Set X) ×ˢ {base}
    let vertical : Set (X × X) := {x} ×ˢ (univ : Set X)
    refine ⟨horizontal ∪ vertical, ?_, ?_, ?_, ?_⟩
    · rintro ⟨p, q⟩ (hp | hp)
      · have hq : q = base := by simpa [horizontal] using hp
        exact fun h => hbase (hq ▸ h.2)
      · have hp' : p = x := by simpa [vertical] using hp
        exact fun h => hx (hp' ▸ h.1)
    · exact Or.inl (by simp [horizontal])
    · exact Or.inr (by simp [vertical])
    · exact (isPreconnected_univ.prod isPreconnected_singleton).union
        (x, base) (by simp [horizontal]) (by simp [vertical])
        (isPreconnected_singleton.prod isPreconnected_univ)
  · let vertical : Set (X × X) := {base} ×ˢ (univ : Set X)
    let horizontal : Set (X × X) := (univ : Set X) ×ˢ {y}
    refine ⟨vertical ∪ horizontal, ?_, ?_, ?_, ?_⟩
    · rintro ⟨p, q⟩ (hp | hp)
      · have hp' : p = base := by simpa [vertical] using hp
        exact fun h => hbase (hp' ▸ h.1)
      · have hq : q = y := by simpa [horizontal] using hp
        exact fun h => hy (hq ▸ h.2)
    · exact Or.inl (by simp [vertical])
    · exact Or.inr (by simp [horizontal])
    · exact (isPreconnected_singleton.prod isPreconnected_univ).union
        (base, y) (by simp [vertical]) (by simp [horizontal])
        (isPreconnected_univ.prod isPreconnected_singleton)

theorem product_self_hasPreconnectedComplements (X : Type*) [TopologicalSpace X]
    [PreconnectedSpace X] (hnoncompact : ¬ IsCompact (univ : Set X)) :
    HasPreconnectedComplements (X × X) := by
  intro K hK
  let A := Prod.fst '' K ∪ Prod.snd '' K
  have hA : IsCompact A := (hK.image continuous_fst).union (hK.image continuous_snd)
  have hout : Aᶜ.Nonempty := by
    by_contra h
    have hAall : A = univ := eq_univ_of_forall fun x =>
      by_contra fun hx => h ⟨x, hx⟩
    exact hnoncompact (hAall ▸ hA)
  refine ⟨A ×ˢ A, hA.prod hA, ?_, complement_self_product_preconnected hout⟩
  intro x hx
  exact ⟨Or.inl (mem_image_of_mem Prod.fst hx), Or.inr (mem_image_of_mem Prod.snd hx)⟩

theorem not_hasPreconnectedComplements_of_closed_cover {X : Type*} [TopologicalSpace X]
    {left right core : Set X} (hl : IsClosed left) (hr : IsClosed right)
    (hcover : left ∪ right = univ) (hcore : IsCompact core)
    (hoverlap : left ∩ right ⊆ core)
    (hleft : ∀ L : Set X, IsCompact L → (left \ L).Nonempty)
    (hright : ∀ L : Set X, IsCompact L → (right \ L).Nonempty) :
    ¬ HasPreconnectedComplements X := by
  intro h
  obtain ⟨L, hL, hsub, hcomp⟩ := h core hcore
  have hcov : Lᶜ ⊆ leftᶜ ∪ rightᶜ := by
    intro x hx
    by_contra hc
    have hxcore : x ∈ core := hoverlap (by simpa using hc)
    exact hx (hsub hxcore)
  have hln : (Lᶜ ∩ leftᶜ).Nonempty := by
    obtain ⟨x, hxr, hxL⟩ := hright L hL
    exact ⟨x, hxL, fun hxl => hxL (hsub (hoverlap ⟨hxl, hxr⟩))⟩
  have hrn : (Lᶜ ∩ rightᶜ).Nonempty := by
    obtain ⟨x, hxl, hxL⟩ := hleft L hL
    exact ⟨x, hxL, fun hxr => hxL (hsub (hoverlap ⟨hxl, hxr⟩))⟩
  obtain ⟨x, _, hxl, hxr⟩ := hcomp leftᶜ rightᶜ hl.isOpen_compl hr.isOpen_compl hcov hln hrn
  have hx : x ∈ left ∪ right := hcover ▸ mem_univ x
  exact hx.elim hxl hxr

theorem not_hasPreconnectedComplements_of_closed_surjection {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (hclosed : IsClosedMap f) (hsurj : Function.Surjective f)
    {left right core : Set X} (hl : IsClosed left) (hr : IsClosed right)
    (hcover : left ∪ right = univ) (hc : IsCompact core)
    (hoverlap : ∀ x ∈ left, ∀ y ∈ right, f x = f y → x ∈ core ∨ y ∈ core)
    (hleft : ∀ L : Set Y, IsCompact L → ∃ x ∈ left, f x ∉ L)
    (hright : ∀ L : Set Y, IsCompact L → ∃ x ∈ right, f x ∉ L) :
    ¬ HasPreconnectedComplements Y := by
  refine not_hasPreconnectedComplements_of_closed_cover
        (hclosed _ hl) (hclosed _ hr) ?_ (hc.image hf) ?_ ?_ ?_
  · rw [← image_union, hcover, image_univ, hsurj.range_eq]
  · rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, heq⟩⟩
    rcases hoverlap x hx y hy heq.symm with h | h
    · exact mem_image_of_mem f h
    · simpa only [heq] using mem_image_of_mem f h
  · intro L hL
    obtain ⟨x, hx, hfL⟩ := hleft L hL
    exact ⟨f x, mem_image_of_mem f hx, hfL⟩
  · intro L hL
    obtain ⟨x, hx, hfL⟩ := hright L hL
    exact ⟨f x, mem_image_of_mem f hx, hfL⟩

def Soliton := {z : ℝ × ℝ // z.2 ^ 2 = z.1 ^ 2 * (1 - z.1)}

instance : TopologicalSpace Soliton := inferInstanceAs
  (TopologicalSpace {z : ℝ × ℝ // z.2 ^ 2 = z.1 ^ 2 * (1 - z.1)})

noncomputable def solitonParam (t : ℝ) : Soliton :=
  ⟨(1 - t ^ 2, t * (1 - t ^ 2)), by simp only; ring⟩

theorem solitonParam_continuous : Continuous solitonParam := by
  apply Continuous.subtype_mk
  fun_prop

theorem solitonParam_surjective : Function.Surjective solitonParam := by
  rintro ⟨⟨x, p⟩, h⟩
  change p ^ 2 = x ^ 2 * (1 - x) at h
  by_cases hx : x = 0
  · subst x
    have hp : p = 0 := by nlinarith only [h]
    subst p
    refine ⟨1, Subtype.ext ?_⟩
    norm_num [solitonParam]
  · have hsq : (p / x) ^ 2 = 1 - x := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ hx)]
      linarith only [h]
    refine ⟨p / x, Subtype.ext ?_⟩
    change (1 - (p / x) ^ 2, p / x * (1 - (p / x) ^ 2)) = (x, p)
    rw [hsq, sub_sub_cancel, div_mul_cancel₀ _ hx]

instance : ConnectedSpace Soliton :=
  solitonParam_surjective.connectedSpace solitonParam_continuous

theorem soliton_not_compact : ¬ IsCompact (univ : Set Soliton) := by
  intro h
  let proj : Soliton → ℝ := fun z => z.val.1
  have hc : Continuous proj := continuous_fst.comp continuous_subtype_val
  obtain ⟨b, hb⟩ := (h.image hc).bddBelow
  let t := |b| + 2
  have ht : proj (solitonParam t) ∈ proj '' univ := mem_image_of_mem _ (mem_univ _)
  have hbound : b ≤ 1 - (|b| + 2) ^ 2 := hb ht
  have habs := neg_abs_le b
  have habsn := abs_nonneg b
  nlinarith only [hbound, habs, habsn, sq_nonneg |b|]

theorem soliton_product_hasPreconnectedComplements :
    HasPreconnectedComplements (Soliton × Soliton) :=
  product_self_hasPreconnectedComplements Soliton soliton_not_compact

end BenentiEndSeparation
