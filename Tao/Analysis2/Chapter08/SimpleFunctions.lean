import Tao.Analysis2.Chapter07.MeasurableLimits

/-! Section 8.1, PDFs 180–181. All functions are ambient
representatives. Their values outside Ω play no role. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical

variable {n : ℕ} {Ω E : Set (Coordinates n)} {f g : Coordinates n → ℝ}

def definition_8_1_1 (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :=
  MeasurableOnDomain Ω f ∧ (f '' Ω).Finite

abbrev SimpleOn (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :=
  definition_8_1_1 Ω f

theorem p180_l17 : SimpleOn Ω f ↔ MeasurableOnDomain Ω f ∧
    ∃ S : Finset ℝ, ∀ x ∈ Ω, f x ∈ S := by
  refine ⟨fun h => ⟨h.1,h.2.toFinset,fun _ hx => h.2.mem_toFinset.mpr
    (mem_image_of_mem _ hx)⟩,?_⟩
  rintro ⟨hf,S,hs⟩
  exact ⟨hf,S.finite_toSet.subset (image_subset_iff.mpr hs)⟩

abbrev FiniteListCriterion := @p180_l17

def characteristic (E : Set (Coordinates n)) := E.indicator (fun _ => (1:ℝ))

theorem measurableConstant (hΩ : Lebesgue Ω) (c : ℝ) :
    MeasurableOnDomain Ω (fun _ => c) := by
  intro V _
  by_cases hc : c ∈ V
  · simpa [hc] using hΩ
  · simpa [hc] using (p171_l33 (n := n)).1

theorem example_8_1_2 (hΩ : Lebesgue Ω) (hE : Lebesgue E) :
    SimpleOn Ω (characteristic E) := by
  apply p180_l17.mpr
  constructor
  · apply lemma_7_5_8.mpr
    intro a
    by_cases h : a < 0
    · have he : Ω ∩ characteristic E ⁻¹' Ioi a = Ω := by
        ext x
        by_cases hx : x ∈ E <;> simp [characteristic,hx,h,h.trans zero_lt_one]
      rw [he]
      exact hΩ
    by_cases h' : a < 1
    · have he : Ω ∩ characteristic E ⁻¹' Ioi a = Ω ∩ E := by
        ext x
        by_cases hx : x ∈ E <;> simp [characteristic,hx,h,h']
      rw [he]
      exact (lemma_7_4_4_c hΩ hE).1
    · have he : Ω ∩ characteristic E ⁻¹' Ioi a = ∅ := by
        ext x
        by_cases hx : x ∈ E <;> simp [characteristic,hx,h,h']
      rw [he]
      exact p171_l33.1
  · refine ⟨{0,1},fun x _ => ?_⟩
    by_cases hx : x ∈ E <;> simp [characteristic,hx]

abbrev SimpleCharacteristicFunction := @example_8_1_2

theorem characteristicImage (hs : E ⊆ Ω) :
    characteristic E '' Ω =
      {r | (r = 0 ∧ (Ω \ E).Nonempty) ∨ (r = 1 ∧ E.Nonempty)} := by
  ext r
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases he : x ∈ E
    · exact Or.inr ⟨indicator_of_mem he _,x,he⟩
    · exact Or.inl ⟨indicator_of_notMem he _,x,hx,he⟩
  · rintro (⟨rfl,x,hx,he⟩|⟨rfl,x,he⟩)
    · exact ⟨x,hx,indicator_of_notMem he _⟩
    · exact ⟨x,hs he,indicator_of_mem he _⟩

theorem p180_l23_empty :
    characteristic (∅ : Set (Coordinates n)) '' (∅ : Set (Coordinates n)) ≠ {0} ∧
    characteristic (∅ : Set (Coordinates n)) '' (∅ : Set (Coordinates n)) ≠ {1} := by
  simp

abbrev EmptyIndicatorImageException := @p180_l23_empty

theorem p180_l23_corrected (hs : E ⊆ Ω) (hne : Ω.Nonempty) :
    (E = ∅ → characteristic E '' Ω = {0}) ∧
    (E = Ω → characteristic E '' Ω = {1}) ∧
    (E.Nonempty → E ≠ Ω → characteristic E '' Ω = {0,1}) := by
  rw [characteristicImage hs]
  refine ⟨fun h => ?_,fun h => ?_,fun h₁ h₂ => ?_⟩
  · ext x
    simp [h,hne]
  · ext x
    simp [h,hne]
  · have hd : (Ω \ E).Nonempty := Set.not_subset.mp fun h => h₂ (hs.antisymm h)
    ext x
    simp [hd,h₁]

abbrev IndicatorImageForNonemptyDomain := @p180_l23_corrected

theorem lemma_8_1_3 (hf : SimpleOn Ω f) (hg : SimpleOn Ω g) (c : ℝ) :
    SimpleOn Ω (fun x => f x + g x) ∧ SimpleOn Ω (fun x => c * f x) := by
  have hc := measurableConstant (measurableDomain hf.1) c
  refine ⟨⟨(corollary_7_5_7 hf.1 hg.1).1,?_⟩,⟨(corollary_7_5_7 hc hf.1).2.2.1,?_⟩⟩
  · refine ((hf.2.prod hg.2).image (fun t => t.1 + t.2)).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(f x,g x),⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩,rfl⟩
  · exact (hf.2.image (c * ·)).subset (by rw [image_image])

abbrev SimpleFunctionLinearOperations := @lemma_8_1_3
abbrev exercise_8_1_1 := @lemma_8_1_3
abbrev VerifySimpleLinearOperations := @exercise_8_1_1

end

end Tao.Analysis2.Chapter08
