import Laures.ABasicCourseInTopology.Chapter04.WeakHausdorff
import Laures.ABasicCourseInTopology.Chapter04.SeparationExamples

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Filter Topology OnePoint

private theorem testedClosed (S : Set (OnePoint ℚ))
    (h : ∀ (P : LocalProbe.{0}) (s : C(P.carrier,OnePoint ℚ)), IsClosed (s ⁻¹' S)) :
    IsClosed S := by
  let A := (OnePoint.some ⁻¹' S : Set ℚ)
  have ha : IsClosed A := by
    letI : LocalGeneration ℚ := p087_l13 ℚ
    rw [IsGeneratedBy.isClosed_iff LocalProbe.carrier.{0}]
    intro P s
    exact h P ⟨_,OnePoint.continuous_coe.comp s.continuous⟩
  by_cases hin : ∞ ∈ S
  · exact (OnePoint.isClosed_iff_of_mem hin).mpr ha
  apply (OnePoint.isClosed_iff_of_notMem hin).mpr
  refine ⟨ha, isCompact_iff_isSeqCompact.mpr ?_⟩
  intro a ha'
  by_contra hbad
  have he : Tendsto a atTop (coclosedCompact ℚ) := by
    intro U hu
    obtain ⟨K, ⟨_,hk⟩, hku⟩ := hasBasis_coclosedCompact.mem_iff.mp hu
    apply mem_of_superset _ (preimage_mono hku)
    change ∀ᶠ n in atTop, a n ∉ K
    by_contra hf
    obtain ⟨x,_,φ,hm,ht⟩ := hk.tendsto_subseq' (x := a) hf
    exact hbad ⟨x,ha.mem_of_tendsto ht (Eventually.of_forall fun n => ha' (φ n)),φ,hm,ht⟩
  let P : LocalProbe.{0} := { carrier := OnePoint ℕ }
  let f : C(P.carrier,OnePoint ℚ) := continuousMapMkNat (OnePoint.some ∘ a) ∞
    (OnePoint.tendsto_coe_infty.comp he)
  have ht : Tendsto (@OnePoint.some ℕ) atTop (𝓝 ∞) := by
    rw [← Nat.cofinite_eq_atTop, ← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact hin ((h P f).mem_of_tendsto ht (Eventually.of_forall ha'))

private theorem differ {P : Type} [TopologicalSpace P] [LocallyCompactSpace P]
    {f g : P → OnePoint ℚ} (hf : Continuous f) (hg : Continuous g) (x : P)
    (hx : f x ≠ g x) (hfin : f x ≠ ∞) : ∀ᶠ y in 𝓝 x, f y ≠ g y := by
  let U := (range (@OnePoint.some ℚ)) \ {g x}
  have hu : IsOpen U := isOpen_range_coe.sdiff isClosed_singleton
  have hxu : f x ∈ U := ⟨by rwa [← compl_infty],hx⟩
  obtain ⟨L,hL,hc,hs⟩ := exists_mem_nhds_isCompact_mapsTo hf (hu.mem_nhds hxu)
  have hi : ∞ ∉ f '' L := by
    rintro ⟨y,hy,he⟩
    exact infty_notMem_range_coe (he ▸ (hs hy).1)
  have hk := isOpenEmbedding_coe.isInducing.isCompact_preimage' (hc.image hf)
    (show f '' L ⊆ range (@OnePoint.some ℚ) by rintro _ ⟨_,hy,rfl⟩; exact (hs hy).1)
  have hcl := (OnePoint.isClosed_iff_of_notMem hi).mpr ⟨hk.isClosed,hk⟩
  have hmiss : g x ∉ f '' L := by rintro ⟨y,hy,he⟩; exact (hs hy).2 he
  filter_upwards [hL, hg.continuousAt (hcl.isOpen_compl.mem_nhds hmiss)] with y hy hg'
  exact fun he => hg' ⟨y,hy,he⟩

theorem p091_l06_strict : WeakDiagonal (OnePoint ℚ) ∧ ¬ T2Space (OnePoint ℚ) := by
  refine ⟨⟨⟨?_⟩,?_⟩,figure_4_4_adjoined.2.2⟩
  · apply continuous_iff_isClosed.mpr
    intro U hU
    exact testedClosed _ (fun _ s => WithGeneratedByTopology.isClosed_iff.mp hU s)
  · rw [WithGeneratedByTopology.isClosed_iff]
    intro P s
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have ha := continuous_fst.comp s.continuous
    have hb := continuous_snd.comp s.continuous
    by_cases he : (s x).1 = ∞
    · exact (differ hb ha x (Ne.symm hx) (fun e => hx (he.trans e.symm))).mono
        fun _ h => Ne.symm h
    · exact differ ha hb x hx he
abbrev WeakButNotHausdorff := p091_l06_strict

theorem p091_l20_counterexample :
    ¬ T2Space (OnePoint ℚ) ∧ ∀ (Z : Type) [TopologicalSpace Z] [Finite Z]
      (f : Z → OnePoint ℚ), Continuous f → Function.Injective f → DiscreteTopology Z := by
  refine ⟨p091_l06_strict.2, ?_⟩
  intro Z _ _ f hf hi
  letI := t1Space_of_injective_of_continuous hi hf
  infer_instance
abbrev NoNondiscreteFiniteInjection := p091_l20_counterexample

theorem p089_l14_counterexample : LocalGeneration ℚ ∧ ¬ LocallyCompactSpace ℚ :=
  ⟨p087_l13 ℚ,exercise_4_1_74⟩
abbrev GeneratedNeedNotBeLocal := p089_l14_counterexample

end Laures.ABasicCourseInTopology.Chapter04
