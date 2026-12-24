import Tao.Analysis2.Chapter08.NonnegativeProperties

/-! PDF 190. Infinite values are allowed on null sets.
Conversely, multiplying their indicator by arbitrary natural
numbers gives a lower bound on the integral. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)} {f : Coordinates n → ℝ≥0∞}

theorem p190_l66_counterexample :
    ∃ E : Set (Coordinates 1), outer E = 0 ∧
      ¬ ∃ g : Coordinates 1 → ℝ, ∀ x ∈ E, (g x : EReal) = ⊤ :=
  ⟨{0},p167_l23 0,fun ⟨g,hg⟩ => EReal.coe_ne_top (g 0) (hg 0 rfl)⟩

abbrev NoRealInfiniteValue := p190_l66_counterexample

theorem nullModificationMeasurable (hf : NonnegativeMeasurable Ω f) (h : outer E = 0)
    {g : Coordinates n → ℝ≥0∞} (he : EqOn f g (Ω \ E)) : NonnegativeMeasurable Ω g := by
  intro a
  let V := Ioi (a:EReal)
  let F := Ω ∩ (fun x => (f x:EReal)) ⁻¹' V
  let G := Ω ∩ (fun x => (g x:EReal)) ⁻¹' V
  have hi : G = (F \ E) ∪ (G ∩ E) := by
    ext x
    by_cases hx : x ∈ E
    · simp [hx]
    by_cases hy : x ∈ Ω
    · simp [F,G,hx,hy,he (show x ∈ Ω \ E from ⟨hy,hx⟩)]
    · simp [F,G,hy]
  have hz : outer (G ∩ E) = 0 :=
    le_antisymm ((lemma_7_2_5_vii inter_subset_right).trans_eq h) bot_le
  change Lebesgue G
  rw [hi]
  exact (lemma_7_4_4_c (measurableDifference (hf a) (lemma_7_4_4_f h))
    (lemma_7_4_4_f hz)).2

theorem p190_l66_corrected (hΩ : Lebesgue Ω) (h : outer E = 0) :
    let g := E.indicator (fun _ => (∞:ℝ≥0∞))
    NonnegativeMeasurable Ω g ∧ nonnegativeIntegral Ω g = 0 := by
  let g := E.indicator (fun _ => (∞:ℝ≥0∞))
  have hz : NonnegativeMeasurable Ω (fun _ => 0) := by
    simpa using castSimpleMeasurable (zeroSimple hΩ) (fun _ _ => le_rfl)
  have he : EqOn (fun _ => (0:ℝ≥0∞)) g (Ω \ E) :=
    fun _ hx => (indicator_of_notMem hx.2 (fun _ => (∞:ℝ≥0∞))).symm
  have hg := nullModificationMeasurable hz h he
  refine ⟨hg,(proposition_8_2_6_a hg).2.2.mpr ?_⟩
  have hs : {x ∈ Ω | g x ≠ 0} ⊆ E := by
    rintro x ⟨hx,hx'⟩
    exact Classical.byContradiction fun hn => hx' (he (show x ∈ Ω \ E from ⟨hx,hn⟩)).symm
  exact le_antisymm ((lemma_7_2_5_vii hs).trans_eq h) bot_le

abbrev InfiniteOnNullSetIntegral := @p190_l66_corrected

theorem infiniteLevel (hf : NonnegativeMeasurable Ω f) : Lebesgue {x ∈ Ω | f x = ∞} := by
  let A (k : ℕ) := {x ∈ Ω | ENNReal.ofReal k ≤ f x}
  have he : {x ∈ Ω | f x = ∞} = ⋂ k, A k := by
    ext x
    rw [mem_iInter]
    constructor
    · rintro ⟨hx,ht⟩ k
      exact ⟨hx,le_top.trans_eq ht.symm⟩
    · intro h
      refine ⟨(h 0).1,top_unique ?_⟩
      rw [← ENNReal.iSup_natCast]
      exact iSup_le fun k => by simpa using (h k).2
  rw [he]
  exact (lemma_7_4_9 (E := A) fun k => closedSuperlevel hf k).2

theorem lemma_8_2_14 (hf : NonnegativeMeasurable Ω f) (h : nonnegativeIntegral Ω f < ∞) :
    outer {x ∈ Ω | f x = ∞} = 0 := by
  let A := {x ∈ Ω | f x = ∞}
  have hb (k : ℕ) : (k:ℝ≥0∞) * outer A ≤ nonnegativeIntegral Ω f := by
    have ht : ∀ x ∈ A, ENNReal.ofReal (k:ℝ) ≤ f x :=
      fun x hx => le_top.trans_eq hx.2.symm
    simpa using levelBound (nonnegativeDomain hf) (infiniteLevel hf) (fun _ hx => hx.1)
      (Nat.cast_nonneg k) ht
  by_contra hn
  have hi := iSup_le hb
  rw [← ENNReal.iSup_mul,ENNReal.iSup_natCast,ENNReal.top_mul hn] at hi
  exact h.not_ge hi

abbrev FiniteIntegralFiniteAlmostEverywhere := @lemma_8_2_14
abbrev exercise_8_2_4 := @lemma_8_2_14
abbrev VerifyFiniteAlmostEverywhere := @exercise_8_2_4

end

end Tao.Analysis2.Chapter08
