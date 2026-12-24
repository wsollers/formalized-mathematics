import Tao.Analysis2.Chapter08.LevelDecomposition
import Mathlib.Algebra.BigOperators.Finprod

/-! Definition 8.1.6. The finite sum over attained positive
levels can be written without a choice of enumerating list. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f g : Coordinates n → ℝ}

def definition_8_1_6 (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) : ℝ≥0∞ :=
  ∑ᶠ a : ℝ, ENNReal.ofReal a * outer (level Ω f a)

abbrev simpleIntegral (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :=
  definition_8_1_6 Ω f

theorem p181_l35 (hf : SimpleOn Ω f) :
    simpleIntegral Ω f =
    ∑ a ∈ hf.2.toFinset with 0 < a, ENNReal.ofReal a * outer (level Ω f a) := by
  apply finsum_eq_sum_of_support_subset
  intro a ha
  change ENNReal.ofReal a * outer (level Ω f a) ≠ 0 at ha
  refine Finset.mem_filter.mpr ⟨hf.2.mem_toFinset.mpr ?_,?_⟩
  · by_contra h
    have he : level Ω f a = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x,hx.1,hx.2⟩
    exact ha (by rw [he,lemma_7_2_5_v,mul_zero])
  · exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (left_ne_zero_of_mul ha))

abbrev PositiveLevelSum := @p181_l35

theorem simpleIntegral_congr (h : EqOn f g Ω) : simpleIntegral Ω f = simpleIntegral Ω g := by
  have he : level Ω f = level Ω g := by
    funext a
    ext x
    by_cases hx : x ∈ Ω
    · simp [level,hx,h hx]
    · simp [level,hx]
  unfold simpleIntegral definition_8_1_6
  rw [he]

theorem zeroSimple (hΩ : Lebesgue Ω) : SimpleOn Ω (fun _ => 0) :=
  p180_l17.mpr ⟨measurableConstant hΩ 0,{0},by simp⟩

variable {I : Type} [Fintype I]

theorem p182_l29 (P : Pieces Ω I) (c : I → ℝ) (x : Coordinates n) :
    P.sum c x = 0 ∨ ∃ i, x ∈ P.sets i ∧ P.sum c x = c i := by
  by_cases h : ∃ i, x ∈ P.sets i
  · obtain ⟨i,hi⟩ := h
    exact .inr ⟨i,hi,P.sumOnPiece c hi⟩
  · exact .inl (P.sumOutside c (not_exists.mp h))

abbrev ValuesOfDisjointSum := @p182_l29

theorem Pieces.simple (P : Pieces Ω I) (hΩ : Lebesgue Ω) (c : I → ℝ) :
    SimpleOn Ω (P.sum c) := by
  have hs (s : Finset I) : SimpleOn Ω (fun x =>
      ∑ i ∈ s, c i * characteristic (P.sets i) x) := by
    induction s using Finset.induction_on with
    | empty => simpa using zeroSimple hΩ
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hc := (lemma_8_1_3 (example_8_1_2 hΩ (P.measurable i)) ih (c i)).2
      exact (lemma_8_1_3 hc ih 0).1
  exact hs Finset.univ

theorem Pieces.sum_nonneg (P : Pieces Ω I) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (x : Coordinates n) : 0 ≤ P.sum c x := by
  rcases p182_l29 P c x with h|⟨i,_,h⟩
  · exact h.ge
  · exact (hc i).trans h.ge

end

end Tao.Analysis2.Chapter08
