import Hunter.AnIntroductionToRealAnalysis.Chapter03.Continuity

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01
open scoped Real

abbrev p033_l07 (f : ℝ → ℝ) (B : Set ℝ) := f '' B
abbrev DirectImage := p033_l07

abbrev p033_l09 (A : Set ℝ) (f : ℝ → ℝ) (V : Set ℝ) := A ∩ f ⁻¹' V
abbrev DomainPreimage := p033_l09

theorem example_3_29 :
    let s := fun x : ℝ => x ^ 2
    s '' Ioo 1 4 = Ioo 1 16 ∧ s ⁻¹' Ioo 1 4 = Ioo (-2) (-1) ∪ Ioo 1 2 ∧
    s '' Ioo (-1) 1 = Ico 0 1 ∧ s ⁻¹' Ioo (-1) 1 = Ioo (-1) 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hl, hr⟩
      have hs := Real.sq_sqrt (by linarith : 0 ≤ y)
      exact ⟨√y, ⟨by nlinarith [Real.sqrt_nonneg y], by nlinarith⟩, hs⟩
  · ext x
    simp only [mem_preimage, mem_Ioo, mem_union]
    constructor
    · rintro ⟨hl, hr⟩
      rcases le_total x 0 with hx | hx
      · exact .inl ⟨by nlinarith, by nlinarith⟩
      · exact .inr ⟨by nlinarith, by nlinarith⟩
    · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> constructor <;> nlinarith
  · ext y
    constructor
    · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
      exact ⟨sq_nonneg _, by nlinarith⟩
    · rintro ⟨hl, hr⟩
      exact ⟨√y, ⟨by linarith [Real.sqrt_nonneg y], by nlinarith [Real.sq_sqrt hl]⟩,
        Real.sq_sqrt hl⟩
  · ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> nlinarith [sq_nonneg x]

abbrev SquareImagesAndPreimages := example_3_29

theorem p033_l16 {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) 4) :
    (fun x : ℝ => x ^ 2) ⁻¹' {y} = {-√y, √y} ∧ -√y ≠ √y := by
  have hp : 0 < y := zero_lt_one.trans hy.1
  refine ⟨?_, by linarith [Real.sqrt_pos.mpr hp]⟩
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  calc
    x ^ 2 = y ↔ x ^ 2 = (√y) ^ 2 := by rw [Real.sq_sqrt hp.le]
    _ ↔ _ := sq_eq_sq_iff_eq_or_eq_neg.trans or_comm

abbrev TwoDistinctSquareRoots := @p033_l16

theorem p033_l20 :
    let s := fun x : ℝ => x ^ 2
    Continuous s ∧ IsOpen (Ioo (-1 : ℝ) 1) ∧ IsOpen (s ⁻¹' Ioo 1 4) ∧
    IsOpen (s ⁻¹' Ioo (-1) 1) ∧ ¬ IsOpen (s '' Ioo (-1) 1) := by
  have h : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
  refine ⟨h, isOpen_Ioo, isOpen_Ioo.preimage h, isOpen_Ioo.preimage h, ?_⟩
  rw [example_3_29.2.2.1]
  intro ho
  obtain ⟨r, hr, hs⟩ := (definition_1_12 _).mp ho 0 ⟨le_rfl, zero_lt_one⟩
  have hn := (hs (show -r / 2 ∈ Ioo (0 - r) (0 + r) by constructor <;> linarith)).1
  linarith

abbrev OpenImageFailure := p033_l20

theorem theorem_3_30 (A : Set ℝ) (f : ℝ → ℝ) :
    ContinuousOn f A ↔ ∀ V, IsOpen V → RelativeOpen A (DomainPreimage A f V) := by
  rw [continuousOn_iff']
  constructor
  · intro h V ho
    obtain ⟨U, hu, he⟩ := h V ho
    exact ⟨U, hu, by rw [DomainPreimage, p033_l09, inter_comm A, he, inter_comm]⟩
  · intro h V ho
    obtain ⟨U, hu, he⟩ := h V ho
    exact ⟨U, hu, by rw [inter_comm _ A, inter_comm U A]; exact he⟩

abbrev RelativeOpenPreimageCriterion := theorem_3_30

end Hunter.AnIntroductionToRealAnalysis.Chapter03
