import Bruckner.ElementaryRealAnalysis.Chapter07.Dini
import Bruckner.ElementaryRealAnalysis.Chapter07.Monotonicity

/-! §7.8 and Exercise 7.8.2. Coincidence of the extended-real bounds gives a
derivative in the sense of Definition 7.1; only a finite common value gives
ordinary differentiability. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {I : Set ℝ} {x : ℝ}

theorem p463_l25_right (hx : x ∈ interior I) (f : ℝ → ℝ) (d : EReal) :
    HasRightDerivativeOn f d I x ↔ UpperRightDini f x = d ∧ LowerRightDini f x = d := by
  have hr : 𝓝[I ∩ Ioi x] x = 𝓝[>] x :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx))
  unfold HasRightDerivativeOn definition_7_3_right
  rw [hr]
  exact ⟨fun h => ⟨h.2.2.limsup_eq, h.2.2.liminf_eq⟩,
    fun h => ⟨interior_subset hx, inferInstance, tendsto_of_liminf_eq_limsup h.2 h.1⟩⟩

abbrev RightDerivativeIffRightDiniValues := @p463_l25_right

theorem p463_l25_left (hx : x ∈ interior I) (f : ℝ → ℝ) (d : EReal) :
    HasLeftDerivativeOn f d I x ↔ UpperLeftDini f x = d ∧ LowerLeftDini f x = d := by
  have hl : 𝓝[I ∩ Iio x] x = 𝓝[<] x :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx))
  unfold HasLeftDerivativeOn definition_7_3_left
  rw [hl]
  exact ⟨fun h => ⟨h.2.2.limsup_eq, h.2.2.liminf_eq⟩,
    fun h => ⟨interior_subset hx, inferInstance, tendsto_of_liminf_eq_limsup h.2 h.1⟩⟩

abbrev LeftDerivativeIffLeftDiniValues := @p463_l25_left

theorem p463_l25 (hx : x ∈ interior I) (f : ℝ → ℝ) :
    ((∃ d : EReal, HasRightDerivativeOn f d I x) ↔ UpperRightDini f x = LowerRightDini f x) ∧
    ((∃ d : EReal, HasLeftDerivativeOn f d I x) ↔ UpperLeftDini f x = LowerLeftDini f x) := by
  simp_rw [p463_l25_right hx, p463_l25_left hx]
  exact ⟨⟨fun ⟨_, hu, hl⟩ => hu.trans hl.symm, fun h => ⟨_, h, rfl⟩⟩,
    ⟨fun ⟨_, hu, hl⟩ => hu.trans hl.symm, fun h => ⟨_, h, rfl⟩⟩⟩

abbrev OneSidedDerivativeIffCorrespondingDiniPairAgrees := @p463_l25

theorem exercise_7_8_2_value (hx : x ∈ interior I) (f : ℝ → ℝ) (d : EReal) :
    HasExtendedDerivativeWithin f d I x ↔
      UpperRightDini f x = d ∧ LowerRightDini f x = d ∧
      UpperLeftDini f x = d ∧ LowerLeftDini f x = d := by
  rw [exercise_7_2_8 hx, p463_l25_right hx, p463_l25_left hx, and_assoc]

abbrev CommonDiniValueIsTheExtendedDerivative := @exercise_7_8_2_value

theorem exercise_7_8_2 (hx : x ∈ interior I) (f : ℝ → ℝ) :
    (∃ d : EReal, HasExtendedDerivativeWithin f d I x) ↔
      UpperRightDini f x = LowerRightDini f x ∧ LowerRightDini f x = UpperLeftDini f x ∧
      UpperLeftDini f x = LowerLeftDini f x := by
  simp_rw [exercise_7_8_2_value hx]
  constructor
  · rintro ⟨d, h₁, h₂, h₃, h₄⟩
    exact ⟨h₁.trans h₂.symm, h₂.trans h₃.symm, h₃.trans h₄.symm⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨_, h₁.trans h₂, h₂, rfl, h₃.symm⟩

abbrev DerivativeExistsIffAllFourDiniValuesAgree := @exercise_7_8_2

theorem p463_l24 (f : ℝ → ℝ) (x : ℝ) :
    (∃ d : EReal, HasExtendedDerivativeWithin f d univ x) ↔
      UpperRightDini f x = LowerRightDini f x ∧ LowerRightDini f x = UpperLeftDini f x ∧
      UpperLeftDini f x = LowerLeftDini f x :=
  exercise_7_8_2 (by simp) f

abbrev DerivativeOnTheLineByDiniEquality := p463_l24

theorem exercise_7_8_2_finite (f : ℝ → ℝ) (x d : ℝ) :
    HasDerivAt f d x ↔
      UpperRightDini f x = d ∧ LowerRightDini f x = d ∧
      UpperLeftDini f x = d ∧ LowerLeftDini f x = d := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · rintro ⟨hl, hr⟩
    have hr' := EReal.tendsto_coe.mpr hr
    have hl' := EReal.tendsto_coe.mpr hl
    exact ⟨hr'.limsup_eq, hr'.liminf_eq, hl'.limsup_eq, hl'.liminf_eq⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup h₄ h₃),
      EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup h₂ h₁)⟩

abbrev FiniteDerivativeIffFourFiniteDiniValues := exercise_7_8_2_finite

theorem exercise_7_8_2_infinite (f : ℝ → ℝ) (x : ℝ) :
    (Tendsto (slope f x) (𝓝[≠] x) atTop ↔
      UpperRightDini f x = ⊤ ∧ LowerRightDini f x = ⊤ ∧
      UpperLeftDini f x = ⊤ ∧ LowerLeftDini f x = ⊤) ∧
    (Tendsto (slope f x) (𝓝[≠] x) atBot ↔
      UpperRightDini f x = ⊥ ∧ LowerRightDini f x = ⊥ ∧
      UpperLeftDini f x = ⊥ ∧ LowerLeftDini f x = ⊥) := by
  have hi : x ∈ interior (Set.univ : Set ℝ) := by simp
  have he (d : EReal) : HasExtendedDerivativeWithin f d univ x ↔
      Tendsto (fun y => (slope f x y : EReal)) (𝓝[≠] x) (𝓝 d) := by
    unfold HasExtendedDerivativeWithin definition_7_1
    rw [← compl_eq_univ_sdiff]
    exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, inferInstance, h⟩⟩
  rw [← exercise_7_8_2_value hi f ⊤, ← exercise_7_8_2_value hi f ⊥, he, he,
    EReal.tendsto_coe_nhds_top_iff, EReal.tendsto_coe_nhds_bot_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

abbrev InfiniteDerivativesIffFourEqualSignedInfinities := exercise_7_8_2_infinite

namespace DiniCore

theorem noDerivative {f : ℝ → ℝ} (hr : UpperRightDini f x ≠ LowerRightDini f x)
    (hl : UpperLeftDini f x ≠ LowerLeftDini f x) :
    (¬ ∃ d : EReal, HasRightDerivativeOn f d univ x) ∧
    (¬ ∃ d : EReal, HasLeftDerivativeOn f d univ x) ∧
    (¬ ∃ d : EReal, HasExtendedDerivativeWithin f d univ x) := by
  have h := p463_l25 (I := univ) (x := x) (by simp) f
  exact ⟨mt h.1.mp hr, mt h.2.mp hl, fun hd => hr ((p463_l24 f x).mp hd).1⟩

end DiniCore

theorem p460_l33 :
    HasRightDerivativeOn abs 1 univ 0 ∧ HasLeftDerivativeOn abs (-1) univ 0 ∧
    (¬ ∃ d : EReal, HasExtendedDerivativeWithin abs d univ 0) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  obtain ⟨hr, hl, hn⟩ := example_7_4
  refine ⟨hr, hl, ?_, hn⟩
  have hi : (0 : ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
  have he := (p463_l25_right hi _ _).mp hr
  have hf := (p463_l25_left hi _ _).mp hl
  intro hd
  have h := ((p463_l24 _ _).mp hd).2.1
  rw [he.2, hf.1] at h
  exact ((EReal.neg_lt_zero.mpr zero_lt_one).trans zero_lt_one).ne h.symm

abbrev AbsoluteValueHasNoCommonExtendedSlope := p460_l33

theorem p463_l29 {a b : ℝ} {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) : StrictMonoOn f (Icc a b) :=
  theorem_7_24_ii ordConnected_Icc hf hp

abbrev PositiveDerivativeGivesStrictIncreaseOnClosedInterval := @p463_l29

end Bruckner.ElementaryRealAnalysis.Chapter07
