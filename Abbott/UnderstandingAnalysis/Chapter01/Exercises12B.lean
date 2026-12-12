import Abbott.UnderstandingAnalysis.Chapter01.Exercises12A

/-! Exercises 1.2.7–1.2.9: images, preimages and bijections. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

abbrev definition_P025L016 := @Set.image
abbrev ImageOfSet := @definition_P025L016

theorem SquareImageIcc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (fun x : ℝ => x ^ 2) '' Set.Icc a b = Set.Icc (a ^ 2) (b ^ 2) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
    exact ⟨(sq_le_sq₀ ha (ha.trans hx)).2 hx,
      (sq_le_sq₀ (ha.trans hx) (ha.trans hab)).2 hxb⟩
  · rintro ⟨hy, hyb⟩
    have hy0 : 0 ≤ y := (sq_nonneg a).trans hy
    have hs := Real.sq_sqrt hy0
    refine ⟨Real.sqrt y, ⟨?_, ?_⟩, hs⟩ <;>
      nlinarith [Real.sqrt_nonneg y]

theorem exercise_1_2_7_a :
    let f := fun x : ℝ => x ^ 2
    let A := Set.Icc (0 : ℝ) 2
    let B := Set.Icc (1 : ℝ) 4
    f '' A = Set.Icc 0 4 ∧ f '' B = Set.Icc 1 16 ∧
      f '' (A ∩ B) = f '' A ∩ f '' B ∧ f '' (A ∪ B) = f '' A ∪ f '' B := by
  dsimp
  have ha := SquareImageIcc 0 2 (by norm_num) (by norm_num)
  have hb := SquareImageIcc 1 4 (by norm_num) (by norm_num)
  norm_num at ha hb
  refine ⟨ha, hb, ?_, Set.image_union _ _ _⟩
  rw [ha, hb, Set.Icc_inter_Icc, Set.Icc_inter_Icc]
  norm_num
  convert SquareImageIcc 1 2 (by norm_num) (by norm_num) using 1; norm_num
abbrev SquareImagesOfIntervals := exercise_1_2_7_a

theorem exercise_1_2_7_b :
    (fun x : ℝ => x ^ 2) '' (({-1} : Set ℝ) ∩ {1}) ≠
      (fun x : ℝ => x ^ 2) '' {-1} ∩ (fun x : ℝ => x ^ 2) '' {1} := by
  norm_num
abbrev ImageIntersectionCounterexample := exercise_1_2_7_b

theorem exercise_1_2_7_c {α β : Type*} (g : α → β) (A B : Set α) :
    g '' (A ∩ B) ⊆ g '' A ∩ g '' B := Set.image_inter_subset g A B
abbrev ImageIntersectionInclusion := @exercise_1_2_7_c

theorem exercise_1_2_7_d {α β : Type*} (g : α → β) (A B : Set α) :
    g '' (A ∪ B) = g '' A ∪ g '' B := Set.image_union g A B
abbrev ImageUnionEquality := @exercise_1_2_7_d

theorem definition_P025L026 {α β : Type*} (f : α → β) :
    Function.Injective f ↔ ∀ a b, a ≠ b → f a ≠ f b := by
  classical
  constructor
  · intro h a b hab hf; exact hab (h hf)
  · intro h a b hf; by_contra hab; exact h a b hab hf
abbrev InjectiveMeansDistinctImages := @definition_P025L026

theorem definition_P025L027 {α β : Type*} (f : α → β) :
    Function.Surjective f ↔ ∀ b, ∃ a, f a = b := Iff.rfl
abbrev SurjectiveMeansEveryValueAttained := @definition_P025L027

theorem exercise_1_2_8_a :
    Function.Injective (fun n : ℕ+ => n + 1) ∧
      ¬ Function.Surjective (fun n : ℕ+ => n + 1) := by
  refine ⟨fun _ _ h => add_right_cancel h, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := h 1
  have he := congrArg (fun n : ℕ+ => (n : ℕ)) hn
  have hp := n.pos
  change (n : ℕ) + 1 = 1 at he
  omega
abbrev InjectiveNonsurjectivePositiveSuccessor := exercise_1_2_8_a

def PositivePredecessor (n : ℕ+) : ℕ+ := ⟨max 1 ((n : ℕ) - 1), by omega⟩

theorem exercise_1_2_8_b :
    Function.Surjective PositivePredecessor ∧ ¬ Function.Injective PositivePredecessor := by
  constructor
  · intro n
    refine ⟨n + 1, ?_⟩
    apply Subtype.ext
    change max 1 ((n : ℕ) + 1 - 1) = (n : ℕ)
    have hp := n.pos
    omega
  · intro h
    have he : PositivePredecessor 1 = PositivePredecessor 2 := by decide
    have hn := h he
    exact (by decide : (1 : ℕ+) ≠ 2) hn
abbrev SurjectiveNoninjectivePositivePredecessor := exercise_1_2_8_b

def PositiveNaturalsIntegerEquivalence : ℕ+ ≃ ℤ :=
  Equiv.pnatEquivNat.trans Equiv.intEquivNat.symm

theorem exercise_1_2_8_c : Function.Bijective PositiveNaturalsIntegerEquivalence :=
  PositiveNaturalsIntegerEquivalence.bijective
abbrev PositiveNaturalsIntegersBijection := exercise_1_2_8_c

abbrev definition_P025L035 := @Set.preimage
abbrev PreimageOfSet := @definition_P025L035

theorem exercise_1_2_9_a :
    let f := fun x : ℝ => x ^ 2
    let A := Set.Icc (0 : ℝ) 4
    let B := Set.Icc (-1 : ℝ) 1
    f ⁻¹' A = Set.Icc (-2) 2 ∧ f ⁻¹' B = Set.Icc (-1) 1 ∧
      f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B ∧
      f ⁻¹' (A ∪ B) = f ⁻¹' A ∪ f ⁻¹' B := by
  dsimp
  refine ⟨?_, ?_, rfl, rfl⟩
  · ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨_, hx⟩; constructor <;> nlinarith [sq_nonneg (x + 2), sq_nonneg (x - 2)]
    · rintro ⟨hl, hu⟩
      exact ⟨sq_nonneg _, by nlinarith [mul_nonneg (by linarith : 0 ≤ x + 2) (by linarith : 0 ≤ 2 - x)]⟩
  · ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨_, hx⟩; constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
    · rintro ⟨hl, hu⟩
      constructor
      · nlinarith [sq_nonneg x]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ x + 1) (by linarith : 0 ≤ 1 - x)]
abbrev SquarePreimagesOfIntervals := exercise_1_2_9_a

theorem exercise_1_2_9_b {α β : Type*} (g : α → β) (A B : Set β) :
    g ⁻¹' (A ∩ B) = g ⁻¹' A ∩ g ⁻¹' B ∧
      g ⁻¹' (A ∪ B) = g ⁻¹' A ∪ g ⁻¹' B := ⟨rfl, rfl⟩
abbrev PreimagePreservesIntersectionAndUnion := @exercise_1_2_9_b

end Abbott.UnderstandingAnalysis.Chapter01
