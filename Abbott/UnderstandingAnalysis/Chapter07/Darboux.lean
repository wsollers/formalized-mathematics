import Abbott.UnderstandingAnalysis.Chapter07.IntegralAlgebra

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem riemannFacts (h : RiemannIntegrable f a b) :
    a < b ∧ GloballyBoundedOn f (Icc a b) ∧ IntervalIntegrable f volume a b :=
  ⟨(darbouxIffRiemann.mpr h).1,(darbouxIffRiemann.mpr h).2.1,(taggedValue ((riemannIntegral_iff h).mpr rfl)).1⟩

theorem theorem_P225L044 (f : ℝ → ℝ) (n : ℕ) (p t : ℕ → ℝ) : TaggedSum f n p t =
    ∑ i ∈ Finset.range n, (p (i+1)-p i)*f (t i) := rfl
abbrev RectangleSum := @theorem_P225L044

theorem definition_7_2_1 (h : GloballyBoundedOn f (Icc a b)) (hp : IntervalPartition a b n p) :
    (0 < n ∧ p 0 = a ∧ p n = b ∧ ∀ i < n, p i < p (i+1)) ∧
    LowerSum f n p ≤ UpperSum f n p := ⟨hp,(crudeBounds h hp).2.1⟩
abbrev PartitionAndSums := @definition_7_2_1

theorem definition_7_2_2 : PartitionRefines m q n p ↔ ∀ i ≤ n, ∃ j ≤ m, q j = p i := Iff.rfl
abbrev Refinement := @definition_7_2_2

theorem lemma_7_2_3 (h : GloballyBoundedOn f (Icc a b)) (hp : IntervalPartition a b n p)
    (hq : IntervalPartition a b m q) (r : PartitionRefines m q n p) :
    LowerSum f n p ≤ LowerSum f m q ∧ UpperSum f m q ≤ UpperSum f n p :=
  refinedSums h hp hq r
abbrev RefinementBounds := @lemma_7_2_3

theorem lemma_7_2_4 (h : GloballyBoundedOn f (Icc a b)) (hp : IntervalPartition a b n p)
    (hq : IntervalPartition a b m q) : LowerSum f n p ≤ UpperSum f m q :=
  lowerBelowUpper h hp hq
abbrev CrossPartitionBounds := @lemma_7_2_4

theorem definition_7_2_5 (hab : a < b) (h : GloballyBoundedOn f (Icc a b)) :
    IsLUB (PartitionSumValues (LowerSum f) a b) (LowerIntegral f a b) ∧
    IsGLB (PartitionSumValues (UpperSum f) a b) (UpperIntegral f a b) :=
  integralBounds hab h
abbrev DarbouxBounds := @definition_7_2_5

theorem lemma_7_2_6 (hab : a < b) (h : GloballyBoundedOn f (Icc a b)) :
    LowerIntegral f a b ≤ UpperIntegral f a b := lowerIntegralLe hab h
abbrev OrderedIntegrals := @lemma_7_2_6

theorem definition_7_2_7 (hab : a < b) (h : GloballyBoundedOn f (Icc a b)) :
    RiemannIntegrable f a b ↔ LowerIntegral f a b = UpperIntegral f a b :=
  ⟨fun t => (darbouxIffRiemann.mpr t).2.2,fun t => darbouxIffRiemann.mp ⟨hab,h,t⟩⟩
abbrev DarbouxCriterion := @definition_7_2_7

theorem theorem_7_2_8 (hab : a < b) (h : GloballyBoundedOn f (Icc a b)) :
    RiemannIntegrable f a b ↔ ∀ ε : ℝ, 0 < ε → ∃ n p,
      IntervalPartition a b n p ∧ UpperSum f n p - LowerSum f n p < ε :=
  ⟨fun k _ e => gapPartition k e,fun k => darbouxIffRiemann.mp ⟨hab,h,equalOfGaps hab h k⟩⟩
abbrev GapCriterion := @theorem_7_2_8

theorem theorem_7_2_9 (hab : a < b) (h : ContinuousOn f (Icc a b)) :
    RiemannIntegrable f a b := ⟨_,continuousIntegral hab h⟩
abbrev ContinuousIntegrable := @theorem_7_2_9

theorem exercise_7_2_1 (hab : a < b) (h : GloballyBoundedOn f (Icc a b)) (hp : IntervalPartition a b n p) :
    LowerSum f n p ≤ LowerIntegral f a b ∧ LowerIntegral f a b ≤ UpperIntegral f a b ∧
    UpperIntegral f a b ≤ UpperSum f n p :=
  ⟨(definition_7_2_5 hab h).1.1 ⟨n,p,hp,rfl⟩,lemma_7_2_6 hab h,
    (definition_7_2_5 hab h).2.1 ⟨n,p,hp,rfl⟩⟩
abbrev IntegralSandwich := @exercise_7_2_1

theorem exercise_7_2_6 (h : HasRiemannIntegral f a b x) :
    DarbouxIntegrable f a b ∧ LowerIntegral f a b = x :=
  ⟨darbouxIffRiemann.mpr ⟨x,h⟩,(darbouxValues ⟨x,h⟩).2.trans (taggedValue h).2.symm⟩
abbrev TaggedCriterion := @exercise_7_2_6

theorem exercise_7_2_7 (hab : a < b) (h : MonotoneOn f (Icc a b)) :
    RiemannIntegrable f a b := by
  refine countableJumpsIntegrable hab ⟨max |f a| |f b|, fun x hx => abs_le_max_abs_abs ?_ ?_⟩
    h.countable_not_continuousWithinAt
  · exact h (left_mem_Icc.mpr hab.le) hx hx.1
  · exact h hx (right_mem_Icc.mpr hab.le) hx.2
abbrev IncreasingIntegrable := @exercise_7_2_7

end Abbott.UnderstandingAnalysis.Chapter07
