import Abbott.UnderstandingAnalysis.Chapter01.Exercises14B
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Logic.Denumerable

/-! Section 1.5. Abbott uses “countable” for countably infinite sets. -/
namespace Abbott.UnderstandingAnalysis.Chapter01

 theorem definition_1_5_1 {α β : Type*} (f : α → β) :
    (Function.Injective f ↔ ∀ a b, a ≠ b → f a ≠ f b) ∧
    (Function.Surjective f ↔ ∀ b, ∃ a, f a = b) :=
  ⟨definition_P025L026 f, Iff.rfl⟩
abbrev InjectivityAndSurjectivity := @definition_1_5_1

theorem theorem_P038L044 {α β : Type*} (f : α → β) :
    Function.Bijective f ↔ Function.Injective f ∧ Function.Surjective f := Iff.rfl
abbrev BijectionMeansInjectiveAndSurjective := @theorem_P038L044

theorem definition_1_5_2 (α β : Type*) :
    Nonempty (α ≃ β) ↔ ∃ f : α → β, Function.Bijective f := by
  constructor
  · rintro ⟨e⟩; exact ⟨e, e.bijective⟩
  · rintro ⟨f, hf⟩; exact ⟨Equiv.ofBijective f hf⟩
abbrev EqualCardinalityMeansBijection := definition_1_5_2

def PositiveEvenNaturals : Set ℕ+ := Set.range (fun n : ℕ+ => 2 * n)

theorem example_1_5_3_i :
    Function.Bijective (fun n : ℕ+ => (⟨2 * n, ⟨n, rfl⟩⟩ : PositiveEvenNaturals)) := by
  constructor
  · intro a b h
    have h' := congrArg (fun x : PositiveEvenNaturals => (x.val : ℕ)) h
    change 2 * (a : ℕ) = 2 * (b : ℕ) at h'
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by decide) h')
  · rintro ⟨e, n, rfl⟩; exact ⟨n, rfl⟩
abbrev DoublingBijectionToPositiveEvens := example_1_5_3_i

theorem theorem_P039L038 : PositiveEvenNaturals ⊂ Set.univ := by
  apply Set.ssubset_univ_iff.mpr
  intro he
  have hm : (1 : ℕ+) ∈ PositiveEvenNaturals := he.symm ▸ Set.mem_univ 1
  obtain ⟨n, hn⟩ := hm
  have h := congrArg (fun n : ℕ+ => (n : ℕ)) hn
  change 2 * (n : ℕ) = 1 at h
  omega
abbrev PositiveEvensAreProperSubset := theorem_P039L038

theorem example_1_5_3_ii : Function.Bijective PositiveNaturalsIntegerEquivalence :=
  PositiveNaturalsIntegerEquivalence.bijective
abbrev IntegersEnumeratedByPositiveNaturals := example_1_5_3_ii

def definition_1_5_5 (α : Type*) : Prop := Nonempty (ℕ+ ≃ α)
abbrev AbbottCountable := definition_1_5_5

theorem AbbottCountableBridge (α : Type*) :
    AbbottCountable α ↔ Countable α ∧ Infinite α := by
  constructor
  · rintro ⟨e⟩
    exact ⟨Function.Injective.countable e.symm.injective,
      Infinite.of_injective e e.injective⟩
  · rintro ⟨hc, hi⟩
    exact nonempty_equiv_of_countable

theorem definition_P039L096 (α : Type*) :
    Uncountable α ↔ Infinite α ∧ ¬ AbbottCountable α := by
  constructor
  · intro h
    haveI := h
    exact ⟨inferInstance, fun hc => not_countable ((AbbottCountableBridge α).1 hc).1⟩
  · rintro ⟨hi, hc⟩
    apply not_countable_iff.mp
    intro h
    exact hc ((AbbottCountableBridge α).2 ⟨h, hi⟩)
abbrev AbbottUncountableAgreesWithMathlib := definition_P039L096

theorem theorem_1_5_6_i : AbbottCountable ℚ :=
  (AbbottCountableBridge ℚ).2 ⟨inferInstance, inferInstance⟩
abbrev RationalsAreCountablyInfinite := theorem_1_5_6_i

theorem theorem_1_5_6_ii : ¬ Countable ℝ := not_countable
abbrev RealsAreUncountable := theorem_1_5_6_ii

theorem theorem_P042L020 {α : Type*} (A B : Set α) (hAB : B ⊆ A)
    (hA : AbbottCountable A) : B.Finite ∨ AbbottCountable B := by
  have hc : A.Countable := (AbbottCountableBridge A).1 hA |>.1
  have hb := hc.mono hAB
  rcases B.finite_or_infinite with hf | hi
  · exact Or.inl hf
  · exact Or.inr ((AbbottCountableBridge B).2 ⟨hb, hi.to_subtype⟩)
abbrev CountableSubsetFiniteOrCountablyInfinite := @theorem_P042L020

theorem theorem_1_5_7 {α : Type*} (A B : Set α) (hAB : B ⊆ A)
    (hA : AbbottCountable A) : B.Finite ∨ AbbottCountable B :=
  theorem_P042L020 A B hAB hA
abbrev SubsetOfCountableSet := @theorem_1_5_7

theorem CountableInfiniteUnion {α ι : Type*} [Countable ι] [Nonempty ι]
    (A : ι → Set α) (hA : ∀ i, AbbottCountable (A i)) :
    AbbottCountable (⋃ i, A i) := by
  apply (AbbottCountableBridge _).2
  constructor
  · exact Set.countable_iUnion (fun i => ((AbbottCountableBridge _).1 (hA i)).1)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hi : (A i).Infinite := Set.infinite_coe_iff.mp
      ((AbbottCountableBridge _).1 (hA i)).2
    exact (hi.mono (Set.subset_iUnion A i)).to_subtype

theorem theorem_1_5_8_i {α : Type*} (n : ℕ+) (A : Fin n → Set α)
    (hA : ∀ i, AbbottCountable (A i)) : AbbottCountable (⋃ i, A i) := by
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  exact CountableInfiniteUnion A hA
abbrev FiniteUnionOfCountablyInfiniteSets := @theorem_1_5_8_i

theorem theorem_1_5_8_ii {α : Type*} (A : ℕ+ → Set α)
    (hA : ∀ i, AbbottCountable (A i)) : AbbottCountable (⋃ i, A i) :=
  CountableInfiniteUnion A hA
abbrev CountableUnionOfCountablyInfiniteSets := @theorem_1_5_8_ii

theorem theorem_P042L026 : ¬ ({x : ℝ | Irrational x} : Set ℝ).Countable := by
  intro h
  have hq : (Set.range (fun q : ℚ => (q : ℝ))).Countable := Set.countable_range _
  have he : Set.range (fun q : ℚ => (q : ℝ)) ∪ {x : ℝ | Irrational x} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_cases hx : Irrational x
    · exact Or.inr hx
    · exact Or.inl (by simpa only [Irrational, not_not, Set.mem_range] using hx)
  have hu := hq.union h
  rw [he, Set.countable_univ_iff] at hu
  exact theorem_1_5_6_ii hu
abbrev IrrationalsAreUncountable := theorem_P042L026

noncomputable def IntervalRealMap (x : Set.Ioo (-1 : ℝ) 1) : ℝ :=
  x.val / (x.val ^ 2 - 1)

theorem IntervalRealMapInjective : Function.Injective IntervalRealMap := by
  intro x y h
  have hx : x.val ^ 2 < 1 := by nlinarith [x.property.1, x.property.2]
  have hy : y.val ^ 2 < 1 := by nlinarith [y.property.1, y.property.2]
  have hx0 : x.val ^ 2 - 1 ≠ 0 := by linarith
  have hy0 : y.val ^ 2 - 1 ≠ 0 := by linarith
  have he := (div_eq_div_iff hx0 hy0).mp h
  have hp : 0 < 1 + x.val * y.val := by
    nlinarith [sq_nonneg (x.val + y.val)]
  have hf : (x.val - y.val) * (1 + x.val * y.val) = 0 := by nlinarith [he]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (ne_of_gt hp)))

theorem IntervalRealMapSurjective : Function.Surjective IntervalRealMap := by
  intro y
  let s := Real.sqrt (1 + 4 * y ^ 2)
  have hs : s ^ 2 = 1 + 4 * y ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := by nlinarith
  have hden : 0 < 1 + s := by linarith
  have hlow : -(1 + s) < -2 * y := by nlinarith
  have hhigh : -2 * y < 1 + s := by nlinarith
  let x : Set.Ioo (-1 : ℝ) 1 := ⟨-2 * y / (1+s), by
    constructor
    · exact (lt_div_iff₀ hden).2 (by linarith)
    · exact (div_lt_iff₀ hden).2 (by linarith)⟩
  refine ⟨x, ?_⟩
  have hx : x.val ^ 2 < 1 := by nlinarith [x.property.1, x.property.2]
  apply (div_eq_iff (show x.val ^ 2 - 1 ≠ 0 by linarith)).2
  change -2 * y / (1+s) = y * ((-2 * y / (1+s)) ^ 2 - 1)
  field_simp
  nlinarith [congrArg (fun z : ℝ => y * z) hs]

theorem example_1_5_4 : Function.Bijective IntervalRealMap :=
  ⟨IntervalRealMapInjective, IntervalRealMapSurjective⟩
abbrev IntervalRationalFunctionBijection := example_1_5_4

theorem theorem_P039L046 (k : ℕ) :
    PositiveNaturalsIntegerEquivalence ⟨2 * k + 1, by omega⟩ = (k : ℤ) ∧
    PositiveNaturalsIntegerEquivalence ⟨2 * k + 2, by omega⟩ = -(k + 1 : ℤ) := by
  constructor
  · apply Equiv.intEquivNat.injective
    change Equiv.intEquivNat (Equiv.intEquivNat.symm _) = _
    rw [Equiv.apply_symm_apply]
    change 2 * k + 1 - 1 = 2 * k
    omega
  · apply Equiv.intEquivNat.injective
    change Equiv.intEquivNat (Equiv.intEquivNat.symm _) = _
    rw [Equiv.apply_symm_apply]
    change 2 * k + 2 - 1 = 2 * k + 1
    omega
abbrev IntegerEnumerationOddAndEvenFormula := theorem_P039L046

theorem theorem_P039L092 (a b : ℝ) (h : a < b) :
    Nonempty (Set.Ioo a b ≃ ℝ) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_Ioo_real h, Cardinal.mk_real]
abbrev OpenIntervalsHaveRealCardinality := theorem_P039L092

theorem theorem_P040L010 : AbbottCountable PositiveEvenNaturals ∧ AbbottCountable ℤ :=
  ⟨⟨Equiv.ofBijective _ example_1_5_3_i⟩, ⟨PositiveNaturalsIntegerEquivalence⟩⟩
abbrev PositiveEvensAndIntegersAreCountable := theorem_P040L010

theorem theorem_P041L126 (a b x : ℝ) (hab : a < b) :
    ∃ c d : ℝ, c < d ∧ Set.Icc c d ⊆ Set.Icc a b ∧ x ∉ Set.Icc c d := by
  by_cases hx : x ≤ (a+b)/2
  · refine ⟨(a+3*b)/4, b, by linarith, ?_, ?_⟩
    · intro z hz; exact ⟨by linarith [hz.1], hz.2⟩
    · intro h; linarith [h.1]
  · refine ⟨a, (3*a+b)/4, by linarith, ?_, ?_⟩
    · intro z hz; exact ⟨hz.1, by linarith [hz.2]⟩
    · intro h; linarith [h.2]
abbrev SmallerClosedIntervalAvoidingPoint := theorem_P041L126

theorem theorem_P041L157 (x : ℕ+ → ℝ) (I : ℕ+ → Set ℝ)
    (h : ∀ n, x n ∉ I n) : ∀ n, x n ∉ ⋂ k, I k := by
  intro n hn
  exact h n (Set.mem_iInter.mp hn n)
abbrev ListedPointsAvoidTotalIntersection := theorem_P041L157

theorem theorem_P042L005 (x : ℕ+ → ℝ) (hx : Function.Surjective x)
    (I : ℕ+ → Set ℝ) (h : ∀ n, x n ∉ I n) : (⋂ n, I n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨n, rfl⟩ := hx y
  exact theorem_P041L157 x I h n hy
abbrev SurjectiveListMakesAvoidingIntersectionEmpty := theorem_P042L005

theorem theorem_P042L014 (x a b : ℕ+ → ℝ) (hab : ∀ n, a n ≤ b n)
    (hnest : Antitone (fun n => Set.Icc (a n) (b n)))
    (havoid : ∀ n, x n ∉ Set.Icc (a n) (b n)) : ¬ Function.Surjective x := by
  intro hx
  have he := theorem_P042L005 x hx (fun n => Set.Icc (a n) (b n)) havoid
  have hn := theorem_1_4_1 a b hab hnest
  rw [he] at hn
  exact Set.not_nonempty_empty hn
abbrev NestedIntervalsRefuteEnumeration := theorem_P042L014

end Abbott.UnderstandingAnalysis.Chapter01
