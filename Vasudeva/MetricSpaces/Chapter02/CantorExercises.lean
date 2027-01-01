import Vasudeva.MetricSpaces.Chapter02.Intervals
import Vasudeva.MetricSpaces.Chapter02.Category
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set

private lemma scaledCantor {x : ℝ} (inside : x ∈ cantorSet) (n : ℕ) :
    ∃ j : ℤ, ∃ y ∈ cantorSet, 3^n * x = (j : ℝ) + y := by
  induction n with
  | zero => exact ⟨0, x, inside, by simp⟩
  | succ n earlier =>
    obtain ⟨j, y, member, equality⟩ := earlier
    rw [cantorSet_eq_union_halves] at member
    rcases member with ⟨z, belongs, rfl⟩ | ⟨z, belongs, rfl⟩
    · refine ⟨3*j, z, belongs, ?_⟩
      push_cast; rw [pow_succ]; linarith
    · refine ⟨3*j+2, z, belongs, ?_⟩
      push_cast; rw [pow_succ]; linarith

def ternaryGap (k : ℤ) (n : ℕ) :=
  Ioo ((3*(k : ℝ)+1)/3^(n+1)) ((3*(k : ℝ)+2)/3^(n+1))

theorem equation_2_3 (k : ℤ) (n : ℕ) : Disjoint (ternaryGap k n) cantorSet := by
  apply disjoint_left.mpr
  intro x within member
  obtain ⟨j, y, inside, equality⟩ := scaledCantor member n
  have left := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3^(n+1))).mp within.1
  have right := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3^(n+1))).mp within.2
  rw [pow_succ] at left right
  obtain ⟨lower, upper⟩ := cantorSet_subset_unitInterval inside
  have same : j = k := by
    rcases lt_trichotomy j k with less | equal | greater
    · have gap : (j : ℝ)+1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt less
      linarith
    · exact equal
    · have gap : (k : ℝ)+1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt greater
      linarith
  subst j
  rw [cantorSet_eq_union_halves] at inside
  rcases inside with ⟨z, belongs, rfl⟩ | ⟨z, belongs, rfl⟩
  · linarith [(cantorSet_subset_unitInterval belongs).2]
  · linarith [(cantorSet_subset_unitInterval belongs).1]
abbrev CantorAvoidsMiddleThirds := equation_2_3

theorem p108_l30_counterexample (k n : ℕ) :
    ¬ternaryGap k n ⊆ Ioo (-2 : ℝ) (-1) := by
  let t := (3*(k : ℝ)+3/2) / 3^(n+1)
  have inside : t ∈ ternaryGap k n := by
    unfold t ternaryGap
    push_cast
    exact ⟨div_lt_div_of_pos_right (by linarith) (by positivity),
      div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  intro fits
  have positive : 0 < t := by unfold t; positivity
  linarith [(fits inside).2]
abbrev PositiveIndexGapException := p108_l30_counterexample

-- `k : ℤ` because of Errata Vasudeva-022.
theorem p108_l30_corrected {a b : ℝ} (n : ℕ) (small : (1/3 : ℝ)^(n+1) < (b-a)/6) :
    ∃ k : ℤ, (ternaryGap k n).Nonempty ∧ ternaryGap k n ⊆ Ioo a b := by
  rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by norm_num), pow_succ] at small
  let j := ⌊a*3^n⌋
  have lower : (j : ℝ) ≤ a*3^n := Int.floor_le _
  have upper : a*3^n < (j : ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨j+1, nonempty_Ioo.mpr (div_lt_div_of_pos_right (by linarith) (by positivity)), ?_⟩
  intro x inside
  have left := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3^(n+1))).mp inside.1
  have right := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3^(n+1))).mp inside.2
  push_cast at left right
  rw [pow_succ] at left right
  constructor <;> apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ 3^n) <;> linarith
abbrev IntegerIndexedGapPlacement := @p108_l30_corrected

theorem exercise_2_5_16 : IsNowhereDense cantorSet := by
  rw [isClosed_cantorSet.isNowhereDense_iff]
  apply eq_empty_of_forall_notMem
  intro x member
  obtain ⟨r, positive, fits⟩ := (definition_2_1_12 _ _).mp member
  rw [Real.ball_eq_Ioo] at fits
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one
    (show 0 < ((x+r)-(x-r))/6 by linarith) (by norm_num : (1/3 : ℝ) < 1)
  obtain ⟨k, ⟨y, inside⟩, contained⟩ := p108_l30_corrected (a := x-r) (b := x+r) n
    (by rw [pow_succ]; linarith [show (0 : ℝ) < (1/3 : ℝ)^n by positivity])
  exact disjoint_left.mp (equation_2_3 k n) inside (fits (contained inside))
abbrev CantorNowhereDense := exercise_2_5_16

def DerivativeChain (F : ℕ → ℝ → ℝ) (n : ℕ) :=
  ∀ i < n, ∀ x ∈ segment, HasDerivWithinAt (F i) (F (i+1) x) segment x

theorem exercise_2_5_18_uniform (n : ℕ) (F : ℕ → ℝ → ℝ) (chain : DerivativeChain F n)
    (flat : ∀ x ∈ segment, F n x = 0) :
    ∃ c : ℕ → ℝ, ∀ x ∈ segment, F 0 x = ∑ i ∈ Finset.range n, c i * x^i := by
  induction n generalizing F with
  | zero => exact ⟨fun _ => 0, fun x inside => by simpa using flat x inside⟩
  | succ n earlier =>
    obtain ⟨c, formula⟩ := earlier (fun i => F (i+1))
      (fun i small => chain (i+1) (Nat.succ_lt_succ small)) flat
    let d : ℕ → ℝ := fun i => c i / ((i : ℝ)+1)
    let P := fun x : ℝ => F 0 0 + ∑ i ∈ Finset.range n, d i * x^(i+1)
    have derivative (x : ℝ) (inside : x ∈ segment) : HasDerivAt P (F 1 x) x := by
      have term (i : ℕ) (_ : i ∈ Finset.range n) :
          HasDerivAt (fun t : ℝ => d i * t^(i+1)) (c i * x^i) x := by
        apply ((hasDerivAt_pow (i+1) x).const_mul (d i)).congr_deriv
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, d]
        field_simp
      rw [formula x inside]
      exact (HasDerivAt.fun_sum term).const_add _
    have agrees : ∀ x ∈ segment, F 0 x = P x := by
      apply eq_of_derivWithin_eq
      · exact fun x inside => (chain 0 (by omega) x inside).differentiableWithinAt
      · exact fun x inside => (derivative x inside).differentiableAt.differentiableWithinAt
      · intro x interiorPoint
        have inside := mem_Icc_of_Ico interiorPoint
        have unique := uniqueDiffOn_Icc_zero_one x inside
        exact ((chain 0 (by omega) x inside).derivWithin unique).trans
          ((derivative x inside).hasDerivWithinAt.derivWithin unique).symm
      · simp [P]
    refine ⟨fun i => Nat.casesOn i (F 0 0) d, fun x inside => ?_⟩
    rw [agrees x inside, Finset.sum_range_succ']
    simp [P, add_comm]
abbrev VanishingDerivativePolynomial := exercise_2_5_18_uniform

theorem p108_l51 {F : ℕ → ℝ → ℝ} (chain : ∀ n, DerivativeChain F n)
    (flat : ∀ x ∈ segment, ∃ n, F n x = 0) :
    Dense (⋃ n : ℕ, interior {x : segment | F n x = 0}) := by
  apply dense_iUnion_interior_of_closed
  · intro n
    have regular : ContinuousOn (F n) segment :=
      fun x inside => (chain (n+1) n (by omega) x inside).continuousWithinAt
    exact isClosed_eq (continuousOn_iff_continuous_restrict.mp regular) continuous_const
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr (flat x x.property)
abbrev DenseLocalVanishingOrders := @p108_l51
end Vasudeva.MetricSpaces.Chapter02
