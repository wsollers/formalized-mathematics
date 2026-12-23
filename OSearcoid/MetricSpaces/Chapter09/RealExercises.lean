import OSearcoid.MetricSpaces.Chapter09.Examples
import OSearcoid.MetricSpaces.Chapter09.Unions
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Metric Filter Bornology Chapter02 Chapter07
open scoped ENNReal Topology

theorem exercise_9_3_i : UniformContinuousOn (fun x : ℝ => (1+x^2)⁻¹) (Icc (-1) 1) := by
  have denominator : Continuous (fun x : ℝ => 1+x^2) :=
    continuous_const.add (continuous_id.pow 2)
  exact p165_l29 isCompact_Icc (denominator.inv₀
    (fun x => (show 0 < 1+x^2 by positivity).ne')).continuousOn
abbrev InverseOnePlusSquareIsUniformOnTheClosedSymmetricInterval := exercise_9_3_i

theorem exercise_9_3_ii : UniformContinuous (fun x : ℝ => (1+x^4)⁻¹) := by
  have continuous : Continuous (fun x : ℝ => (1+x^4)⁻¹) :=
    (continuous_const.add (continuous_id.pow 4)).inv₀ (fun x =>
      (show 0 < 1+x^4 by positivity).ne')
  have escapes : Tendsto (fun x : ℝ => x^4) (cocompact ℝ) atTop := by
    simpa [Function.comp_def, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using
      (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  have denominator : Tendsto (fun x : ℝ => 1+x^4) (cocompact ℝ) atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one) escapes
  exact continuous.uniformContinuous_of_tendsto_cocompact (tendsto_inv_atTop_zero.comp denominator)
abbrev InverseOnePlusFourthPowerIsUniformOnTheLine := exercise_9_3_ii

theorem exercise_9_3_iii : ¬ UniformContinuousOn (fun x : ℝ => x/(1-x)^2) (Ioi 1) := by
  intro uniform
  obtain ⟨δ, positive, controls⟩ := definition_9_1_1.mp uniform 1 zero_lt_one
  obtain ⟨t, above, small⟩ := exists_between (lt_min positive (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨near, bounded⟩ := lt_min_iff.mp small
  have close := controls (1+t) (by show (1:ℝ) < _; linarith)
    (1+2*t) (by show (1:ℝ) < _; linarith) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at close
  have impossible := close.2
  rw [show (1:ℝ)-(1+t) = -t by ring, show (1:ℝ)-(1+2*t) = -(2*t) by ring,
    neg_sq, neg_sq] at impossible
  field_simp at impossible
  nlinarith
abbrev TheDoublePoleDestroysUniformityOnTheRightRay := exercise_9_3_iii

def spacedInterval (n : ℕ) := Icc (2*((n:ℝ)+1)) (2*((n:ℝ)+1)+1)
def spacedUnion := ⋃ n, spacedInterval n

theorem p303_l62 (n : ℕ) : IsClosed (spacedInterval n) ∧
    (spacedInterval n).Nonempty ∧ UniformContinuousOn (fun x => x^2) (spacedInterval n) :=
  ⟨isClosed_Icc, nonempty_Icc.mpr (lt_add_one _).le, p165_l29 isCompact_Icc (by fun_prop)⟩
abbrev SquaringIsUniformOnEachSpacedUnitInterval := p303_l62

theorem exercise_9_4 : (range spacedInterval).Infinite ∧
    (∀ n, IsClosed (spacedInterval n) ∧ UniformContinuousOn (fun x => x^2) (spacedInterval n)) ∧
    (∀ n m, n ≠ m → 1 ≤ SetDistance (spacedInterval n) (spacedInterval m)) ∧
    ¬ UniformContinuousOn (fun x => x^2) spacedUnion := by
  have apart {n m : ℕ} (order : n < m) {x y : ℝ}
      (first : x ∈ spacedInterval n) (last : y ∈ spacedInterval m) : 1 ≤ y-x := by
    have indices : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt order
    linarith [first.2, last.1]
  have separation (n m : ℕ) (different : n ≠ m) : 1 ≤ SetDistance (spacedInterval n)
      (spacedInterval m) := by
    refine le_iInf₂ fun x first => le_iInf₂ fun y last => ?_
    rw [edist_dist, ← ENNReal.ofReal_one, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rcases lt_or_gt_of_ne different with order | order
    · rw [abs_sub_comm]; exact (apart order first last).trans (le_abs_self _)
    exact (apart order last first).trans (le_abs_self _)
  have injective : Function.Injective spacedInterval := by
    intro n m same
    by_contra different
    obtain ⟨x, inside⟩ := (p303_l62 n).2.1
    have conflict := separation n m different
    rw [← same, example_2_7_3_inter (A := spacedInterval n) (B := spacedInterval n)
      ⟨x, inside, inside⟩] at conflict
    norm_num at conflict
  refine ⟨infinite_range_of_injective injective, fun n => ⟨(p303_l62 n).1, (p303_l62 n).2.2⟩,
    separation, fun uniform => ?_⟩
  obtain ⟨δ, radius, bound⟩ := definition_9_1_1.mp uniform 1 zero_lt_one
  obtain ⟨t, positive, small⟩ := exists_between (lt_min radius zero_lt_one)
  obtain ⟨near, below⟩ := lt_min_iff.mp small
  obtain ⟨n, large⟩ := exists_nat_gt (1/t)
  let x := 2*((n:ℝ)+1)
  have first : x ∈ spacedUnion := mem_iUnion.mpr ⟨n, le_rfl, (lt_add_one x).le⟩
  have second : x+t ∈ spacedUnion := mem_iUnion.mpr ⟨n, le_add_of_nonneg_right positive.le,
    add_le_add le_rfl below.le⟩
  have close := bound (x+t) second x first (by simpa [Real.dist_eq, abs_of_pos positive] using near)
  rw [Real.dist_eq, abs_lt] at close
  unfold x at close
  nlinarith [(div_lt_iff₀ positive).mp large]
abbrev InfinitelyManyClosedUnitSeparatedPiecesNeedNotGlueUniformly := exercise_9_4

theorem p175_l19 (A : Set ℝ) (member : A ∈ range spacedInterval) :
    A ∩ closure (⋃₀ (range spacedInterval \ {A})) = ∅ := by
  obtain ⟨n, rfl⟩ := member
  apply eq_empty_of_forall_notMem
  rintro x ⟨inside, adherent⟩
  obtain ⟨y, ⟨B, ⟨⟨m, rfl⟩, other⟩, belongs⟩, near⟩ :=
    Metric.mem_closure_iff.mp adherent 1 zero_lt_one
  have different : n ≠ m := fun same => other (by rw [same]; rfl)
  have apart := (exercise_9_4.2.2.1 n m different).trans (setDistance_le inside belongs)
  rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at apart
  exact near.not_ge apart
abbrev EachSpacedPieceMissesTheClosureOfTheRest := p175_l19

theorem p179_l32_counterexample : definition_7_11_2 ℝ ∧ IsBounded principalBranch ∧
    ContinuousOn Real.tan principalBranch ∧ ¬ UniformContinuousOn Real.tan principalBranch :=
  ⟨example_7_11_3, example_9_2_3.1.isBounded, example_9_1_9⟩
abbrev MereRelativeContinuityOnABoundedPartOfAProperSpaceDoesNotSuffice :=
  p179_l32_counterexample

def shortInterval (n : ℕ) :=
  Icc ((n:ℝ)+1) (((n:ℝ)+1) + 1/((n:ℝ)+1)^2)

theorem exercise_9_5 : UniformContinuousOn (fun x => x^2) (⋃ n, shortInterval n) := by
  apply definition_9_1_1.mpr
  intro ε positive
  let cutoff := max 2 (4/ε)
  have high : 2 ≤ cutoff := le_max_left _ _
  have compact : UniformContinuousOn (fun x : ℝ => x^2) (Icc 0 (cutoff+2)) :=
    p165_l29 isCompact_Icc (by fun_prop)
  obtain ⟨r, radius, control⟩ := definition_9_1_1.mp compact ε positive
  have ordered (x : ℝ) (first : x ∈ ⋃ n, shortInterval n) (y : ℝ)
      (second : y ∈ ⋃ n, shortInterval n) (order : x ≤ y)
      (near : dist x y < min r (1/2)) : dist (x^2) (y^2) < ε := by
    obtain ⟨n, left, right⟩ := mem_iUnion.mp first
    obtain ⟨m, start, finish⟩ := mem_iUnion.mp second
    let a := (n:ℝ)+1
    have lower : 1 ≤ a := by unfold a; simp
    have above : 0 < a := zero_lt_one.trans_le lower
    have width : 1/a^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    change a ≤ x at left
    change x ≤ a+1/a^2 at right
    have gap : y-x < 1/2 := by
      have small := (lt_min_iff.mp near).2
      rwa [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr order)] at small
    by_cases low : a ≤ cutoff
    · exact control x ⟨by linarith, by linarith⟩ y ⟨by linarith, by linarith⟩
        (lt_min_iff.mp near).1
    have late : cutoff < a := lt_of_not_ge low
    by_cases equal : x = y
    · simpa [equal] using positive
    have same : n = m := by
      rcases lt_trichotomy n m with earlier | same | later
      · have next : a+1 ≤ (m:ℝ)+1 := by
          have offset : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt earlier
          exact add_le_add offset le_rfl
        have narrow : 1/a^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        linarith
      · exact same
      have previous : (m:ℝ)+1+1 ≤ a := by
        have offset : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt later
        exact add_le_add offset le_rfl
      have narrow : 1/((m:ℝ)+1)^2 ≤ 1 :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      exact (equal (by linarith)).elim
    subst m
    change y ≤ a+1/a^2 at finish
    have escape := (div_lt_iff₀ positive).mp ((le_max_right 2 (4/ε)).trans_lt late)
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (by nlinarith : 0 ≤ y^2-x^2), sq_sub_sq]
    calc
      (y+x)*(y-x) ≤ (4*a)*(1/a^2) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 4/a := by field_simp
      _ < ε := (div_lt_iff₀ above).mpr (by linarith)
  refine ⟨min r (1/2), lt_min radius (by norm_num), fun x first y second near => ?_⟩
  rcases le_total x y with order | order
  · exact ordered x first y second order near
  rw [dist_comm] at near ⊢
  exact ordered y second x first order near
abbrev SquaringIsUniformAlongReciprocalSquareLengthIntervals := exercise_9_5

end OSearcoid.MetricSpaces.Chapter09
