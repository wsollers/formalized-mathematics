import Tao.Analysis1.Chapter09.Monotone
import Tao.Analysis1.Chapter08.Families
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter08
open scoped Topology

-- 259:41-260:5 Choose an enumeration starting at index zero.
def exercise_9_8_5_list : ℕ ≃ ℚ := Classical.choice ListRationals
abbrev JumpEnumeration := exercise_9_8_5_list

def mass (i : ℕ) : ℝ := (2⁻¹ : ℝ)^i

variable (q : ℕ ≃ ℚ)

-- 260:5-7 The weight of a rational uses its unique index.
def exercise_9_8_5_g (r : ℚ) := mass (q.symm r)
abbrev RationalMass := exercise_9_8_5_g

-- 260:6-10 Transfer absolute geometric convergence from the list to the rational family.
theorem exercise_9_8_5_absolute :
    (∀ i, RationalMass q (q i) = mass i) ∧ Summable mass ∧ FamilyAbsolute (RationalMass q) := by
  have k : Summable mass := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact ⟨by simp [RationalMass,exercise_9_8_5_g],k,
    definition_8_2_4_iff.mpr (q.symm.summable_iff.mpr k)⟩
abbrev RationalMassSummable := exercise_9_8_5_absolute

-- 260:10-14 Accumulate the masses strictly to the left, excluding a possible atom at x.
def exercise_9_8_5_f (x : ℝ) := ∑' r : {r : ℚ | (r : ℝ) < x}, RationalMass q r
abbrev Staircase := exercise_9_8_5_f

def atom (x : ℝ) (i : ℕ) := if (q i : ℝ) < x then mass i else 0

-- 260:15-17 Each restricted family converges absolutely and agrees with the masked series.
theorem exercise_9_8_5_exists (x : ℝ) :
    FamilyAbsolute (fun r : {r : ℚ | (r : ℝ) < x} => RationalMass q r) ∧
    Summable (atom q x) ∧ Staircase q x = ∑' i, atom q x i := by
  have k := RationalMassSummable q
  refine ⟨definition_8_2_4_iff.mpr ((definition_8_2_4_iff.mp k.2.2).subtype _),?_,?_⟩
  · have e : atom q x = {i | (q i : ℝ) < x}.indicator mass := by
      funext i
      by_cases h : (q i : ℝ) < x <;> simp [atom, h, Set.indicator]
    rw [e]
    exact k.2.1.indicator _
  · rw [Staircase,exercise_9_8_5_f,tsum_subtype,← q.tsum_eq]
    simp [indicator,k.1,atom]
abbrev StaircaseSeries := exercise_9_8_5_exists

private theorem massPos (i : ℕ) : 0 < mass i := by unfold mass; positivity

private theorem atomBounds (x : ℝ) (i : ℕ) : 0 ≤ atom q x i ∧ atom q x i ≤ mass i := by
  unfold atom
  split <;> simp [(massPos i).le]

private theorem separatedAtom {x y : ℝ} (i : ℕ) (l : x ≤ (q i : ℝ)) (r : (q i : ℝ) < y) :
    Staircase q x + mass i ≤ Staircase q y := by
  have X := (StaircaseSeries q x).2
  have Y := (StaircaseSeries q y).2
  have h : ∀ j, 0 ≤ atom q y j - atom q x j := by
    intro j
    by_cases b : (q j : ℝ) < x
    · simp [atom,b,b.trans (l.trans_lt r)]
    · simpa [atom,b] using (atomBounds q y j).1
  have k := (Y.1.sub X.1).le_tsum i (fun j _ => h j)
  rw [Y.1.tsum_sub X.1] at k
  rw [X.2,Y.2]
  have u : mass i ≤ (∑' j, atom q y j) - ∑' j, atom q x j := by
    simpa [atom,r,l.not_gt] using k
  linarith

-- 260:18-19 Choose a rational strictly inside the gap using rational density.
theorem exercise_9_8_5_a_hint {x y : ℝ} (h : x < y) :
    ∃ i : ℕ, x < (q i : ℝ) ∧ (q i : ℝ) < y := by
  obtain ⟨r,l,u⟩ := Chapter05.DenseRationals x y h
  exact ⟨q.symm r,by simpa using l,by simpa using u⟩
abbrev AtomBetween := @exercise_9_8_5_a_hint

-- 260:18-19 A single intervening atom gives strict increase.
theorem exercise_9_8_5_a : StrictMono (Staircase q) := by
  intro x y h
  obtain ⟨i,l,u⟩ := exercise_9_8_5_a_hint q h
  exact (lt_add_of_pos_right _ (massPos i)).trans_le (separatedAtom q i l.le u)
abbrev StaircaseIncreasing := exercise_9_8_5_a

-- 260:20-23 On the right of the ith rational its entire weight has appeared.
theorem exercise_9_8_5_b_hint (i : ℕ) {x : ℝ} (h : (q i : ℝ) < x) :
    Staircase q (q i) + mass i ≤ Staircase q x := separatedAtom q i le_rfl h
abbrev RightAtomGap := @exercise_9_8_5_b_hint

-- 260:20-23 No continuity radius can avoid this right-hand jump.
theorem exercise_9_8_5_b (r : ℚ) : ¬ContinuousAt (Staircase q) (r : ℝ) := by
  obtain ⟨i,rfl⟩ := q.surjective r
  intro h
  obtain ⟨d,p,k⟩ := Metric.continuousAt_iff.mp h (mass i) (massPos i)
  have v := k (x := (q i : ℝ) + d/2) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at v
  linarith [exercise_9_8_5_b_hint q i (show (q i : ℝ) < (q i : ℝ) + d/2 by linarith)]
abbrev StaircaseRationalJump := exercise_9_8_5_b

-- 260:24-29 Include exactly those summands at or above the nth weight.
def exercise_9_8_5_c_truncation (n : ℕ) (x : ℝ) :=
  ∑' r : {r : ℚ | (r : ℝ) < x ∧ mass n ≤ RationalMass q r}, RationalMass q r
abbrev StairPrefix := exercise_9_8_5_c_truncation

-- 260:25-30 The threshold sum equals the finite prefix ending at index n.
theorem exercise_9_8_5_c_hint_prefix (n : ℕ) (x : ℝ) :
    StairPrefix q n x = ∑ i ∈ Finset.range (n+1), atom q x i := by
  rw [StairPrefix,exercise_9_8_5_c_truncation,tsum_subtype,← q.tsum_eq]
  have k (i : ℕ) : mass n ≤ RationalMass q (q i) ↔ i ≤ n := by
    rw [(RationalMassSummable q).1]
    exact pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · refine Finset.sum_congr rfl fun i m => ?_
    have l : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp m)
    by_cases h : (q i : ℝ) < x
    · rw [indicator_of_mem (show q i ∈ {r : ℚ | (r:ℝ) < x ∧ mass n ≤ RationalMass q r}
        from ⟨h,(k i).mpr l⟩),(RationalMassSummable q).1,atom,if_pos h]
    · simp [indicator,h,atom]
  · intro i m
    have l : ¬i ≤ n := fun h => m (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
    simp only [indicator,mem_setOf_eq,k,l,and_false,if_false]
abbrev StairThreshold := exercise_9_8_5_c_hint_prefix

-- 260:24-30 Finitely many strict comparisons are locally constant at each irrational.
theorem exercise_9_8_5_c_hint_continuity (n : ℕ) {x : ℝ} (h : Irrational x) :
    ContinuousAt (StairPrefix q n) x := by
  have t : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (n+1), atom q y i = atom q x i := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    rcases lt_or_gt_of_ne (show (q i : ℝ) ≠ x from fun e => h ⟨q i,e⟩) with l|l
    · filter_upwards [lt_mem_nhds l] with y k
      simp [atom,l,show (q i : ℝ) < y from k]
    · filter_upwards [gt_mem_nhds l] with y k
      simp [atom,l.not_gt,(show y < (q i : ℝ) from k).not_gt]
  apply (show ContinuousAt (fun _ : ℝ => StairPrefix q n x) x from continuousAt_const).congr_of_eventuallyEq
  filter_upwards [t] with y k
  rw [StairThreshold,StairThreshold]
  exact Finset.sum_congr rfl k
abbrev StairPrefixContinuous := @exercise_9_8_5_c_hint_continuity

-- 260:30-30 The omitted positive tail is bounded by the full geometric tail.
theorem exercise_9_8_5_c_hint_error (n : ℕ) (x : ℝ) :
    |Staircase q x - StairPrefix q n x| ≤ mass n := by
  obtain ⟨_,s,t⟩ := StaircaseSeries q x
  rw [t,StairThreshold,← s.sum_add_tsum_nat_add (n+1),add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun i => (atomBounds q x _).1)]
  have k := ((summable_nat_add_iff (n+1)).mpr s).tsum_le_tsum
    (fun i => (atomBounds q x (i+(n+1))).2)
    ((summable_nat_add_iff (n+1)).mpr (RationalMassSummable q).2.1)
  refine k.trans (le_of_eq ?_)
  simp only [mass,pow_add,pow_one,tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)]
  ring
abbrev StairTailBound := exercise_9_8_5_c_hint_error

-- 260:24-30 Use a common truncation for both values and allocate the tolerance in thirds.
theorem exercise_9_8_5_c {x : ℝ} (h : Irrational x) : ContinuousAt (Staircase q) x := by
  apply Metric.continuousAt_iff.mpr
  intro e p
  have t : Tendsto mass atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,k⟩ := (t.eventually (gt_mem_nhds (show 0 < e/3 by linarith))).exists
  obtain ⟨d,r,v⟩ := Metric.continuousAt_iff.mp (exercise_9_8_5_c_hint_continuity q n h)
    (e/3) (by linarith)
  refine ⟨d,r,fun {y} l => ?_⟩
  have u := v l
  rw [Real.dist_eq,abs_lt] at u ⊢
  constructor <;> linarith [abs_le.mp (StairTailBound q n x),abs_le.mp (StairTailBound q n y)]
abbrev StaircaseIrrationalContinuity := @exercise_9_8_5_c

-- 259:41-260:30 The specified series gives one strictly increasing example with exactly these points.
theorem exercise_9_8_5 : ∃ f : ℝ → ℝ, StrictMono f ∧ ∀ x, ContinuousAt f x ↔ Irrational x := by
  refine ⟨Staircase JumpEnumeration,StaircaseIncreasing _,fun x => ⟨?_,exercise_9_8_5_c _⟩⟩
  rintro h ⟨r,rfl⟩
  exact StaircaseRationalJump JumpEnumeration r h
abbrev DenseJumps := exercise_9_8_5

end Tao.Analysis1.Chapter09
