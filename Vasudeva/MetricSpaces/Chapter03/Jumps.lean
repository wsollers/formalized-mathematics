import Vasudeva.MetricSpaces.Chapter03.Examples
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.IsLUB

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology

def mass (n : ℕ) : ℝ := (1/2 : ℝ) ^ (n+1)
def belowMass (r : ℕ → ℝ) (x : ℝ) (n : ℕ) := if r n < x then mass n else 0
def throughMass (r : ℕ → ℝ) (x : ℝ) (n : ℕ) := if r n ≤ x then mass n else 0
def staircase (r : ℕ → ℝ) (x : ℝ) := ∑' n, belowMass r x n
def rightValue (r : ℕ → ℝ) (x : ℝ) := ∑' n, throughMass r x n
def irrationalSegment := {x : ℝ | x ∈ Icc 0 1 ∧ Irrational x}
def enumerates (r : ℕ → ℝ) := range r = {x | x ∈ Icc 0 1 ∧ ¬Irrational x}

lemma massPositive (n : ℕ) : 0 < mass n := by unfold mass; positivity
lemma massSum : Summable mass :=
  (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))

variable (r : ℕ → ℝ)
lemma belowBound (x : ℝ) (n : ℕ) : ‖belowMass r x n‖ ≤ mass n := by
  unfold belowMass
  split <;> simp [Real.norm_eq_abs, abs_of_pos (massPositive n), (massPositive n).le]

-- 118:42-48 The strict cumulative sum converges absolutely and increases weakly.
theorem example_3_2_5_iii_sum :
    (∀ x, Summable (belowMass r x)) ∧ Monotone (staircase r) := by
  have sums := fun x => massSum.of_norm_bounded (belowBound r x)
  refine ⟨sums, fun x y order => Summable.tsum_le_tsum ?_ (sums x) (sums y)⟩
  intro n
  unfold belowMass
  split_ifs <;> first | exact le_rfl | exact (massPositive _).le | grind
abbrev IncreasingCumulativeMass := example_3_2_5_iii_sum

-- 118:49-61 The left limit excludes the atom at the center.
theorem example_3_2_5_iii_left (c : ℝ) :
    Tendsto (staircase r) (𝓝[<] c) (𝓝 (staircase r c)) := by
  apply tendsto_tsum_of_dominated_convergence (f := belowMass r) (g := belowMass r c)
    massSum _ (Eventually.of_forall (belowBound r))
  intro n
  apply tendsto_const_nhds.congr'
  by_cases earlier : r n < c
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds earlier)] with x later
    simp [belowMass, earlier, show r n < x from later]
  filter_upwards [self_mem_nhdsWithin] with x before
  simp [belowMass, earlier, show ¬r n < x from fun less => earlier (less.trans before)]
abbrev LeftLimitExcludesAtom := example_3_2_5_iii_left

-- 118:61-78 The right limit includes the atom and is strictly larger exactly at atoms.
theorem example_3_2_5_iii_right (c : ℝ) :
    Tendsto (staircase r) (𝓝[>] c) (𝓝 (rightValue r c)) ∧
    (c ∈ range r → staircase r c < rightValue r c) ∧
    (c ∉ range r → staircase r c = rightValue r c) := by
  refine ⟨?_, ?_, ?_⟩
  · apply tendsto_tsum_of_dominated_convergence (f := belowMass r) (g := throughMass r c)
      massSum _ (Eventually.of_forall (belowBound r))
    intro n
    apply tendsto_const_nhds.congr'
    by_cases earlier : r n ≤ c
    · filter_upwards [self_mem_nhdsWithin] with x later
      simp [belowMass, throughMass, earlier, show r n < x from earlier.trans_lt later]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge earlier))] with x before
    simp [belowMass, throughMass, earlier, (show x < r n from before).not_gt]
  · rintro ⟨k, rfl⟩
    apply Summable.tsum_lt_tsum (i := k) _ _ ((example_3_2_5_iii_sum r).1 _)
    · apply massSum.of_norm_bounded
      intro n
      unfold throughMass
      split <;> simp [Real.norm_eq_abs, (massPositive n).le, abs_of_pos (massPositive n)]
    · intro n
      unfold belowMass throughMass
      split_ifs <;> first | exact le_rfl | exact (massPositive _).le | grind
    · simp [belowMass, throughMass, massPositive]
  · intro missing
    apply tsum_congr
    intro n
    have different : r n ≠ c := fun equal => missing ⟨n, equal⟩
    simp [belowMass, throughMass, le_iff_lt_or_eq, different]
abbrev RightLimitIncludesAtom := example_3_2_5_iii_right

-- 118:80-83 The irrational restriction is continuous and dense in the unit segment.
theorem example_3_2_5_iii_irrational (listed : enumerates r) :
    (∀ x ∈ irrationalSegment, ContinuousAt (staircase r) x) ∧
    Icc (0 : ℝ) 1 ⊆ closure irrationalSegment := by
  constructor
  · intro x inside
    have absent : x ∉ range r := fun hit => (show ¬Irrational x from
      (show x ∈ {x | x ∈ Icc (0 : ℝ) 1 ∧ ¬Irrational x} from listed ▸ hit).2) inside.2
    obtain ⟨right, _, same⟩ := example_3_2_5_iii_right r x
    rw [← same absent] at right
    exact continuousAt_iff_continuous_left'_right'.mpr ⟨example_3_2_5_iii_left r x, right⟩
  · intro x inside
    rcases inside.1.eq_or_lt with zero | positive
    · subst x
      obtain ⟨u, _, within, limit⟩ := dense_irrational.exists_seq_strictAnti_tendsto_of_lt
        (zero_lt_one : (0 : ℝ) < 1)
      exact mem_closure_of_tendsto limit (Eventually.of_forall fun n =>
        ⟨Ioo_subset_Icc_self (within n).1, (within n).2⟩)
    obtain ⟨u, _, within, limit⟩ := dense_irrational.exists_seq_strictMono_tendsto_of_lt positive
    exact mem_closure_of_tendsto limit (Eventually.of_forall fun n =>
      ⟨⟨(within n).1.1.le, (within n).1.2.le.trans inside.2⟩, (within n).2⟩)
abbrev DenseIrrationalContinuity := example_3_2_5_iii_irrational

-- 118:80-84 At interior atoms even the irrational trace has incompatible limits.
-- `inside` added because of Errata Vasudeva-026.
theorem example_3_2_5_iii_jump {x : ℝ} (inside : x ∈ Ioo (0 : ℝ) 1) (atom : x ∈ range r) :
    ∀ A : Set ℝ, irrationalSegment ⊆ A → ¬∃ b, Tendsto (staircase r) (𝓝[A \ {x}] x) (𝓝 b) := by
  rintro A includes ⟨b, limit⟩
  obtain ⟨u, _, left, first⟩ := dense_irrational.exists_seq_strictMono_tendsto_of_lt inside.1
  obtain ⟨v, _, right, second⟩ := dense_irrational.exists_seq_strictAnti_tendsto_of_lt inside.2
  have test := (sequenceCriterion _ (irrationalSegment \ {x}) _ _).mp
    (limit.mono_left (nhdsWithin_mono _ (fun _ member => ⟨includes member.1, member.2⟩)))
  have fromLeft := test u (fun n =>
    ⟨⟨⟨(left n).1.1.le, ((left n).1.2.trans inside.2).le⟩, (left n).2⟩, (left n).1.2.ne⟩) first
  have fromRight := test v (fun n =>
    ⟨⟨⟨(inside.1.trans (right n).1.1).le, (right n).1.2.le⟩, (right n).2⟩, (right n).1.1.ne'⟩) second
  have lower := tendsto_nhds_unique fromLeft ((example_3_2_5_iii_left r x).comp
    (tendsto_nhdsWithin_iff.mpr ⟨first, Eventually.of_forall fun n => (left n).1.2⟩))
  have upper := tendsto_nhds_unique fromRight ((example_3_2_5_iii_right r x).1.comp
    (tendsto_nhdsWithin_iff.mpr ⟨second, Eventually.of_forall fun n => (right n).1.1⟩))
  exact ((example_3_2_5_iii_right r x).2.1 atom).ne (lower.symm.trans upper)
abbrev InteriorAtomNoLimit := @example_3_2_5_iii_jump

-- 118:81-84 A jump at one half excludes continuous extension to the whole interval.
theorem example_3_2_5_iii (listed : enumerates r) :
    ¬∃ g, ContinuousOn g (Icc (0 : ℝ) 1) ∧ EqOn g (staircase r) irrationalSegment := by
  rintro ⟨g, regular, agrees⟩
  have atom : (1/2 : ℝ) ∈ range r := by
    rw [show range r = _ from listed]
    exact ⟨by norm_num, fun impossible => impossible ⟨1/2, by norm_num⟩⟩
  have within : irrationalSegment \ {(1/2 : ℝ)} ⊆ Icc (0 : ℝ) 1 := fun _ member => member.1.1
  exact example_3_2_5_iii_jump r (by norm_num) atom irrationalSegment (Subset.refl _)
    ⟨_, ((regular _ (by norm_num : (1/2 : ℝ) ∈ Icc 0 1)).mono within).tendsto.congr'
      (agrees.mono sdiff_subset).eventuallyEq_nhdsWithin⟩
abbrev StaircaseCannotExtend := example_3_2_5_iii

-- 118:80-84 At the endpoints the deleted relative limits exist for both traces.
theorem p118_l80_counterexample (A : Set ℝ) (within : A ⊆ Icc (0 : ℝ) 1) :
    Tendsto (staircase r) (𝓝[A \ {0}] 0) (𝓝 (rightValue r 0)) ∧
    Tendsto (staircase r) (𝓝[A \ {1}] 1) (𝓝 (staircase r 1)) :=
  ⟨(example_3_2_5_iii_right r 0).1.mono_left (nhdsWithin_mono _ fun _ member =>
      (within member.1).1.lt_of_ne (Ne.symm member.2)),
   (example_3_2_5_iii_left r 1).mono_left (nhdsWithin_mono _ fun _ member =>
      (within member.1).2.lt_of_ne member.2)⟩
abbrev StaircaseEndpointLimits := p118_l80_counterexample

end Vasudeva.MetricSpaces.Chapter03
