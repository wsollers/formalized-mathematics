import Vasudeva.MetricSpaces.Chapter00.RealClasses
import Vasudeva.MetricSpaces.Chapter00.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Filter Set Topology

theorem p026_l22 (x : RealSequence) (ξ : ℝ) :
    Tendsto x atTop (𝓝 ξ) ↔ ∀ ε > 0, ∃ start, ∀ n ≥ start, |x n - ξ| < ε :=
  p013_l36 x ξ
abbrev ConvergenceInCompletion := p026_l22

theorem equation_0_3_rational {ε : ℝ} (positive : 0 < ε) :
    ∃ α : ℚ, 0 < α ∧ (α : ℝ) < ε := by
  obtain ⟨x, rfl⟩ := (p024_l04 ε).1
  obtain ⟨bound, pos, start, lower⟩ := Real.mk_pos.mp positive
  refine ⟨bound/2, half_pos pos, lt_of_lt_of_le ?_ (Real.le_mk_of_forall_le
    (x := (bound : ℝ)) ⟨start, fun n later => Rat.cast_le.mpr (lower n later)⟩)⟩
  exact Rat.cast_lt.mpr (half_lt_self pos)
abbrev SmallRationalTolerance := @equation_0_3_rational

theorem p026_l36_counterexample :
    ∃ (α : ℚ) (x : RationalCauchy), 0 < α ∧ (∀ n m, |x n - x m| < 2 * α) ∧
      ¬ α - |x 0 - x 1| > α ∧ ¬ |Real.mk x - (x 0 : ℝ)| < (α : ℝ) := by
  let values : ℕ → ℚ := fun n => if n = 0 then 0 else 1
  have tends : RationalLimit values 1 := by
    intro ε positive
    exact ⟨1, fun n later => by simpa [values, Nat.ne_of_gt later] using positive⟩
  let x : RationalCauchy := ⟨values, p021_l08 tends⟩
  have limit : Real.mk x = 1 := (Real.mk_eq.mpr ((proposition_0_9_5 x 1).mp tends)).trans Real.mk_one
  refine ⟨1, x, zero_lt_one, ?_, ?_, ?_⟩
  · intro n m
    change |values n - values m| < 2 * 1
    unfold values
    split_ifs <;> norm_num
  · change ¬ (1 : ℚ) - |0 - 1| > 1
    norm_num
  · rw [limit]
    change ¬ |(1 : ℝ) - ((0 : ℚ) : ℝ)| < ((1 : ℚ) : ℝ)
    norm_num
abbrev DoubleToleranceInsufficient := p026_l36_counterexample

-- Holds from a later index, because of Errata Vasudeva-005.
theorem equation_0_4_corrected (x : RationalCauchy) {α : ℚ} (positive : 0 < α) :
    ∃ start, ∀ n ≥ start, |Real.mk x - (x n : ℝ)| < (α : ℝ) := by
  obtain ⟨start, close⟩ := x.cauchy₂ (half_pos positive)
  refine ⟨start, fun n later => ?_⟩
  refine lt_of_le_of_lt (Real.mk_near_of_forall_near (ε := ((α / 2 : ℚ) : ℝ))
    ⟨start, fun m after => ?_⟩) (Rat.cast_lt.mpr (half_lt_self positive))
  rw [← Rat.cast_sub, ← Rat.cast_abs]
  exact Rat.cast_le.mpr (close m after n later).le
abbrev RepresentativeToleranceBound := @equation_0_4_corrected

theorem proposition_0_11_1 (x : RationalCauchy) {ξ : ℝ} (represents : Real.mk x = ξ) :
    Tendsto (fun n => (x n : ℝ)) atTop (𝓝 ξ) := by
  subst ξ
  apply (p026_l22 _ _).mpr
  intro ε positive
  obtain ⟨α, pos, small⟩ := equation_0_3_rational positive
  obtain ⟨start, close⟩ := equation_0_4_corrected x pos
  refine ⟨start, fun n later => ?_⟩
  rw [abs_sub_comm]
  exact (close n later).trans small
abbrev RepresentativeConvergesToClass := @proposition_0_11_1

theorem corollary_0_11_2 (ξ : ℝ) {ε : ℝ} (positive : 0 < ε) :
    ∃ q : ℚ, |ξ - (q : ℝ)| < ε := by
  obtain ⟨x, represents⟩ := (p024_l04 ξ).1
  obtain ⟨start, close⟩ := (p026_l22 _ _).mp (proposition_0_11_1 x represents) ε positive
  exact ⟨x start, by rw [abs_sub_comm]; exact close start le_rfl⟩
abbrev RationalApproximation := @corollary_0_11_2

theorem corollary_0_11_3 {ξ η : ℝ} (order : ξ < η) :
    ∃ q : ℚ, ξ < (q : ℝ) ∧ (q : ℝ) < η := by
  obtain ⟨q, close⟩ := corollary_0_11_2 ((ξ + η)/2) (half_pos (sub_pos.mpr order))
  obtain ⟨below, above⟩ := abs_lt.mp close
  exact ⟨q, by linarith, by linarith⟩
abbrev RationalOrderDensity := @corollary_0_11_3

theorem corollary_0_11_4 {ξ η : ℝ} (positive : 0 < ξ) : ∃ n : ℕ, 0 < n ∧ η < n * ξ := by
  obtain ⟨x, pos, small⟩ := corollary_0_11_3 positive
  obtain ⟨y, large, _⟩ := corollary_0_11_3 (lt_add_of_pos_right η positive)
  obtain ⟨n, size⟩ := exists_nat_gt (y / x)
  have rational : y < ((n + 1 : ℕ) : ℚ) * x := by
    apply (div_lt_iff₀ (by exact_mod_cast pos : (0 : ℚ) < x)).mp
    exact size.trans (by simp)
  refine ⟨n+1, Nat.succ_pos _, large.trans ?_⟩
  exact (show (y : ℝ) < ((n + 1 : ℕ) : ℝ) * x by exact_mod_cast rational).trans
    (mul_lt_mul_of_pos_left small (by positivity))
abbrev ArchimedeanMultiples := @corollary_0_11_4

-- Errata Vasudeva-006: the proof uses the weak triangle inequality.
theorem p027_l33 {x : RealSequence} (cauchy : CauchySeq x) :
    ∃ y : RationalCauchy, (∀ n, |x n - (y n : ℝ)| < 1 / ((n : ℝ) + 1)) ∧
      Tendsto x atTop (𝓝 (Real.mk y)) := by
  have approximate (n : ℕ) := corollary_0_11_2 (x n)
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose q close using approximate
  have small {ε : ℝ} (positive : 0 < ε) :
      ∀ᶠ n in atTop, |x n - (q n : ℝ)| < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds positive)).mono
      fun n later => (close n).trans later
  have rationalCauchy : IsCauSeq abs q := by
    apply (definition_0_9_2 _).mpr
    intro ε positive
    have third : 0 < (ε : ℝ) / 3 := by positivity
    obtain ⟨i, tail⟩ := (p014_l22 _).mp cauchy _ third
    obtain ⟨j, errors⟩ := eventually_atTop.mp (small third)
    refine ⟨max i j, fun m first n second => ?_⟩
    have difference := tail m (le_of_max_le_left first) n (le_of_max_le_left second)
    have error₁ := errors m (le_of_max_le_right first)
    have error₂ := errors n (le_of_max_le_right second)
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [Rat.cast_abs, Rat.cast_sub]
    rw [abs_lt] at difference error₁ error₂ ⊢
    constructor <;> linarith
  let y : RationalCauchy := ⟨q, rationalCauchy⟩
  refine ⟨y, close, (p026_l22 _ _).mpr ?_⟩
  intro ε positive
  obtain ⟨i, tail⟩ := (p026_l22 _ _).mp (proposition_0_11_1 y rfl) _ (half_pos positive)
  obtain ⟨j, errors⟩ := eventually_atTop.mp (small (half_pos positive))
  refine ⟨max i j, fun n later => ?_⟩
  have error : |x n - (y n : ℝ)| < ε/2 := errors n (le_of_max_le_right later)
  have distance := tail n (le_of_max_le_left later)
  linarith [p012_l30_corrected (x n) (Real.mk y) (y n : ℝ)]
abbrev RationalDiagonalConstruction := @p027_l33

theorem theorem_0_11_5 {x : RealSequence} (cauchy : CauchySeq x) : Converges x := by
  obtain ⟨y, _, tends⟩ := p027_l33 cauchy
  exact ⟨Real.mk y, tends⟩
abbrev CompletenessByRationalApproximation := @theorem_0_11_5

theorem p028_l25_counterexample :
    ¬ |(0 : ℝ) - 0| < |(0 : ℝ) - 0| + |(0 : ℝ) - 0| := by norm_num
abbrev TriangleCanBeEquality := p028_l25_counterexample

section OrderedField
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

-- Errata Vasudeva-007 and 008: no bound lies in `S`, and the last inequality is weak.
theorem p028_l31 {S : Set K} {base : K} (member : base ∈ S) (bounded : BddAbove S) (n : ℕ) :
    ∃ k : ℕ, (base + ((k : K) + 1) / (n + 1 : K) ∈ upperBounds S) ∧
      (∀ j : ℕ, j < k → base + ((j : K) + 1) / (n + 1 : K) ∉ upperBounds S) ∧
      ∃ s ∈ S, base + (k : K) / (n + 1 : K) ≤ s := by
  classical
  let P := fun k : ℕ => base + ((k : K) + 1) / (n + 1 : K) ∈ upperBounds S
  have existsGrid : ∃ k, P k := by
    obtain ⟨upper, bound⟩ := bounded
    obtain ⟨k, large⟩ := exists_nat_gt ((upper - base) * (n + 1 : K))
    have above : upper - base ≤ ((k : K) + 1) / (n + 1 : K) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨k, fun _ inside => (bound inside).trans (by linarith)⟩
  refine ⟨Nat.find existsGrid, Nat.find_spec existsGrid, fun _ earlier => Nat.find_min existsGrid earlier, ?_⟩
  cases value : Nat.find existsGrid with
  | zero => exact ⟨base, member, by simp⟩
  | succ j =>
    have previous := Nat.find_min existsGrid (show j < Nat.find existsGrid by rw [value]; exact Nat.lt_succ_self _)
    by_contra none
    apply previous
    intro s inside
    rw [← Nat.cast_succ]
    exact le_of_not_ge fun le => none ⟨s, inside, le⟩
abbrev FirstUpperGridPoint := @p028_l31

theorem p029_l12 {S : Set K} (x : ℕ → K)
    (upper : ∀ n, x n + 1 / (n + 1 : K) ∈ upperBounds S)
    (lower : ∀ n, ∃ s ∈ S, x n ≤ s) (m n : ℕ) :
    |x n - x m| ≤ max (1 / (n + 1 : K)) (1 / (m + 1 : K)) := by
  obtain ⟨a, member, first⟩ := lower m
  obtain ⟨b, member', second⟩ := lower n
  apply abs_le.mpr
  constructor
  · linarith [upper n member, le_max_left (1 / (n + 1 : K)) (1 / (m + 1 : K))]
  · linarith [upper m member', le_max_right (1 / (n + 1 : K)) (1 / (m + 1 : K))]
abbrev GridDifferenceEstimate := @p029_l12

theorem remark_0_11_7
    (complete : ∀ x : ℕ → K, IsCauSeq abs x →
      ∃ ξ : K, ∀ ε > 0, ∃ start, ∀ n ≥ start, |x n - ξ| < ε)
    {S : Set K} (inhabited : S.Nonempty) (bounded : BddAbove S) : ∃ ξ, IsLUB S ξ := by
  obtain ⟨base, member⟩ := inhabited
  choose k grid using p028_l31 member bounded
  let x := fun n => base + (k n : K) / (n + 1 : K)
  have upper (n : ℕ) : x n + 1 / (n + 1 : K) ∈ upperBounds S := by
    unfold x
    rw [add_assoc, ← add_div]
    exact (grid n).1
  have lower (n : ℕ) : ∃ s ∈ S, x n ≤ s := (grid n).2.2
  have mesh {ε : K} (positive : 0 < ε) : ∃ i : ℕ, ∀ n ≥ i, 1 / (n + 1 : K) < ε := by
    obtain ⟨i, small⟩ := exists_nat_one_div_lt positive
    exact ⟨i, fun n later => lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) small⟩
  have cauchy : IsCauSeq abs x := by
    intro ε positive
    obtain ⟨i, small⟩ := mesh positive
    exact ⟨i, fun n later => (p029_l12 x upper lower i n).trans_lt
      (max_lt (small n later) (small i le_rfl))⟩
  obtain ⟨ξ, tends⟩ := complete x cauchy
  refine ⟨ξ, ?_, ?_⟩
  · intro s inside
    by_contra! below
    obtain ⟨i, near⟩ := tends _ (half_pos (sub_pos.mpr below))
    obtain ⟨j, small⟩ := mesh (half_pos (sub_pos.mpr below))
    have error := (abs_lt.mp (near (max i j) (le_max_left _ _))).2
    linarith [upper (max i j) inside, small (max i j) (le_max_right _ _)]
  · intro bound above
    by_contra! gap
    obtain ⟨i, near⟩ := tends _ (sub_pos.mpr gap)
    obtain ⟨s, inside, larger⟩ := lower i
    linarith [above inside, (abs_lt.mp (near i le_rfl)).1]
abbrev ArchimedeanSequentialCompletenessGivesSuprema := @remark_0_11_7

end OrderedField

theorem theorem_0_11_6 {S : Set ℝ} (inhabited : S.Nonempty) (bounded : BddAbove S) :
    ∃ ξ, IsLUB S ξ := by
  apply remark_0_11_7 _ inhabited bounded
  intro x cauchy
  obtain ⟨ξ, tends⟩ := theorem_0_11_5 ((p014_l22 x).mpr fun _ pos => cauchy.cauchy₂ pos)
  exact ⟨ξ, (p026_l22 x ξ).mp tends⟩
abbrev SupremumFromCauchyCompleteness := @theorem_0_11_6

theorem p028_l33_counterexample :
    (1 : ℝ) ∈ upperBounds ({0} : Set ℝ) ∧ (1 : ℝ) ∉ ({0} : Set ℝ) := by
  simp [upperBounds]
abbrev UpperBoundOutsideSet := p028_l33_counterexample

theorem p029_l44_counterexample :
    (1 : ℝ) ∈ upperBounds ({0} : Set ℝ) ∧ ¬ ∃ x ∈ ({0} : Set ℝ), 1 - 1 < x := by
  simp [upperBounds]
abbrev SingletonGridEquality := p029_l44_counterexample

end Vasudeva.MetricSpaces.Chapter00
