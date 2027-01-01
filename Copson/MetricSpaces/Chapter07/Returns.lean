import Copson.MetricSpaces.Chapter04.Sequences
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Sequences

noncomputable section
open Filter Function Topology
namespace Copson.MetricSpaces.Chapter07

variable {X : Type*} [MetricSpace X] {f : X → X} {a b : X}

def exercise_7_18_orbit (f : X → X) (a : X) (n : ℕ) := f^[n] a
abbrev Orbit := @exercise_7_18_orbit

theorem exercise_7_18_recurrence (f : X → X) (a : X) :
    Orbit f a 0 = a ∧ ∀ n, Orbit f a (n + 1) = f (Orbit f a n) :=
  ⟨rfl, fun n => iterate_succ_apply' f n a⟩
abbrev OrbitInitialAndStep := @exercise_7_18_recurrence

theorem exercise_7_18_i [CompactSpace X] (f : X → X) (a b : X) :
    ∃ (indices : ℕ → ℕ) (left right : X), StrictMono indices ∧ (∀ n, 0 < indices n) ∧
      Tendsto (Orbit f a ∘ indices) atTop (𝓝 left) ∧
      Tendsto (Orbit f b ∘ indices) atTop (𝓝 right) := by
  obtain ⟨limit, indices, increasing, selected⟩ := CompactSpace.tendsto_subseq
    (fun n => (Orbit f a (n + 1), Orbit f b (n + 1)))
  exact ⟨fun n => indices n + 1, limit.1, limit.2, fun _ _ less =>
    Nat.succ_lt_succ (increasing less), fun _ => Nat.succ_pos _, selected.fst_nhds, selected.snd_nhds⟩
abbrev TwoOrbitsCommonConvergentSelection := @exercise_7_18_i

private lemma growsUnderIteration (expands : ∀ x y, dist x y ≤ dist (f x) (f y))
    (x y : X) (n : ℕ) : dist x y ≤ dist (f^[n] x) (f^[n] y) := by
  induction n with
  | zero => exact le_rfl
  | succ n previous =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact previous.trans (expands _ _)

private lemma undoInitialSteps (expands : ∀ x y, dist x y ≤ dist (f x) (f y))
    (x : X) {i j : ℕ} (ordered : i ≤ j) :
    dist (Orbit f x (j - i)) x ≤ dist (Orbit f x j) (Orbit f x i) := by
  have estimate := growsUnderIteration expands (f^[j-i] x) x i
  rw [← iterate_add_apply, Nat.add_sub_of_le ordered] at estimate
  exact estimate

theorem exercise_7_18_ii (expands : ∀ x y, dist x y ≤ dist (f x) (f y))
    {indices : ℕ → ℕ} (increasing : StrictMono indices)
    {left right : X} (first : Tendsto (Orbit f a ∘ indices) atTop (𝓝 left))
    (second : Tendsto (Orbit f b ∘ indices) atTop (𝓝 right)) {ε : ℝ} (positive : 0 < ε) :
    ∃ start, ∀ n > start,
      dist (Orbit f a (indices n - indices start)) a < ε ∧
      dist (Orbit f b (indices n - indices start)) b < ε := by
  obtain ⟨i, firstTail⟩ := Metric.cauchySeq_iff.mp first.cauchySeq ε positive
  obtain ⟨j, secondTail⟩ := Metric.cauchySeq_iff.mp second.cauchySeq ε positive
  refine ⟨max i j, fun n late => ?_⟩
  have ordered := (increasing late).le
  exact ⟨(undoInitialSteps expands a ordered).trans_lt
      (firstTail n ((le_max_left _ _).trans late.le) _ (le_max_left _ _)),
    (undoInitialSteps expands b ordered).trans_lt
      (secondTail n ((le_max_right _ _).trans late.le) _ (le_max_right _ _))⟩
abbrev SimultaneousReturnAfterIndexDifference := @exercise_7_18_ii

theorem exercise_7_18_iii (expands : ∀ x y, dist x y ≤ dist (f x) (f y))
    {gap : ℕ} (positive : 0 < gap) {ε : ℝ} (first : dist (Orbit f a gap) a < ε)
    (second : dist (Orbit f b gap) b < ε) :
    dist (f a) (f b) ≤ dist (Orbit f a gap) (Orbit f b gap) ∧
      dist (Orbit f a gap) (Orbit f b gap) ≤ dist a b + 2 * ε := by
  constructor
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    exact growsUnderIteration expands (f a) (f b) n
  · apply (dist_triangle4 _ a b _).trans
    rw [dist_comm b]
    linarith
abbrev ReturnedDistanceBounds := @exercise_7_18_iii

theorem exercise_7_18_iv [CompactSpace X] (expands : ∀ x y, dist x y ≤ dist (f x) (f y)) :
    Isometry f := by
  apply isometry_iff_dist_eq.mpr
  intro a b
  obtain ⟨indices, _, _, increasing, _, first, second⟩ := exercise_7_18_i f a b
  refine le_antisymm ?_ (expands a b)
  by_contra! larger
  obtain ⟨start, returns⟩ := exercise_7_18_ii expands increasing first second
    (show 0 < (dist (f a) (f b) - dist a b) / 3 by linarith)
  obtain ⟨nearA, nearB⟩ := returns (start + 1) (Nat.lt_succ_self _)
  obtain ⟨lower, upper⟩ := exercise_7_18_iii expands
    (Nat.sub_pos_of_lt (increasing (Nat.lt_succ_self start))) nearA nearB
  linarith
abbrev CompactExpansionIsIsometric := @exercise_7_18_iv

private def rotation (z : Circle) := Circle.exp 1 * z

private lemma rotationPreserves : Isometry rotation := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  change dist ((Circle.exp 1 : ℂ) * x) ((Circle.exp 1 : ℂ) * y) = dist (x : ℂ) (y : ℂ)
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private lemma distinctRotates : Function.Injective (Orbit rotation 1) := by
  have formula (n : ℕ) : Orbit rotation 1 n = Circle.exp n := by
    induction n with
    | zero => simp [Orbit, exercise_7_18_orbit]
    | succ n previous =>
      rw [(exercise_7_18_recurrence rotation 1).2, previous, Nat.cast_succ, add_comm,
        Circle.exp_add]
      rfl
  intro m n equal
  rw [formula, formula, Circle.exp_eq_exp] at equal
  obtain ⟨turns, angle⟩ := equal
  by_cases zero : turns = 0
  · simp [zero] at angle
    exact angle
  · exfalso
    apply irrational_pi.ne_rational ((m : ℤ) - n) (2 * turns)
    rw [eq_div_iff (by exact_mod_cast mul_ne_zero (by decide : (2 : ℤ) ≠ 0) zero)]
    push_cast
    linarith

theorem exercise_7_18_v_counterexample :
    ∃ (f : Circle → Circle) (indices : ℕ → ℕ) (limit : Circle), Isometry f ∧
      StrictMono indices ∧ (∀ n, 0 < indices n) ∧
      Tendsto (Orbit f 1 ∘ indices) atTop (𝓝 limit) ∧
      ∀ ε > 0, ∃ base, (∀ n > base, dist (Orbit f 1 (indices n - indices base)) 1 < ε) ∧
        ¬ Tendsto (fun n => Orbit f 1 (indices n - indices base)) atTop (𝓝 1) := by
  obtain ⟨indices, limit, _, grows, positive, converges, _⟩ := exercise_7_18_i rotation 1 1
  refine ⟨rotation, indices, limit, rotationPreserves, grows, positive, converges, ?_⟩
  intro ε small
  obtain ⟨start, tail⟩ := Metric.cauchySeq_iff.mp converges.cauchySeq ε small
  obtain ⟨base, late, different⟩ : ∃ base ≥ start, Orbit rotation 1 (indices base) ≠ limit := by
    by_contra! equal
    exact (grows (Nat.lt_succ_self start)).ne (distinctRotates
      ((equal start le_rfl).trans (equal (start + 1) (Nat.le_succ start)).symm))
  refine ⟨base, fun n after => (undoInitialSteps (fun x y =>
    (rotationPreserves.dist_eq x y).symm.le) 1 (grows after).le).trans_lt
      (tail n (late.trans after.le) base late), fun tends => different ?_⟩
  have lifted := ((rotationPreserves.continuous.iterate (indices base)).tendsto 1).comp tends
  refine tendsto_nhds_unique (lifted.congr' ?_) converges
  filter_upwards [eventually_ge_atTop base] with n after
  simp only [Function.comp_apply, Orbit, exercise_7_18_orbit, ← iterate_add_apply,
    Nat.add_sub_of_le (grows.monotone after)]
abbrev FixedReturnBaseCanFail := exercise_7_18_v_counterexample

-- Consecutive differences are used because of Errata Copson-036.
theorem exercise_7_18_v_corrected (expands : ∀ x y, dist x y ≤ dist (f x) (f y))
    {indices : ℕ → ℕ} (increasing : StrictMono indices) {limit : X}
    (selected : Tendsto (Orbit f a ∘ indices) atTop (𝓝 limit)) :
    Tendsto (fun n => Orbit f a (indices (n + 1) - indices n)) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨start, tail⟩ := Metric.cauchySeq_iff.mp selected.cauchySeq ε positive
  filter_upwards [eventually_ge_atTop start] with n late
  exact (undoInitialSteps expands a (increasing (Nat.lt_succ_self n)).le).trans_lt
    (tail _ (late.trans (Nat.le_succ _)) n late)
abbrev ConsecutiveIndexGapsGiveReturns := @exercise_7_18_v_corrected

theorem exercise_7_18_vi [CompactSpace X] (expands : ∀ x y, dist x y ≤ dist (f x) (f y))
    {gaps : ℕ → ℕ} (positive : ∀ n, 0 < gaps n)
    (returns : Tendsto (Orbit f a ∘ gaps) atTop (𝓝 a)) :
    ∃ predecessor, Tendsto (fun n => Orbit f a (gaps n - 1)) atTop (𝓝 predecessor) ∧
      f predecessor = a := by
  have preserves := exercise_7_18_iv expands
  let previous := fun n => Orbit f a (gaps n - 1)
  have nextIterate : f ∘ previous = Orbit f a ∘ gaps := by
    funext n
    simp only [comp_apply, previous, ← (exercise_7_18_recurrence f a).2,
      Nat.sub_add_cancel (positive n)]
  rw [← nextIterate] at returns
  obtain ⟨point, converges⟩ := cauchySeq_tendsto_of_complete
    ((Chapter04.isometryCauchy preserves previous).mp returns.cauchySeq)
  exact ⟨point, converges, tendsto_nhds_unique ((preserves.continuous.tendsto point).comp
    converges) returns⟩
abbrev ReturningPredecessorsConvergeToPreimage := @exercise_7_18_vi

theorem exercise_7_18_vii [CompactSpace X] (expands : ∀ x y, dist x y ≤ dist (f x) (f y)) :
    Surjective f := by
  intro a
  obtain ⟨indices, limit, _, increasing, _, selected, _⟩ := exercise_7_18_i f a a
  obtain ⟨predecessor, _, maps⟩ := exercise_7_18_vi (a := a) expands
    (gaps := fun n => indices (n+1) - indices n)
    (fun n => Nat.sub_pos_of_lt (increasing (Nat.lt_succ_self n)))
    (exercise_7_18_v_corrected expands increasing selected)
  exact ⟨predecessor, maps⟩
abbrev CompactExpansionIsSurjective := @exercise_7_18_vii

end Copson.MetricSpaces.Chapter07
