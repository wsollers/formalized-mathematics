import OSearcoid.MetricSpaces.Chapter13.Barriers
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Metric Filter Chapter03 Chapter10
open scoped Topology

private def nearTail (q : ℕ → ℚ) (N : ℕ) :=
  ⋃ n ≥ N, ball (q n : ℝ) (weight n)

private theorem denseTail {q : ℕ → ℚ} (onto : Function.Surjective q) (N : ℕ) :
    Dense (nearTail q N) := by
  apply dense_iff_inter_open.mpr
  intro U opened present
  let initial := (fun n => (q n : ℝ)) '' Iio N
  have finite : initial.Finite := (finite_Iio N).image _
  obtain ⟨x, ⟨member, fresh⟩, r, rfl⟩ := dense_iff_inter_open.mp p200_l03.1 _
    (opened.inter finite.isClosed.isOpen_compl)
    (dense_iff_inter_open.mp (finite.countable.dense_compl ℝ) U opened present)
  obtain ⟨n, rfl⟩ := onto r
  have later : N ≤ n := le_of_not_gt fun early => fresh ⟨n, early, rfl⟩
  exact ⟨_, member, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨later, mem_ball_self (weight_pos n)⟩⟩⟩

private theorem veryClose {q : ℕ → ℚ} (onto : Function.Surjective q) :
    ∃ a ∉ rationalLine, ∀ N : ℕ, ∃ n ≥ N, |a - (q n : ℝ)| < weight n := by
  let neighborhoods (N : ℕ) := nearTail q N ∩ ({(q N : ℝ)}ᶜ : Set ℝ)
  have opened (N : ℕ) : IsOpen (nearTail q N) :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_ball
  have dense (N : ℕ) : Dense (neighborhoods N) := by
    apply dense_iff_inter_open.mpr
    intro U regular present
    obtain ⟨x, ⟨member, near⟩, avoids⟩ := dense_iff_inter_open.mp
      (dense_compl_singleton (q N : ℝ)) _ (regular.inter (opened N))
      (dense_iff_inter_open.mp (denseTail onto N) U regular present)
    exact ⟨x, member, near, avoids⟩
  obtain ⟨a, all⟩ := (dense_iInter_of_isOpen
    (fun n => (opened n).inter isClosed_singleton.isOpen_compl) dense).nonempty
  refine ⟨a, ?_, fun N => ?_⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨n, rfl⟩ := onto r
    exact (mem_iInter.mp all n).2 rfl
  obtain ⟨n, member⟩ := mem_iUnion.mp (mem_iInter.mp all N).1
  obtain ⟨later, near⟩ := mem_iUnion.mp member
  exact ⟨n, later, by simpa [mem_ball, Real.dist_eq] using near⟩

theorem p248_l11_counterexample {q : ℕ → ℚ} (onto : Function.Surjective q) :
    ∃ a ∉ rationalLine, ∃ b ∉ rationalLine, a ≠ b ∧
      ¬ Summable (fun n => weight n * |(a - (q n : ℝ))⁻¹ - (b - (q n : ℝ))⁻¹|) := by
  obtain ⟨a, irrational, near⟩ := veryClose onto
  have second : a+1 ∉ rationalLine := by
    rintro ⟨r, equal⟩
    exact irrational ⟨r-1, by push_cast; linarith⟩
  refine ⟨a, irrational, a+1, second, by linarith, fun summable => ?_⟩
  obtain ⟨N, small⟩ := eventually_atTop.1
    (summable.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨n, later, tiny⟩ := near N
  let difference := a - (q n : ℝ)
  have nonzero : difference ≠ 0 := sub_ne_zero.mpr fun equal => irrational ⟨_, equal.symm⟩
  have next : difference+1 ≠ 0 := by
    intro zero
    exact second ⟨q n, by unfold difference at zero; linarith⟩
  have bound : weight n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have left : |difference| < weight n := tiny
  have right : |difference+1| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_one]; linarith
  have formula : (a-(q n : ℝ))⁻¹ - (a+1-(q n : ℝ))⁻¹ = 1/(difference*(difference+1)) := by
    rw [show a+1-(q n : ℝ) = difference+1 by unfold difference; ring]
    change difference⁻¹ - (difference+1)⁻¹ = _
    field_simp <;> ring
  have tooSmall := small n later
  rw [formula, abs_div, abs_one, abs_mul, ← mul_div_assoc, mul_one] at tooSmall
  have estimate := (div_lt_iff₀ (mul_pos (abs_pos.mpr nonzero) (abs_pos.mpr next))).mp tooSmall
  nlinarith [mul_le_mul_of_nonneg_left right (abs_nonneg difference)]
abbrev EveryRationalEnumerationMakesSomeUncompressedReciprocalSeriesDiverge :=
  @p248_l11_counterexample

theorem p307_l17_counterexample :
    ∃ opens : ℕ → Set ℝ, (∀ n, IsOpen (opens n)) ∧
      ∃ x y : ↥(⋂ n, opens n), dist x y + |clearanceHeight opens 0 x - clearanceHeight opens 0 y| <
        p307_l07 (clearanceHeight opens) x y := by
  let opens (n : ℕ) := ({(n : ℝ)}ᶜ : Set ℝ)
  let x : ↥(⋂ n, opens n) := ⟨-1/2, mem_iInter.mpr fun n =>
    (show (-1/2 : ℝ) ≠ n by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have avoids (n : ℕ) : (1/2 : ℝ) ≠ n := by
    cases n with
    | zero => norm_num
    | succ m => rw [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let y : ↥(⋂ n, opens n) := ⟨1/2, mem_iInter.mpr avoids⟩
  refine ⟨opens, fun _ => isClosed_singleton.isOpen_compl, x, y, ?_⟩
  have equal : clearanceHeight opens 0 x = clearanceHeight opens 0 y := by
    norm_num [clearanceHeight, opens, x, y, infDist_singleton, Real.dist_eq]
  have positive : 0 < term (clearanceHeight opens) x y 1 := by
    norm_num [term, charge, weight, clearanceHeight, opens, x, y, infDist_singleton, Real.dist_eq]
  rw [equal, sub_self, abs_zero, p307_l07]
  gcongr
  exact positive.trans_le ((termSummable (clearanceHeight opens) x y).le_tsum 1
    fun n _ => (termBounds _ _ _ n).1)
abbrev OneClearanceCoordinateCannotBoundTheWholeSeries := p307_l17_counterexample

end OSearcoid.MetricSpaces.Chapter13
