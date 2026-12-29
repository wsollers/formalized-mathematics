import Zorich.MathematicalAnalysis2.Chapter10.SymmetricDiagonal
import Zorich.MathematicalAnalysis2.Chapter10.TaylorFormula
import Mathlib.Analysis.Asymptotics.Lemmas

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Asymptotics DifferentialTarget

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X}

-- On a fixed line, remove the highest power to get a little-o
-- estimate one order lower. Once the lower coefficients vanish,
-- division by the remaining power recovers the last coefficient.
private theorem coefficientZero (c : ℕ → Y) (n : ℕ)
    (small : (fun t : K => ∑ j ∈ Finset.range (n + 1), t ^ j • c j) =o[𝓝 0]
      (fun t => t ^ n)) : ∀ i ≤ n, c i = 0 := by
  have last (n : ℕ) (small : (fun t : K => ∑ j ∈ Finset.range (n + 1), t ^ j • c j) =o[𝓝 0]
      (fun t => t ^ n)) (lower : ∀ i < n, c i = 0) : c n = 0 := by
    have tends := (small.mono (nhdsWithin_le_nhds (s := {(0 : K)}ᶜ))).tendsto_inv_smul_nhds_zero
    apply tendsto_nhds_unique
      (show Tendsto (fun _ : K => c n) (𝓝[≠] 0) (𝓝 (c n)) from tendsto_const_nhds)
    apply tends.congr'
    filter_upwards [self_mem_nhdsWithin] with t nonzero
    have vanish : ∑ j ∈ Finset.range n, t ^ j • c j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [lower j (Finset.mem_range.mp hj), smul_zero])
    rw [Finset.sum_range_succ, vanish, zero_add, inv_smul_smul₀ (pow_ne_zero n nonzero)]
  induction n with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact last 0 small (by simp)
  | succ n previous =>
    have lowerPower := isLittleO_pow_pow (𝕜 := K) (Nat.lt_succ_self n)
    have highest : (fun t : K => t ^ (n + 1) • c (n + 1)) =O[𝓝 0] fun t => t ^ (n + 1) := by
      apply IsBigO.of_bound ‖c (n + 1)‖
      filter_upwards with t
      exact (norm_smul _ _).trans_le (mul_comm _ _).le
    have rest : (fun t : K => ∑ j ∈ Finset.range (n + 1), t ^ j • c j) =o[𝓝 0]
        (fun t => t ^ n) := by
      apply ((small.trans_isBigO lowerPower.isBigO).sub
        (highest.trans_isLittleO lowerPower)).congr' _ EventuallyEq.rfl
      filter_upwards with t
      simp only [Finset.sum_range_succ _ (n + 1), add_sub_cancel_right]
    have allLower := previous rest
    intro i hi
    rcases hi.eq_or_lt with rfl | below
    · exact last (n + 1) small fun j hj => allLower j (Nat.le_of_lt_succ hj)
    exact allLower i (Nat.le_of_lt_succ below)

-- L₀ is a map on the empty tuple. Only entries up to n occur.
def coefficientPolynomial (L : ∀ i : ℕ, MultilinearMap K (fun _ : Fin i => X) Y)
    (n : ℕ) (h : X) : Y :=
  ∑ i ∈ Finset.range (n + 1), (i.factorial : K)⁻¹ • L i (fun _ => h)

private theorem scaledPower (K : Type*) [RCLike K] [NormedSpace K X] [NormedSpace K Y]
    (U : Set X) (f : X → Y) (x : X) (i : ℕ) (t : K) (h : X) :
    TaylorShift.power K U f x i (t • h) = t ^ i • TaylorShift.power K U f x i h := by
  cases i with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ i =>
    unfold TaylorShift.power
    rw [← evaluateTupleValue, ← evaluateTupleValue]
    simp only [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

-- No symmetry is needed for uniqueness on the diagonal. Restrict
-- the two expansions to t ↦ th and subtract them on that line.
theorem repeatedCoefficientsUnique (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (L : ∀ i : ℕ, MultilinearMap K (fun _ : Fin i => X) Y)
    (expansion : (fun h => f (x + h) - coefficientPolynomial L (n + 1) h) =o[𝓝 0]
      (fun h => ‖h‖ ^ (n + 1))) (i : ℕ) (hi : i ≤ n + 1) (h : X) :
    L i (fun _ => h) = TaylorShift.power K U f x i h := by
  let c := fun j : ℕ => (j.factorial : K)⁻¹ •
    (L j (fun _ => h) - TaylorShift.power K U f x j h)
  have line : Tendsto (fun t : K => t • h) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using
      ((show Tendsto (fun t : K => t) (𝓝 0) (𝓝 0) from tendsto_id).smul (tendsto_const_nhds (x := h)))
  have scale : (fun t : K => ‖t • h‖ ^ (n + 1)) =O[𝓝 0] (fun t => t ^ (n + 1)) := by
    apply IsBigO.of_bound (‖h‖ ^ (n + 1))
    filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow, norm_pow, mul_comm]
  have ray : (fun t : K => ∑ j ∈ Finset.range (n + 1 + 1), t ^ j • c j) =o[𝓝 0]
      (fun t => t ^ (n + 1)) := by
    apply ((((theorem_10_6_1 n member).sub expansion).comp_tendsto line).trans_isBigO
      scale).congr' _ EventuallyEq.rfl
    filter_upwards with t
    simp only [Function.comp_apply, sub_sub_sub_cancel_left,
      taylorPolynomial, coefficientPolynomial, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have scaleL := (L j).map_smul_univ (fun _ => t) (fun _ => h)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at scaleL
    rw [scaleL, scaledPower, ← smul_sub, ← smul_sub]
    exact smul_comm _ _ _
  have vanishes := coefficientZero c (n + 1) ray i hi
  have positive : (i.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  exact sub_eq_zero.mp ((smul_eq_zero.mp vanishes).resolve_left (inv_ne_zero positive))

-- PDF 112:8–15. With symmetric coefficients, Problem 2(a)
-- recovers all input tuples from the repeated values.
theorem exercise_10_6_2_b_corrected (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (L : ∀ i : ℕ, MultilinearMap K (fun _ : Fin i => X) Y)
    (symmetric : ∀ i ≤ n + 1, ∀ v j k, L i (v ∘ Equiv.swap j k) = L i v)
    {α : X → Y} (limit : Tendsto α (𝓝[≠] 0) (𝓝 0))
    (expansion : ∀ᶠ h in 𝓝 (0 : X), f (x + h) = coefficientPolynomial L (n + 1) h +
      ((‖h‖ : K) ^ (n + 1)) • α h) :
    ∀ i ≤ n + 1, ∀ v : Fin i → X,
      L i v = (evaluateTuple K Y i v).val ((definition_10_5_1 K U f i).representative x) := by
  -- The printed coefficient α may take any value at zero.
  have small : (fun h => f (x + h) - coefficientPolynomial L (n + 1) h) =o[𝓝 0]
      (fun h => ‖h‖ ^ (n + 1)) := by
    apply IsLittleO.of_bound
    intro ε positive
    have near := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp limit ε positive)
    filter_upwards [expansion, near] with h equation close
    rw [equation, add_sub_cancel_left, norm_smul, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity), mul_comm]
    by_cases atZero : h = 0
    · simp [atZero]
    have less : ‖α h‖ < ε := by simpa only [dist_zero_right] using close atZero
    exact mul_le_mul_of_nonneg_right less.le (by positivity)
  have values := repeatedCoefficientsUnique n member L small
  have lower (j : ℕ) (hj : j ≤ n + 1) :
      x ∈ (definition_10_5_1 K U f j).domain := by
    induction hj using Nat.decreasingInduction with
    | self => exact member
    | of_succ j _ next => exact interior_subset (derivativeDomainInterior K U f j next)
  intro i hi v
  cases i with
  | zero =>
    rw [show v = (fun _ => (0 : X)) from Subsingleton.elim _ _]
    exact values 0 hi 0
  | succ j =>
    let B := (multilinearDifferential j (lower (j + 1) hi)).val
    have exchange (w : Fin (j + 1) → X) (r s : Fin (j + 1)) :
        (L (j + 1) - B) (w ∘ Equiv.swap r s) = (L (j + 1) - B) w :=
      congrArg₂ (· - ·) (symmetric _ hi w r s) (proposition_10_5_1 K j (lower _ hi) w r s)
    have diagonal (h : X) : (L (j + 1) - B) (fun _ => h) = 0 := by
      change L (j + 1) (fun _ => h) - B (fun _ => h) = 0
      rw [values _ hi, TaylorShift.diagonal K U f j (lower _ hi)]
      exact sub_self _
    rw [← evaluateTupleValue]
    exact sub_eq_zero.mp (exercise_10_6_2_a _ exchange diagonal v)

abbrev SymmetricTaylorCoefficientsUnique := @exercise_10_6_2_b_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
