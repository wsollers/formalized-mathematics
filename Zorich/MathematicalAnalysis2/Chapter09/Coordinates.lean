import Zorich.MathematicalAnalysis2.Chapter09.Metrics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology

variable {n : ℕ}

-- PDF 19:26–38, printed p. 2. Use the finite Minkowski inequality
-- from §5.4.2 on the two lists of signed coordinate differences.
def p019_l33 (p : ℝ) (x y : Fin n → ℝ) :=
  (∑ i, |x i - y i| ^ p) ^ (1 / p)

theorem example_9_1_3 {p : ℝ} (hp : 1 ≤ p) :
    definition_9_1_1 (p019_l33 (n := n) p) := by
  have positive := lt_of_lt_of_le zero_lt_one hp
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold p019_l33
    have nonneg (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ |x i - y i| ^ p :=
      Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.rpow_eq_zero (Finset.sum_nonneg nonneg) (by positivity),
      Finset.sum_eq_zero_iff_of_nonneg nonneg]
    simp only [Real.rpow_eq_zero (abs_nonneg _) positive.ne', abs_eq_zero, sub_eq_zero,
      Finset.mem_univ, forall_const, funext_iff]
  · intro x y
    unfold p019_l33
    simp_rw [abs_sub_comm (x _) (y _)]
  · intro x y z
    have minkowski := Real.Lp_add_le Finset.univ (fun i => x i - y i) (fun i => y i - z i) hp
    simpa only [p019_l33, sub_add_sub_cancel] using minkowski

-- At exponent two the power distance is the usual Euclidean formula (9.3).
theorem p019_l26 (x y : Fin n → ℝ) :
    p019_l33 2 x y = √(∑ i, |x i - y i| ^ 2) := by
  simp [p019_l33, Real.sqrt_eq_rpow]

-- PDF 19:39–20:11. Regard words as vertices, with one edge for a
-- change of exactly one bit. Paths record how many edges were used.
def p020_l05 (word : Fin n → Bool) (i : Fin n) : ℝ := if word i then 1 else 0

def differingBits (x y : Fin n → Bool) := Finset.univ.filter fun i => x i ≠ y i

inductive p020_l08 : (Fin n → Bool) → (Fin n → Bool) → ℕ → Prop where
  | stay (x) : p020_l08 x x 0
  | step {x y z k} (edge : (differingBits x y).card = 1)
      (rest : p020_l08 y z k) : p020_l08 x z (k + 1)

theorem p020_l07 (x y : Fin n → Bool) :
    p019_l33 1 (p020_l05 x) (p020_l05 y) = (differingBits x y).card := by
  have bit (i) : |p020_l05 x i - p020_l05 y i| = if x i ≠ y i then (1 : ℝ) else 0 := by
    unfold p020_l05
    cases x i <;> cases y i <;> norm_num
  simp only [p019_l33, one_div, inv_one, Real.rpow_one, bit]
  rw [← Finset.sum_filter]
  simp [differingBits]

private theorem shortestWalk (x y : Fin n → Bool) (k : ℕ)
    (count : (differingBits x y).card = k) : p020_l08 x y k := by
  induction k generalizing x with
  | zero =>
    have equal : x = y := by
      funext i
      by_contra different
      have present : i ∈ differingBits x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, different⟩
      rw [Finset.card_eq_zero.mp count] at present
      exact Finset.notMem_empty i present
    rw [equal]
    exact .stay _
  | succ k ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (differingBits x y).card by omega)
    have different := (Finset.mem_filter.mp hi).2
    let next := Function.update x i (y i)
    have edge : differingBits x next = {i} := by
      ext j
      by_cases same : j = i
      · subst j
        simp [differingBits, next, different]
      · simp [differingBits, next, same]
    have remaining : differingBits next y = (differingBits x y).erase i := by
      ext j
      by_cases same : j = i
      · subst j
        simp [differingBits, next]
      · simp [differingBits, next, same]
    refine .step (y := next) (by rw [edge, Finset.card_singleton]) (ih next ?_)
    rw [remaining, Finset.card_erase_of_mem hi, count]
    rfl

theorem example_9_1_4 (x y : Fin n → Bool) :
    IsLeast {length : ℕ | p020_l08 x y length} (differingBits x y).card := by
  refine ⟨shortestWalk x y _ rfl, ?_⟩
  intro k path
  change p020_l08 x y k at path
  induction path with
  | stay => simp [differingBits]
  | @step x y z k edge _ ih =>
    have triangle := (example_9_1_3 (le_refl (1 : ℝ))).triangle
      (p020_l05 x) (p020_l05 y) (p020_l05 z)
    rw [p020_l07, p020_l07, p020_l07, edge] at triangle
    have count : (differingBits x z).card ≤ 1 + (differingBits y z).card := by
      exact_mod_cast triangle
    omega

-- PDF 20:12–15, printed p. 3. The name refers to (9.4) with p = 2.
def example_9_1_5 (x y : Fin n → ℝ) := p019_l33 2 x y

-- PDF 20:16–20. The product distance is the largest coordinate
-- difference. Its p-th power bounds every summand and occurs as one.
theorem p020_l18 (hn : 0 < n) (x y : Fin n → ℝ) :
    IsGreatest (Set.range fun i => |x i - y i|) (dist x y) := by
  have bound (i) : |x i - y i| ≤ dist x y := by
    simpa [Real.dist_eq] using dist_le_pi_dist x y i
  obtain ⟨i, _, greatest⟩ := Finset.exists_max_image Finset.univ (fun j => |x j - y j|)
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  have maximum : dist x y ≤ |x i - y i| := by
    apply (dist_pi_le_iff (abs_nonneg _)).mpr
    intro j
    simpa [Real.dist_eq] using greatest j (Finset.mem_univ _)
  exact ⟨⟨i, le_antisymm (bound i) maximum⟩, by rintro _ ⟨j, rfl⟩; exact bound j⟩

theorem example_9_1_6 (hn : 0 < n) :
    definition_9_1_1 (dist : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) ∧
    ∀ x y : Fin n → ℝ, Tendsto (fun p : ℝ => p019_l33 p x y) atTop (𝓝 (dist x y)) := by
  refine ⟨definition_9_1_1.ofMetricSpace, fun x y => ?_⟩
  obtain ⟨⟨i, attained⟩, bound⟩ := p020_l18 hn x y
  have squeeze (p : ℝ) (hp : 0 < p) :
      dist x y ≤ p019_l33 p x y ∧ p019_l33 p x y ≤ (n : ℝ) ^ p⁻¹ * dist x y := by
    let term := fun j => |x j - y j| ^ p
    have nonneg (j) (_ : j ∈ Finset.univ) : 0 ≤ term j := Real.rpow_nonneg (abs_nonneg _) _
    have lower : dist x y ^ p ≤ ∑ j, term j := by
      rw [← attained]
      exact Finset.single_le_sum nonneg (Finset.mem_univ i)
    have upper : ∑ j, term j ≤ (n : ℝ) * dist x y ^ p := by
      calc
        _ ≤ ∑ _ : Fin n, dist x y ^ p := Finset.sum_le_sum fun j _ =>
          Real.rpow_le_rpow (abs_nonneg _) (bound ⟨j, rfl⟩) hp.le
        _ = _ := by simp
    unfold p019_l33
    rw [one_div]
    have small := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) lower (inv_nonneg.mpr hp.le)
    have large := Real.rpow_le_rpow (Finset.sum_nonneg nonneg) upper (inv_nonneg.mpr hp.le)
    rw [Real.rpow_rpow_inv dist_nonneg hp.ne'] at small
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg dist_nonneg _),
      Real.rpow_rpow_inv dist_nonneg hp.ne'] at large
    exact ⟨small, large⟩
  have factor : Tendsto (fun p : ℝ => (n : ℝ) ^ p⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (n : ℝ))).rpow
      (tendsto_inv_atTop_zero (𝕜 := ℝ)) (Or.inl (by positivity))
  have upper : Tendsto (fun p : ℝ => (n : ℝ) ^ p⁻¹ * dist x y) atTop (𝓝 (dist x y)) := by
    simpa using factor.mul_const (dist x y)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    ((eventually_gt_atTop 0).mono fun p hp => (squeeze p hp).1)
    ((eventually_gt_atTop 0).mono fun p hp => (squeeze p hp).2)

abbrev PowerDistance := @p019_l33
abbrev PowerDistanceMetric := @example_9_1_3
abbrev EuclideanDistanceFormula := @p019_l26
abbrev CubeVertex := @p020_l05
abbrev CubeWalk := @p020_l08
abbrev HammingDistanceFormula := @p020_l07
abbrev ShortestCubeWalk := @example_9_1_4
abbrev MeanSquareDeviation := @example_9_1_5
abbrev MaximumCoordinateDistance := @p020_l18
abbrev PowerDistanceLimit := @example_9_1_6

end
end Zorich.MathematicalAnalysis2.Chapter09
