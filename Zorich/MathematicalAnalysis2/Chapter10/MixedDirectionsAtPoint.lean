import Zorich.MathematicalAnalysis2.Chapter10.DirectionalIncrementBound
import Zorich.MathematicalAnalysis2.Chapter10.SecondDifferentialSymmetry

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set Asymptotics

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U V : Set X} {f g D : X → Y}
  {x a b : X}

-- PDF 103:12–16. The inner derivative g = Dᵦf and the outer
-- derivative D = Dₐg are defined near x. Only D has to be
-- continuous at x. Their domains may differ.
def continuousMixedDirection (U V : Set X) (f g D : X → Y) (x a b : X) : Prop :=
  (∀ᶠ z in 𝓝 x, definition_10_5_2 U f z b (g z) ∧
    definition_10_5_2 V g z a (D z)) ∧ ContinuousAt D x

-- Every point of the small parallelogram is close to x,
-- uniformly in both parameters.
omit [NormedSpace ℝ Y] in
private theorem parallelogramNear (a b : X) {P : X → Prop} (near : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      P (x + s • t • b + r • t • a) := by
  obtain ⟨radius, positive, inside⟩ := Metric.mem_nhds_iff.mp near
  have limit : Tendsto (fun t : ℝ => ‖t‖ * (‖b‖ + ‖a‖)) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).norm.mul_const (‖b‖ + ‖a‖)
  filter_upwards [limit.eventually (gt_mem_nhds positive)] with t small
  intro s hs r hr
  have step (h : X) (q : ℝ) (unit : q ∈ Icc (0 : ℝ) 1) : ‖q • t • h‖ ≤ ‖t‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg unit.1, norm_smul]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) unit.2
  apply inside
  rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
  apply lt_of_le_of_lt (norm_add_le _ _)
  exact (add_le_add (step b s hs) (step a r hr)).trans_lt (by rwa [← mul_add])

-- Along the side parallel to b the increment of f in direction a
-- has velocity equal to the difference of the corresponding velocities.
private theorem differenceVelocity {z : X} {t : ℝ}
    (left : definition_10_5_2 U f (z + t • a) b (g (z + t • a)))
    (right : definition_10_5_2 U f z b (g z)) :
    definition_10_5_2 univ (fun y => f (y + t • a) - f y) z (t • b)
      (t • (g (z + t • a) - g z)) := by
  apply formula_10_61
  refine ⟨isOpen_univ, mem_univ _, (left.2.2.sub right.2.2).congr' ?_⟩
  filter_upwards with r
  rw [← smul_sub, sub_sub_sub_comm, add_right_comm z]

-- First use the finite-increment estimate along a to control
-- changes in g. Use it again along b to control the mixed increment.
theorem mixedDirectionLimit (mixed : continuousMixedDirection U V f g D x a b) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • mixedIncrement ℝ f x a b t)
      (𝓝[≠] 0) (𝓝 (D x)) := by
  have error : (fun t : ℝ => mixedIncrement ℝ f x a b t - t ^ 2 • D x)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    apply IsLittleO.of_bound
    intro ε positive
    have near := mixed.1.and (Metric.tendsto_nhds.mp mixed.2 ε positive)
    filter_upwards [parallelogramNear a b near] with t rectangle
    let width := t • a
    let height := t • b
    let increment := fun z => f (z + width) - f z
    let velocity := fun s : ℝ => t • (g (x + s • height + width) - g (x + s • height))
    have boundary (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        definition_10_5_2 univ increment (x + s • height) height (velocity s) := by
      have left := (rectangle s hs 1 (right_mem_Icc.mpr zero_le_one)).1.1
      have right := (rectangle s hs 0 (left_mem_Icc.mpr zero_le_one)).1.1
      rw [one_smul] at left
      rw [zero_smul, add_zero] at right
      exact differenceVelocity (a := a) (g := g) left right
    have bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        ‖velocity s - t ^ 2 • D x‖ ≤ ε * ‖t ^ 2‖ := by
      let z := x + s • height
      have inner : ‖g (z + width) - g z - t • D x‖ ≤ ‖t‖ * ε := by
        apply directionalIncrementBound (fun r => t • D (z + r • width)) _
          (mul_nonneg (norm_nonneg _) positive.le)
        · intro r hr
          exact formula_10_61 (rectangle s hs r hr).1.2 t
        intro r hr
        rw [← smul_sub, norm_smul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [← dist_eq_norm]
        exact (rectangle s hs r hr).2.le
      change ‖t • (g (z + width) - g z) - t ^ 2 • D x‖ ≤ _
      rw [sq, mul_smul, ← smul_sub, norm_smul, norm_mul, mul_comm ε, mul_assoc]
      exact mul_le_mul_of_nonneg_left inner (norm_nonneg _)
    have outer := directionalIncrementBound velocity (t ^ 2 • D x)
      (mul_nonneg positive.le (norm_nonneg _)) boundary bound
    have corners : mixedIncrement ℝ f x a b t = increment (x + height) - increment x := by
      simp only [increment, width, height, mixedIncrement, RCLike.ofReal_real_eq_id, id_eq,
        smul_add, add_assoc, add_comm (t • a)]
      abel
    rwa [corners]
  have limit := (error.mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).tendsto_inv_smul_nhds_zero
  have shifted := limit.add_const (D x)
  rw [zero_add] at shifted
  apply shifted.congr'
  filter_upwards [self_mem_nhdsWithin] with t away
  rw [smul_sub, inv_smul_smul₀ (pow_ne_zero 2 (show t ≠ 0 from away)), sub_add_cancel]

-- Interchanging the directions leaves all four corners unchanged.
-- The resulting common quotient has only one limit.
theorem exercise_10_5_3_a {W : Set X} {k E : X → Y}
    (forward : continuousMixedDirection U V f g D x a b)
    (backward : continuousMixedDirection U W f k E x b a) : D x = E x := by
  apply tendsto_nhds_unique_of_eventuallyEq (mixedDirectionLimit forward)
    (mixedDirectionLimit backward)
  filter_upwards with t
  rw [mixedIncrementSwap ℝ f x a b]

abbrev EqualityOfContinuousMixedDirections := @exercise_10_5_3_a

end
end Zorich.MathematicalAnalysis2.Chapter10
