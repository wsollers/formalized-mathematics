import Zorich.MathematicalAnalysis2.Chapter10.LocalInverseFromImplicit

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Filter Topology

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [CompleteSpace Y] {G V : Set Y} {U : Set X} {g : Y → X} {f : X → Y}
  {D : Y → Y →L[K] X} {y₀ : Y}

-- Work at any point x of U. The partial in y at the graph point
-- (x,f x) is g′(f x), which is invertible throughout the chosen V.
theorem smoothInverseOnRegularPair (source : IsOpen V) (target : IsOpen U)
    (included : V ⊆ G)
    (derivatives : ∀ y ∈ G, definition_10_3_2 G g y (textbookOperator (D y)))
    (regular : ∀ y ∈ V, D y ∈ invertibleOperators K Y X)
    (maps : MapsTo f U V) (inverse : InvOn f g V U) (continuous : ContinuousOn f U)
    (n : ℕ) (smooth : formula_10_58 source g ∈ p102_l59 K source n) :
    formula_10_58 target f ∈ p102_l59 K target n := by
  rw [memHigherDerivativeClass] at smooth ⊢
  have order := smoothOfStages source n ((continuousOrder_iff_stages source n).mp smooth)
  apply (continuousOrder_iff_stages target n).mpr
  apply stagesOfSmooth target
  cases n with
  | zero => rwa [Nat.cast_zero, contDiffOn_zero]
  | succ n =>
    have field : ContinuousOn D V := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen source] at order
      exact order.2.2.continuousOn.congr (fun y hy =>
        (operatorDerivativeOfExpansion (derivatives y (included hy))).fderiv.symm)
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    have atPoint := continuous.continuousAt (target.mem_nhds hx)
    obtain ⟨r, radius, inside⟩ := Metric.mem_nhds_iff.mp (source.mem_nhds (maps hx))
    have data := inverseEquationData radius (inside.trans included) derivatives
      (field.continuousAt (source.mem_nhds (maps hx))) (regular _ (maps hx))
    rw [inverse.2 hx] at data
    let W := implicitRectangle (x,f x) 1 r
    have rectangle : IsOpen W := isOpen_ball.prod isOpen_ball
    have equation : ContDiffOn K (↑(n+1 : ℕ)) (fun z : X × Y => g z.2 - z.1) W :=
      (order.comp contDiffOn_snd (fun _ hz => inside hz.2)).sub contDiffOn_fst
    let A := U ∩ ball x 1 ∩ f ⁻¹' ball (f x) r
    have near : A ∈ 𝓝 x :=
      inter_mem (inter_mem (target.mem_nhds hx) (ball_mem_nhds _ zero_lt_one))
        (atPoint.preimage_mem_nhds (ball_mem_nhds _ radius))
    have branch (t : X) (ht : t ∈ A) (y : Y) (hy : y ∈ ball (f x) r) :
        g y - t = 0 ↔ y = f t := by
      rw [sub_eq_zero]
      constructor
      · intro same
        rw [← same, inverse.1 (inside hy)]
      · intro same
        rw [same, inverse.2 ht.1.1]
    obtain ⟨s, positive, _, localOrder⟩ := implicitContinuousOrder data near
      (V := ball (f x) r) (f := f) (fun _ ht => ht.2)
      (fun _ h => ⟨h.1.1.2, h.2⟩) branch rfl atPoint (n+1)
      ((continuousOrder_iff_stages rectangle (n+1)).mpr
        (stagesOfSmooth rectangle (n+1) equation))
    exact ⟨ball x s, isOpen_ball, mem_ball_self positive,
      (smoothOfStages isOpen_ball (n+1)
        ((continuousOrder_iff_stages isOpen_ball (n+1)).mp localOrder)).mono inter_subset_right⟩

-- PDF 122:36–38. Make the choice in part (a) inside a ball
-- of regular points. The same pair then works in every order.
theorem exercise_10_7_5_b (around : G ∈ 𝓝 y₀)
    (derivatives : ∀ y ∈ G, definition_10_3_2 G g y (textbookOperator (D y)))
    (continuous : ContinuousAt D y₀) (regular : D y₀ ∈ invertibleOperators K Y X) :
    ∃ V ∈ 𝓝 y₀, ∃ source : IsOpen V, V ⊆ G ∧ ∃ U ∈ 𝓝 (g y₀), ∃ target : IsOpen U,
      ∃ f : X → Y, BijOn g V U ∧ MapsTo f U V ∧ InvOn f g V U ∧ ContinuousOn f U ∧
        definition_10_3_2 U f (g y₀) (textbookOperator (operatorInverse (D y₀))) ∧
        ∀ n : ℕ, formula_10_58 source g ∈ p102_l59 K source n →
          formula_10_58 target f ∈ p102_l59 K target n := by
  have nearby := continuous.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators regular))
  obtain ⟨r, radius, small⟩ := Metric.mem_nhds_iff.mp (inter_mem around nearby)
  have restricted (y : Y) (hy : y ∈ ball y₀ r) :
      definition_10_3_2 (ball y₀ r) g y (textbookOperator (D y)) := by
    have tangent := operatorDerivativeOfExpansion (derivatives y (small hy).1)
    exact ⟨mem_interior_iff_mem_nhds.mpr (isOpen_ball.mem_nhds hy), fun h => g (y+h) - g y - D y h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp tangent).mono nhdsWithin_le_nhds⟩
  obtain ⟨V, first, source, subset, U, second, target, f, bijective, maps,
      inverse, branch, differential⟩ :=
    exercise_10_7_5_a (ball_mem_nhds y₀ radius) restricted continuous regular
  have included : V ⊆ G := fun _ hy => (small (subset hy)).1
  exact ⟨V, first, source, included, U, second, target, f, bijective, maps, inverse, branch,
    differential, smoothInverseOnRegularPair source target included derivatives
      (fun _ hy => (small (subset hy)).2) maps inverse branch⟩

abbrev LocalInversePreservesSmoothness := @exercise_10_7_5_b

end Zorich.MathematicalAnalysis2.Chapter10
