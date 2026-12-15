import Bartle.RealAnalysis.Chapter07.Products
import Bartle.RealAnalysis.Chapter06.Inverse

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Chapter06 Set Real Filter Topology MeasureTheory
variable {a b c d x : ℝ} {f φ v : ℝ → ℝ} {I : Set ℝ}

theorem exercise_7_3_10 (l : a < b) (C : ContinuousOn f (Icc a b))
    (m : MapsTo φ (Icc c d) (Icc a b)) (hx : x ∈ Icc c d)
    {w : ℝ} (h : HasDerivWithinAt φ w (Icc c d) x) :
    HasDerivWithinAt (fun y => J f a (φ y)) (f (φ x)*w) (Icc c d) x :=
  theorem_6_1_6 m h (theorem_7_3_6 l C _ (m hx))

theorem exercise_7_3_11_a (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun y => J (fun t => (1+t^3)⁻¹) 0 (y^2))
      (2*x*(1+x^6)⁻¹) (Icc 0 1) x := by
  have C : ContinuousOn (fun t : ℝ => (1+t^3)⁻¹) (Icc 0 1) :=
    (continuousOn_const.add (continuousOn_id.pow 3)).inv₀ fun y h => by change 1+y^3 ≠ 0; have := h.1; positivity
  convert exercise_7_3_10 zero_lt_one C (φ := fun y => y^2)
    (fun y h => ⟨sq_nonneg y,by nlinarith [h.1,h.2]⟩) hx (p170_l55 x).hasDerivWithinAt using 1
  rw [← pow_mul]; ring

theorem exercise_7_3_11_b (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun y => J (fun t => √(1+t^2)) (y^2) y)
      (√(1+x^2)-2*x*√(1+x^4)) (Icc 0 1) x := by
  have C : ContinuousOn (fun t : ℝ => √(1+t^2)) (Icc 0 1) := by fun_prop
  have m : MapsTo (fun y : ℝ => y^2) (Icc 0 1) (Icc 0 1) :=
    fun y h => ⟨sq_nonneg y,by nlinarith [h.1,h.2]⟩
  have H := (theorem_7_3_6 zero_lt_one C x hx).sub
    (exercise_7_3_10 zero_lt_one C m hx (p170_l55 x).hasDerivWithinAt)
  rw [← pow_mul,mul_comm (√_)] at H
  exact H.congr_of_mem (fun y i => exercise_7_3_6 zero_lt_one (theorem_7_2_6 zero_lt_one C) (m i) i) hx

theorem exercise_7_3_13 (C : Continuous f) (_p : 0 < c) (x : ℝ) :
    HasDerivAt (fun t => J f (t-c) (t+c)) (f (x+c)-f (x-c)) x := by
  have H (u : ℝ) : HasDerivAt (J f 0) (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
      (C.stronglyMeasurableAtFilter volume _) C.continuousAt
  have K := ((H (x+c)).comp x ((hasDerivAt_id' x).add_const c)).sub
    ((H (x-c)).comp x ((hasDerivAt_id' x).sub_const c))
  simp only [mul_one,Function.comp_def] at K
  apply K.congr_of_eventuallyEq
  filter_upwards with t
  have A := intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable 0 (t-c) (μ := volume)) (C.intervalIntegrable (t-c) (t+c))
  simp only [J,Pi.sub_apply]; linarith

theorem exercise_7_3_14 (C : ContinuousOn f (Icc 0 1))
    (H : ∀ x ∈ Icc (0:ℝ) 1, J f 0 x = J f x 1) : ∀ x ∈ Icc (0:ℝ) 1, f x = 0 := by
  intro x i
  have K (y : ℝ) (j : y ∈ Icc (0:ℝ) 1) : J f 0 y = J f 0 1/2 := by
    linarith [H y j,exercise_7_3_9_b zero_lt_one (theorem_7_2_6 zero_lt_one C) j]
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one _ i) (theorem_7_3_6 zero_lt_one C x i)
    ((hasDerivWithinAt_const _ _ (J f 0 1/2)).congr_of_mem K i)

theorem exercise_7_3_15 (l : a < b) (p : c < d) (C : ContinuousOn f (Icc c d))
    (m : MapsTo φ (Icc a b) (Icc c d)) (D : Relative φ v (Icc a b))
    (H : ContinuousOn v (Icc a b)) :
    Relative (fun t => J f (φ a) (φ t)) (fun t => f (φ t)*v t) (Icc a b) ∧
    HasR (fun t => f (φ t)*v t) a b (J f (φ a) (φ b)) := by
  have A : Relative (fun t => J f (φ a) (φ t)) (fun t => f (φ t)*v t) (Icc a b) := by
    intro t i
    exact ((exercise_7_3_10 p C m i (D t i)).sub_const (J f c (φ a))).congr_of_mem
      (fun y j => exercise_7_3_6 p (theorem_7_2_6 p C) (m (left_mem_Icc.mpr l.le)) (m j)) i
  exact ⟨A,by simpa [J,Pi.mul_def,Function.comp_def] using noExceptions l ((C.comp (fun x i =>
    (D x i).continuousWithinAt) m).mul H) A⟩

theorem theorem_7_3_8 (l : a < b) (o : OrdConnected I) (C : ContinuousOn f I)
    (m : MapsTo φ (Icc a b) I) (D : Relative φ v (Icc a b)) (H : ContinuousOn v (Icc a b)) :
    HasR (fun t => f (φ t)*v t) a b (J f (φ a) (φ b)) ∧ Oriented f (φ a) (φ b) := by
  have U : ContinuousOn φ (Icc a b) := fun x i => (D x i).continuousWithinAt
  obtain ⟨u,i,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l.le) U
  obtain ⟨w,j,k⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l.le) U
  have M : MapsTo φ (Icc a b) (Icc (φ u) (φ w)) := fun x z => ⟨h z,k z⟩
  have A := C.mono (o.out (m i) (m j))
  rcases (show φ u ≤ φ w from h j).lt_or_eq with p|p
  · exact ⟨(exercise_7_3_15 l p A M D H).2,
      orientedSub p (theorem_7_2_6 p A) (M (left_mem_Icc.mpr l.le)) (M (right_mem_Icc.mpr l.le))⟩
  have T (x) (z : x ∈ Icc a b) : φ x = φ u := le_antisymm ((k z).trans_eq p.symm) (h z)
  have Z (x) (z : x ∈ Icc a b) : v x = 0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc l x z) (D x z)
    ((hasDerivWithinAt_const _ _ (φ u)).congr_of_mem T z)
  rw [T a (left_mem_Icc.mpr l.le),T b (right_mem_Icc.mpr l.le),(definition_7_2_11 _ _ b).2]
  exact ⟨(by
    simpa using (example_7_1_3_a 0 a b).congr (g := fun x => f (φ x)*v x) (by intro x z; simp [Z x z])),.inl rfl⟩

theorem exercise_7_3_17 (l : a < b) (C : ContinuousOn f (φ '' Icc a b))
    (D : Relative φ v (Icc a b)) (H : ContinuousOn v (Icc a b))
    (N : ∀ x ∈ Icc a b, v x ≠ 0) :
    ∃ ψ, InvOn ψ φ (Icc a b) (φ '' Icc a b) ∧
      Relative ψ (fun x => 1/v (ψ x)) (φ '' Icc a b) ∧
      Relative (fun x => J (f ∘ φ) a (ψ x)) (fun x => f x*(1/v (ψ x))) (φ '' Icc a b) ∧
      HasR (f ∘ φ) a b (J (fun x => f x*(1/v (ψ x))) (φ a) (φ b)) := by
  have U : ContinuousOn φ (Icc a b) := fun x i => (D x i).continuousWithinAt
  have O := p186_l09 ordConnected_Icc D
  have signs : (∀ x ∈ Icc a b, 0 < v x) ∨ ∀ x ∈ Icc a b, v x < 0 := by
    by_contra! h
    obtain ⟨⟨x,i,X⟩,y,j,Y⟩ := h
    obtain ⟨z,k,e⟩ := O.out (mem_image_of_mem v i) (mem_image_of_mem v j) ⟨X,Y⟩
    exact N z k e
  have strict : p161_l33 φ (Icc a b) := by
    rcases signs with p|p
    · left; intro x i y j h
      obtain ⟨z,k,e⟩ := segment ordConnected_Icc D i j h
      exact sub_pos.mp (e.symm ▸ mul_pos (p _ k) (sub_pos.mpr h))
    right; intro x i y j h
    obtain ⟨z,k,e⟩ := segment ordConnected_Icc D i j h
    exact sub_neg.mp (e.symm ▸ mul_neg_of_neg_of_pos (p _ k) (sub_pos.mpr h))
  obtain ⟨ψ,V,E⟩ := theorem_6_1_9 ordConnected_Icc strict D N
  have m : MapsTo ψ (φ '' Icc a b) (Icc a b) := by rintro _ ⟨x,i,rfl⟩; rwa [V.1 i]
  have W : OrdConnected (φ '' Icc a b) :=
    (isPreconnected_Icc.image φ U).ordConnected
  have K := (H.comp (fun x i => (E x i).continuousWithinAt) m)
  refine ⟨ψ,V,E,?_,?_⟩
  · intro x i
    have A := theorem_6_1_6 m (E x i) (theorem_7_3_6 l (C.comp U (mapsTo_image _ _)) _ (m i))
    simpa [Function.comp_def,V.2 i] using A
  apply (theorem_7_3_8 l W (C.mul (continuousOn_const.div K (fun _ i => N _ (m i))))
    (mapsTo_image _ _) D H).1.congr
  intro x i; simp only [Function.comp_apply,Pi.mul_apply,Pi.div_apply,V.1 i]; field_simp [N x i]

theorem exercise_7_3_19_a : ¬ DifferentiableWithinAt ℝ sqrt (Icc 0 4) 0 := by
  have H := p177_l35 (show (0:ℝ) ∈ Icc 0 2 by norm_num)
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 2) _ (by norm_num))
    (f := fun x => x^2) (g := sqrt) (B := Icc 0 4)
    (fun x i => ⟨sq_nonneg _,by nlinarith [i.1,i.2]⟩) (fun x i => sqrt_sq i.1)
    (by simpa using (p170_l55 0).hasDerivWithinAt (s := Icc 0 2))
  simpa using H
theorem exercise_7_3_19_b : ¬ Bnd (fun x => cos (√x)/√x) 0 4 := by
  rintro ⟨M,p,h⟩
  have A := (show ContinuousAt (fun x => cos (√x)-M*√x) 0 by fun_prop).eventually
    (lt_mem_nhds (show 0 < cos (√0)-M*√0 by simp))
  obtain ⟨x,hx,j⟩ := ((A.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 4 by norm_num))).exists
  have Q := (div_le_iff₀ (sqrt_pos.mpr j.1)).mp ((le_abs_self _).trans (h x (Ioo_subset_Icc_self j)))
  linarith
theorem exercise_7_3_19_c : ¬ DifferentiableWithinAt ℝ (abs : ℝ → ℝ) (Icc (-1) 1) 0 ∧
    J (fun x => √(1+2*|x|)) (-1) 1 = 2*J (fun x => √(1+2*x)) 0 1 := by
  refine ⟨fun D => not_differentiableAt_abs_zero (D.differentiableAt
    (Icc_mem_nhds (by norm_num) (by norm_num))),?_⟩
  rw [exercise_7_2_19_a zero_lt_one (theorem_7_2_6 (by norm_num) (by fun_prop))
    (fun x _ => by simp)]
  congr 1
  exact HasR.val zero_lt_one ((value zero_lt_one (theorem_7_2_6 zero_lt_one (by fun_prop :
    ContinuousOn (fun x => √(1+2*x)) (Icc 0 1)))).congr (by intro x i; dsimp only; rw [abs_of_nonneg i.1]))
theorem exercise_7_3_19_d : ¬ DifferentiableWithinAt ℝ arcsin (Icc 0 1) 1 := by
  have U : (0:ℝ) < π/2 := by positivity
  have H := p177_l35 (right_mem_Icc.mpr U.le) (uniqueDiffOn_Icc U _ (right_mem_Icc.mpr U.le))
    (f := sin) (g := arcsin) (B := Icc 0 1)
    (fun x i => ⟨sin_nonneg_of_nonneg_of_le_pi i.1 (by linarith [i.2]),sin_le_one x⟩)
    (fun _ i => arcsin_sin' ⟨by linarith [i.1],i.2⟩)
    (by simpa using (Real.hasDerivAt_sin (π/2)).hasDerivWithinAt (s := Icc 0 (π/2)))
  simpa using H

abbrev ContinuousDerivativeSubstitution := @theorem_7_3_8
abbrev MovingLimitChain := @exercise_7_3_10
abbrev CubicReciprocalMovingLimit := @exercise_7_3_11_a
abbrev TwoMovingRootLimits := @exercise_7_3_11_b
abbrev SlidingWindowDerivative := @exercise_7_3_13
abbrev BalancedPrimitiveVanishes := @exercise_7_3_14
abbrev ChainProofOfSubstitution := @exercise_7_3_15
abbrev InverseSubstitution := @exercise_7_3_17
abbrev SquareRootEndpointObstruction := @exercise_7_3_19_a
abbrev CosineRootUnbounded := @exercise_7_3_19_b
abbrev AbsoluteSubstitutionCorner := @exercise_7_3_19_c
abbrev ArcsineEndpointObstruction := @exercise_7_3_19_d

end
end Bartle.RealAnalysis.Chapter07
