import Bartle.RealAnalysis.Chapter06.HigherTests
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real
variable {I : Set ℝ} {f D E : ℝ → ℝ} {a b d x y : ℝ}

theorem definition_6_4_5 (i : OrdConnected I) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0:ℝ) 1,
      f ((1-t)*x+t*y) ≤ (1-t)*f x+t*f y := by
  constructor
  · exact fun h _ u _ v _ p => h.2 u v (sub_nonneg.mpr p.2) p.1 (by ring)
  intro h
  refine ⟨convex_iff_ordConnected.mpr i,?_⟩
  intro x hx y hy u v hu hv e
  rw [show u = 1-v by linarith]
  exact h x hx y hy v ⟨hv,by linarith⟩

theorem figure_6_4_1 (i : OrdConnected I) (C : ConvexOn ℝ I f) (u : x ∈ I) (v : y ∈ I)
    (l : x < y) (m : a ∈ Icc x y) :
    ∃ t ∈ Icc (0:ℝ) 1, a = (1-t)*x+t*y ∧ f a ≤ (1-t)*f x+t*f y := by
  have p := sub_pos.mpr l
  have A : (a-x)/(y-x) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr m.1) p.le,(div_le_one p).mpr (by linarith [m.2])⟩
  have e : a = (1-(a-x)/(y-x))*x+(a-x)/(y-x)*y := by field_simp; ring
  exact ⟨_,A,e,(congrArg f e).le.trans ((definition_6_4_5 i).mp C _ u _ v _ A)⟩

theorem p199_l58 : ConvexOn ℝ univ (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  refine ⟨(definition_6_4_5 ordConnected_univ).mpr ?_,p171_l22.2⟩
  intro x _ y _ t ht
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]

theorem p199_l60 (o : IsOpen I) (C : ConvexOn ℝ I f) : ContinuousOn f I ∧
    ∀ x ∈ I, DifferentiableWithinAt ℝ f (Iio x) x ∧ DifferentiableWithinAt ℝ f (Ioi x) x :=
  ⟨C.continuousOn o,fun x hx =>
    ⟨C.differentiableWithinAt_Iio_of_mem_interior (o.interior_eq.symm ▸ hx),
      C.differentiableWithinAt_Ioi_of_mem_interior (o.interior_eq.symm ▸ hx)⟩⟩

theorem exercise_6_4_15 (m : x ∈ Ioo a b) (C : ContinuousOn f (Icc a b))
    (H : Slopes f D a b) (K : Slopes D E a b)
    (w : f x = f a+(f b-f a)/(b-a)*(x-a)) : ∃ t ∈ Ioo a b, E t = 0 := by
  obtain ⟨u,h,e⟩ := theorem_6_2_4 m.1 (D := D)
    (C.mono (Icc_subset_Icc_right m.2.le)) (fun t ht => H t ⟨ht.1,ht.2.trans m.2⟩)
  obtain ⟨v,k,r⟩ := theorem_6_2_4 m.2 (D := D)
    (C.mono (Icc_subset_Icc_left m.1.le)) (fun t ht => H t ⟨m.1.trans ht.1,ht.2⟩)
  have s : Icc u v ⊆ Ioo a b := fun _ ht => ⟨h.1.trans_le ht.1,ht.2.trans_lt k.2⟩
  obtain ⟨c,p,q⟩ := theorem_6_2_4 (h.2.trans k.1) (f := D) (D := E)
    (fun t ht => (K t (s ht)).continuousAt.continuousWithinAt)
    (fun t ht => K t (s (Ioo_subset_Icc_self ht)))
  have z := sub_pos.mpr (m.1.trans m.2)
  field_simp at w
  have T : D v = D u := by
    apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr m.1.ne') (sub_ne_zero.mpr m.2.ne'))
    linear_combination (b-x)*e - (x-a)*r - w
  rw [T,sub_self] at q
  exact ⟨c,s (Ioo_subset_Icc_self p),(mul_eq_zero.mp q.symm).resolve_right
    (sub_ne_zero.mpr (h.2.trans k.1).ne')⟩

theorem exercise_6_4_16 (u : I ∈ 𝓝 a) (H : ∀ x ∈ I, HasDerivAt f (D x) x)
    (K : HasDerivAt D d a) :
    AtZero (fun t => (f (a+t)-2*f a+f (a-t))/t^2) d := by
  have R : AtZero (fun t => (D (a+t)-D a)/t) d := by
    simpa only [smul_eq_mul,div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp K
  have N : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds),eventually_mem_nhdsWithin.mono fun t ht => neg_ne_zero.mpr ht⟩
  have U : Tendsto (fun t : ℝ => a+t) (𝓝[≠] 0) (𝓝 a) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add a).continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have C := (H a (mem_of_mem_nhds u)).continuousAt
  refine p190_l50 (D := fun t => D (a+t)-D (a-t)) (E := fun t => 2*t) ?_ ?_ ?_ ?_
  · filter_upwards [U.eventually u,(U.comp N).eventually u,eventually_mem_nhdsWithin] with t p q z
    have v : a-t ∈ I := by simpa [Function.comp_def,sub_eq_add_neg,Pi.add_def] using (show a+(-t) ∈ I from q)
    have G := (H _ v).comp t ((hasDerivAt_id' t).const_sub a)
    refine ⟨?_,p170_l55 t,mul_ne_zero two_ne_zero z⟩
    simpa [Function.comp_def,sub_eq_add_neg,Pi.add_def] using
      (((H _ p).comp t ((hasDerivAt_id' t).const_add a)).sub_const (2*f a)).add G
  · simpa [Function.comp_def,sub_eq_add_neg,show f a + -(2*f a) + f a = 0 by ring]
      using ((C.tendsto.comp U).sub_const (2*f a)).add (C.tendsto.comp (U.comp N))
  · simpa using (p170_l55 0).continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have T := (R.add (R.comp N)).div_const 2
  rw [show (d+d)/2 = d by ring] at T
  apply T.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [Function.comp_apply,sub_eq_add_neg]; field_simp; ring

theorem exercise_6_4_16_example :
    let g := fun x : ℝ => x*|x|
    Differentiable ℝ g ∧ AtZero (fun t => (g t-2*g 0+g (-t))/t^2) 0 ∧
      ¬ DifferentiableAt ℝ (deriv g) 0 := by
  dsimp
  refine ⟨fun x => (exercise_6_1_8_c x).differentiableAt,?_,fun h => p171_l22.2 ?_⟩
  · exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun x => by simp)
  have e := funext fun x => (exercise_6_1_8_c x).deriv
  rw [e] at h
  convert h.const_mul (1/2:ℝ) using 1 <;> first | rfl | (funext t; ring)

theorem theorem_6_4_6 (o : IsOpen I) (i : OrdConnected I) (H : ∀ x ∈ I, HasDerivAt f (D x) x)
    (K : ∀ x ∈ I, HasDerivAt D (E x) x) : ConvexOn ℝ I f ↔ ∀ x ∈ I, 0 ≤ E x := by
  constructor
  · intro C a m
    apply ge_of_tendsto (exercise_6_4_16 (o.mem_nhds m) H (K a m))
    have w : ∀ᶠ t : ℝ in 𝓝 0, a+t ∈ I ∧ a-t ∈ I :=
      ((continuous_const.add continuous_id).continuousAt.eventually (o.eventually_mem (by simpa using m :
        a+(0:ℝ) ∈ I))).and ((continuous_const.sub continuous_id).continuousAt.eventually
        (o.eventually_mem (by simpa using m : a-(0:ℝ) ∈ I)))
    filter_upwards [w.filter_mono nhdsWithin_le_nhds] with t p
    have r := (definition_6_4_5 i).mp C _ p.1 _ p.2 (1/2) (by norm_num)
    rw [show (1-1/2)*(a+t)+1/2*(a-t) = a by ring] at r
    exact div_nonneg (by linarith) (sq_nonneg _)
  intro P
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_iff_ordConnected.mpr i)
    (fun _ m => (H _ m).continuousAt.continuousWithinAt)
    (fun _ m => (H _ (interior_subset m)).hasDerivWithinAt)
    (fun _ m => (K _ (interior_subset m)).hasDerivWithinAt) (fun _ m => P _ (interior_subset m))

theorem exercise_6_4_17 (i : OrdConnected I) (H : ∀ x ∈ I, HasDerivAt f (D x) x)
    (K : ∀ x ∈ I, HasDerivAt D (E x) x) (P : ∀ x ∈ I, 0 ≤ E x) (u : a ∈ I) (v : x ∈ I) :
    f a+D a*(x-a) ≤ f x := by
  by_cases h : a = x
  · simp [h]
  obtain ⟨c,m,e⟩ := linearError i u v H K h
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (P c
    (segmentSubset i u v (uIoo_subset_uIcc_self m))) (by norm_num)) (sq_nonneg _))

abbrev ConvexChord := @definition_6_4_5
abbrev ChordAboveGraph := @figure_6_4_1
abbrev ConvexCorner := @p199_l58
abbrev ConvexSides := @p199_l60
abbrev ChordIntersection := @exercise_6_4_15
abbrev SymmetricSecondDifference := @exercise_6_4_16
abbrev SymmetricNonconverse := @exercise_6_4_16_example
abbrev ConvexSecondDerivative := @theorem_6_4_6
abbrev SupportingTangent := @exercise_6_4_17

end
end Bartle.RealAnalysis.Chapter06
