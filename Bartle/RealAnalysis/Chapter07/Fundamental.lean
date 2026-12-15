import Bartle.RealAnalysis.Chapter07.Reflection
import Bartle.RealAnalysis.Chapter06.MeanValue
import Bartle.RealAnalysis.Chapter06.Corners
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Chapter06 Filter Set Topology MeasureTheory
variable {a b c d e x y z L : ℝ} {F G f g : ℝ → ℝ} {E : Set ℝ}

abbrev p222_l30 := Relative

theorem p223_l03 {P : Panels} (p : Chain a b P) (C : ContinuousOn F (Icc a b)) (h : Slopes F f a b) :
    ∃ Q, Chain a b Q ∧ mesh Q = mesh P ∧ S f Q = F b-F a := by
  have T (I) (i : I ∈ P) : ∃ t ∈ Ioo I.l I.r, F I.r-F I.l = f t*(I.r-I.l) := by
    obtain ⟨l,_,u⟩ := panelIn p I i
    exact theorem_6_2_4 l (C.mono u) (fun x hx => h x
      ⟨lt_of_le_of_lt (u (left_mem_Icc.mpr l.le)).1 hx.1,
       lt_of_lt_of_le hx.2 (u (right_mem_Icc.mpr l.le)).2⟩)
  choose! t u w using T
  obtain ⟨q,m⟩ := retagged p t (fun _ i => Ioo_subset_Icc_self (u _ i))
  exact ⟨_,q,m,telescoping p t fun _ i => (w _ i).symm⟩

theorem coreFTC (l : a < b) (C : ContinuousOn F (Icc a b)) (h : Slopes F f a b)
    (r : R f a b) : J f a b = F b-F a := by
  by_contra n
  obtain ⟨d,hd,D⟩ := value l r _ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm n)))
  obtain ⟨P,p,m⟩ := small l hd
  obtain ⟨Q,q,t,E⟩ := p223_l03 p C h
  have v := D Q q (t.trans_lt m)
  rw [E] at v
  exact lt_irrefl _ v

theorem hint_7_3_1 (l : a < b) (n : E.Finite) (C : ContinuousOn F (Icc a b))
    (D : ∀ x ∈ Ioo a b, x ∉ E → HasDerivAt F (f x) x) (r : R f a b) :
    J f a b = F b-F a := by
  induction E, n using Set.Finite.induction_on generalizing a b with
  | empty => exact coreFTC l C (fun x hx => D x hx (by simp)) r
  | @insert c E ne n ih =>
    by_cases h : c ∈ Ioo a b
    · obtain ⟨u,v,w⟩ := (theorem_7_2_8 h.1 h.2).mp r
      rw [w,ih h.1 (C.mono (Icc_subset_Icc le_rfl h.2.le)) (fun x hx t =>
        D _ ⟨hx.1,hx.2.trans h.2⟩ (by simp [hx.2.ne,t])) u,
        ih h.2 (C.mono (Icc_subset_Icc h.1.le le_rfl)) (fun x hx t =>
        D _ ⟨h.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',t])) v]; ring
    exact ih l C (fun x hx t => D _ hx (by simp [show x ≠ c by rintro rfl; contradiction,t])) r

theorem theorem_7_3_1 (l : a < b) (n : E.Finite) (C : ContinuousOn F (Icc a b))
    (D : ∀ x ∈ Icc a b, x ∉ E → HasDerivWithinAt F (f x) (Icc a b) x)
    (r : R f a b) : HasR f a b (F b-F a) := by
  rw [← hint_7_3_1 l n C (fun x hx t => (D _ (Ioo_subset_Icc_self hx) t).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)) r]
  exact value l r

theorem exercise_7_3_1 (l : a < b) (n : E.Finite) (C : ContinuousOn F (Icc a b))
    (D : ∀ x ∈ Icc a b, x ∉ E → HasDerivWithinAt F (f x) (Icc a b) x)
    (r : R f a b) : J f a b = F b-F a := HasR.val l (theorem_7_3_1 l n C D r)

theorem noExceptions (l : a < b) (C : ContinuousOn f (Icc a b)) (D : Relative F f (Icc a b)) :
    HasR f a b (F b-F a) :=
  theorem_7_3_1 l (finite_empty) (fun x i => theorem_6_1_2 (D x i)) (fun x i _ => D x i)
    (theorem_7_2_6 l C)

theorem exercise_7_3_2 (l : a < b) (n : ℕ) :
    HasR (fun x => x^n) a b ((b^(n+1)-a^(n+1))/(n+1:ℝ)) := by
  rw [sub_div]
  apply noExceptions (F := fun x => x^(n+1)/(n+1:ℝ)) l (by fun_prop)
  intro x _
  apply HasDerivAt.hasDerivWithinAt
  convert (hasDerivAt_pow (n+1) x).div_const (n+1:ℝ) using 1
  all_goals first | rfl | (push_cast; field_simp <;> ring)

theorem example_7_3_2_a (l : a < b) : HasR id a b ((b^2-a^2)/2) := by
  convert exercise_7_3_2 l 1 using 1 <;> norm_num [id] <;> rfl
theorem example_7_3_2_b (l : a < b) :
    HasR (fun x => 1/(x^2+1)) a b (Real.arctan b-Real.arctan a) := by
  apply noExceptions (F := Real.arctan) l
  · exact continuousOn_const.div (by fun_prop) (fun _ _ => by positivity)
  intro x _; simpa [add_comm,one_div] using (Real.hasDerivAt_arctan x).hasDerivWithinAt (s := Icc a b)

theorem signIntegral (l : a < b) : HasR Real.sign a b (|b|-|a|) := by
  have D (x : ℝ) (n : x ≠ 0) : HasDerivAt (fun t : ℝ => |t|) (Real.sign x) x := by
    rcases n.lt_or_gt with h|h
    · rw [Real.sign_of_neg h]; exact hasDerivAt_abs_neg h
    rw [Real.sign_of_pos h]; exact hasDerivAt_abs_pos h
  apply theorem_7_3_1 l (finite_singleton 0) continuous_abs.continuousOn
    (fun x _ n => (D x n).hasDerivWithinAt)
  refine exercise_7_2_15 l ?_ (finite_singleton 0) ?_
  swap
  · intro x _ n
    rcases (show x ≠ 0 from n).lt_or_gt with h|h
    · exact (continuousAt_const.congr (show (fun _ => (-1:ℝ)) =ᶠ[𝓝 x] Real.sign from
        (gt_mem_nhds h).mono fun _ t => (Real.sign_of_neg t).symm)).continuousWithinAt
    exact (continuousAt_const.congr (show (fun _ => (1:ℝ)) =ᶠ[𝓝 x] Real.sign from
      (lt_mem_nhds h).mono fun _ t => (Real.sign_of_pos t).symm)).continuousWithinAt
  refine ⟨1,one_pos,fun x _ => ?_⟩
  rcases lt_trichotomy x 0 with h|rfl|h <;> simp [Real.sign_of_neg,Real.sign_of_pos, *]

theorem example_7_3_2_c : HasR Real.sign (-10) 10 0 := by
  simpa using signIntegral (show (-10:ℝ) < 10 by norm_num)

theorem example_7_3_2_d (l : 0 < b) (h : ∀ x ∈ Ioc 0 b, f x = 1/Real.sqrt x) :
    ContinuousOn (fun x => 2*Real.sqrt x) (Icc 0 b) ∧
    (∀ x ∈ Ioc 0 b, HasDerivAt (fun y => 2*Real.sqrt y) (f x) x) ∧ ¬ R f 0 b := by
  refine ⟨by fun_prop,fun x hx => ?_,fun r => ?_⟩
  · rw [h x hx]; convert (Real.hasDerivAt_sqrt hx.1.ne').const_mul 2 using 1 <;> first | rfl | ring
  obtain ⟨M,p,B⟩ := theorem_7_1_5 l r
  obtain ⟨t,t0,t1⟩ := exists_between (lt_min (Real.sqrt_pos.mpr l)
    (show (0:ℝ) < 1/M by positivity))
  have i : t^2 ∈ Ioc 0 b := ⟨by positivity,by nlinarith [(lt_min_iff.mp t1).1,Real.sq_sqrt l.le]⟩
  have U := B _ (Ioc_subset_Icc_self i)
  rw [h _ i,Real.sqrt_sq t0.le,abs_of_pos (by positivity),div_le_iff₀ t0] at U
  nlinarith [(lt_div_iff₀ p).mp (lt_min_iff.mp t1).2]

abbrev definition_7_3_3 (f : ℝ → ℝ) (a : ℝ) := J f a

theorem orientedSub (l : a < b) (r : R f a b) (x : c ∈ Icc a b) (y : d ∈ Icc a b) :
    Oriented f c d := by
  rcases eq_or_ne c d with t|t
  · exact .inl t
  exact .inr (corollary_7_2_9 r (le_min x.1 y.1) (min_lt_max.mpr t) (max_le x.2 y.2))

theorem exercise_7_3_6 (l : a < b) (r : R f a b) (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) :
    J f c x = J f a x-J f a c := by
  have E := (theorem_7_2_12 (orientedSub l r (left_mem_Icc.mpr l.le) hc) (orientedSub l r hc hx)).2
  linarith

theorem theorem_7_3_4 (l : a < b) (r : R f a b) :
    ContinuousOn (J f a) (Icc a b) ∧ ∀ M : ℝ, (∀ x ∈ Icc a b, |f x| ≤ M) →
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |J f a x-J f a y| ≤ M*|x-y| := by
  constructor
  · simpa [uIcc_of_le l.le,J] using intervalIntegral.continuousOn_primitive_interval'
      (ii l r) (left_mem_uIcc (a := a) (b := b))
  intro M B x hx y hy
  rw [← exercise_7_3_6 l r hy hx]
  have H {u v} (A : u ∈ Icc a b) (C : v ∈ Icc a b) (w : u < v) :
      |J f u v| ≤ M*(v-u) := exercise_7_1_8 w (value w (corollary_7_2_9 r A.1 w C.2))
    fun _ t => B _ (Icc_subset_Icc A.1 C.2 t)
  rcases lt_trichotomy x y with t|rfl|t
  · rw [(definition_7_2_11 f x y).1,abs_neg,abs_sub_comm,abs_of_pos (sub_pos.mpr t)]
    exact H hx hy t
  · simp [J]
  rw [abs_of_pos (sub_pos.mpr t)]; exact H hy hx t

theorem theorem_7_3_5 (l : a < b) (r : R f a b) (hc : c ∈ Icc a b)
    (C : ContinuousWithinAt f (Icc a b) c) : HasDerivWithinAt (J f a) (f c) (Icc a b) c := by
  rw [Chapter06.definition_6_1_1 hc
    (Chapter04.accumMono (Chapter04.openIntervalAccum l hc) Ioo_subset_Icc_self)]
  intro ε he
  obtain ⟨d,hd,D⟩ := Metric.continuousWithinAt_iff.mp C (ε/2) (by positivity)
  refine ⟨d,hd,fun x hx ne h => ?_⟩
  rw [← exercise_7_3_6 l r hc hx,div_sub' (abs_pos.mp ne),mul_comm (x-c) (f c),
    abs_div,div_lt_iff₀ ne]
  have H : ∀ u ∈ uIcc x c, |f u-f c| ≤ ε/2 := by
    intro u hu
    have hu' := uIcc_subset_Icc hx hc hu
    rw [← Real.dist_eq]
    apply le_of_lt; apply D hu'
    rw [Real.dist_eq]
    simp only [uIcc,mem_Icc,abs_lt] at *
    grind
  have B {u v} (w : u < v) (k : Icc u v = uIcc x c) :
      |J f u v - f c*(v-u)| < ε*|v-u| := by
    have sub : Icc u v ⊆ Icc a b := k ▸ uIcc_subset_Icc hx hc
    have A := corollary_7_2_9 r (sub (left_mem_Icc.mpr w.le)).1 w (sub (right_mem_Icc.mpr w.le)).2
    apply (exercise_7_1_8 w ((value w A).sub (example_7_1_3_a (f c) u v))
      (fun y t => H y (k ▸ t))).trans_lt
    rw [abs_of_pos (sub_pos.mpr w)]; nlinarith
  rcases (sub_ne_zero.mp (abs_pos.mp ne)).lt_or_gt with t|t
  · rw [(definition_7_2_11 f x c).1,show -J f x c - f c*(x-c) = -(J f x c-f c*(c-x)) by ring,
      abs_neg,abs_sub_comm x c]; exact B t (uIcc_of_le t.le).symm
  exact B t (uIcc_of_ge t.le).symm

theorem theorem_7_3_6 (l : a < b) (h : ContinuousOn f (Icc a b)) : Relative (J f a) f (Icc a b) :=
  fun _ hc => theorem_7_3_5 l (theorem_7_2_6 l h) hc (h _ hc)

theorem exercise_7_3_5_a (D : Relative F f (Icc a b)) (k : ℝ) :
    Relative (fun x => F x+k) f (Icc a b) := fun x hx => (D x hx).add_const k
theorem exercise_7_3_5_b (D : Relative F f (Icc a b)) (H : Relative G f (Icc a b)) :
    ∃ k, ∀ x ∈ Icc a b, F x-G x = k := by
  obtain ⟨k,K⟩ := corollary_6_2_6 (D := f) (fun x i => (D x i).continuousWithinAt)
    (fun x i => (H x i).continuousWithinAt)
    (fun x i => (D x (Ioo_subset_Icc_self i)).hasDerivAt (Icc_mem_nhds i.1 i.2))
    (fun x i => (H x (Ioo_subset_Icc_self i)).hasDerivAt (Icc_mem_nhds i.1 i.2))
  exact ⟨k,fun x i => by linarith [K x i]⟩

theorem exercise_7_3_9_a (l : a < b) (r : R f a b) (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) :
    J f c x = J f a x-J f a c := exercise_7_3_6 l r hc hx
theorem exercise_7_3_9_b (l : a < b) (r : R f a b) (hx : x ∈ Icc a b) :
    J f x b = J f a b-J f a x := exercise_7_3_6 l r hx (right_mem_Icc.mpr l.le)
theorem exercise_7_3_9_c (l : a < b) (r : R f a b) (hx : x ∈ Icc a b) (hs : Real.sin x ∈ Icc a b) :
    J f x (Real.sin x) = J f a (Real.sin x)-J f a x := exercise_7_3_6 l r hx hs

abbrev ClosedPrimitive := @p222_l30
abbrev FundamentalIntegralEvaluation := @theorem_7_3_1
abbrev MeanValueRetagging := @p223_l03
abbrev IntegrateIdentityByPrimitive := @example_7_3_2_a
abbrev ArctangentIntegral := @example_7_3_2_b
abbrev SymmetricSignIntegral := @example_7_3_2_c
abbrev UnboundedRootDerivative := @example_7_3_2_d
abbrev IndefiniteRiemannIntegral := @definition_7_3_3
abbrev PrimitiveLipschitzBound := @theorem_7_3_4
abbrev DifferentiateIntegralAtContinuity := @theorem_7_3_5
abbrev ContinuousIntegrandPrimitive := @theorem_7_3_6
abbrev FiniteExceptionalEvaluation := @exercise_7_3_1
abbrev MonomialsByPrimitive := @exercise_7_3_2
abbrev PrimitiveTranslation := @exercise_7_3_5_a
abbrev PrimitiveDifferenceConstant := @exercise_7_3_5_b
abbrev IntegralBasepointChange := @exercise_7_3_6
abbrev BasepointToVariable := @exercise_7_3_9_a
abbrev VariableToRightLimit := @exercise_7_3_9_b
abbrev SineUpperLimit := @exercise_7_3_9_c
abbrev SplitExceptionalCuts := @hint_7_3_1

end
end Bartle.RealAnalysis.Chapter07
