import Zorich.MathematicalAnalysis1.Chapter05.Frames
import Zorich.MathematicalAnalysis1.Chapter05.RuleProblems
import Zorich.MathematicalAnalysis1.Chapter05.TaylorProblems
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Chapter05 Real Set Filter Topology
open scoped RealInnerProductSpace

-- 565:84-85 The squared speed has zero derivative, including instants of rest.
theorem midterm_2_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v a : ℝ → E) (s t : ℝ) (h : s ≤ t)
    (d : ∀ x ∈ Ioo s t, HasDerivAt v (a x) x)
    (c : ContinuousOn v (Icc s t)) (p : ∀ x ∈ Ioo s t, ⟪a x,v x⟫ = 0) :
    ‖v s‖ = ‖v t‖ := by
  rcases h.eq_or_lt with rfl|l
  · rfl
  have j (x) (hx : x ∈ Ioo s t) : HasDerivAt (fun y => ⟪v y,v y⟫) 0 x := by
    have q : ⟪v x,a x⟫ = 0 := (real_inner_comm _ _).trans (p x hx)
    simpa [q,p x hx] using (d x hx).inner ℝ (d x hx)
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope _ _ l (c.inner c) j
  simp only [real_inner_self_eq_norm_sq] at e
  have := (div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr l.ne')
  nlinarith [norm_nonneg (v s),norm_nonneg (v t)]
abbrev NormalAccelerationSpeed := @midterm_2_1

-- 565:86-566:8 Fractional-linear velocity in an invertible frame on a regular time branch.
abbrev midterm_2_2 := @example_5_2_15
abbrev MidtermFrameRate := @midterm_2_2

-- 566:9-26 Every selection of mean-value points gives the right slope limit, not every approach does.
theorem midterm_2_3 :
    Differentiable ℝ ripple ∧ ¬ ContinuousAt (deriv ripple) 0 ∧
    ∀ ξ : ℝ → ℝ, (∀ x ≠ 0, ξ x ∈ uIcc 0 x ∧ deriv ripple (ξ x) = slope ripple 0 x) →
      Tendsto ξ (𝓝[≠] 0) (𝓝 0) ∧ Tendsto (deriv ripple ∘ ξ) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨exercise_5_2_2_d.1,?_,?_⟩
  · intro h
    apply exercise_5_2_2_d.2
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · exact hx ▸ h
    have u : ContinuousAt (fun t : ℝ => 2*t*sin t⁻¹-cos t⁻¹) x := by fun_prop
    exact u.congr (by
      filter_upwards [eventually_ne_nhds hx] with y hy
      simp [(exercise_5_2_2_b y).deriv,hy])
  intro ξ k
  have r : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · have b := (show ∀ᶠ x in 𝓝[≠] (0:ℝ), x ≠ 0 from self_mem_nhdsWithin).mono
      fun x hx => (k x hx).1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (0:ℝ))).min r)
      (by simpa using (tendsto_const_nhds (x := (0:ℝ))).max r)
      (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)
  exact (hasDerivAt_iff_tendsto_slope.mp example_5_1_7.1).congr'
    ((show ∀ᶠ x in 𝓝[≠] (0:ℝ), x ≠ 0 from self_mem_nhdsWithin).mono fun x hx => (k x hx).2.symm)
abbrev MeanPointSelectionFallacy := @midterm_2_3

private lemma pointTaylor (f : ℝ → ℝ) (n : ℕ) (a D : ℝ)
    (h : ∀ i < n, ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv i f) t)
    (d : HasDerivAt (iteratedDeriv n f) D a) :
    Tendsto (fun t => (f t-taylorWithinEval f n univ a t)/(t-a)^(n+1))
      (𝓝[≠] a) (𝓝 (D/((n+1).factorial:ℝ))) := by
  induction n generalizing f with
  | zero => simpa [show slope f a = (fun t => (f t-f a)/(t-a)) from funext (slope_def_field f a)] using hasDerivAt_iff_tendsto_slope.mp d
  | succ n ih =>
    have j : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t := by simpa using h 0 (by omega)
    have k (i) (hi : i < n) : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv i (deriv f)) t := by
      rw [← iteratedDeriv_succ']; exact h _ (by omega)
    rw [iteratedDeriv_succ'] at d
    have l := (ih (deriv f) k d).div_const ((n:ℝ)+2)
    have p (t : ℝ) := hasDerivAt_taylorWithinEval_succ (s := univ) (x₀ := a) (x := t) f n
    simp only [derivWithin_univ] at p
    refine HasDerivAt.lhopital_zero_nhdsNE
      (f' := fun x => deriv f x-taylorWithinEval (deriv f) n univ a x)
      (g' := fun x => ((n:ℝ)+2)*(x-a)^(n+1))
      ((j.filter_mono nhdsWithin_le_nhds).mono fun x hx => hx.hasDerivAt.sub (p x))
      (.of_forall fun x => by
        convert! ((hasDerivAt_id' x).sub_const a).pow (n+2) using 1
        push_cast; ring)
      ((show ∀ᶠ x in 𝓝[≠] a, x ≠ a from self_mem_nhdsWithin).mono fun x hx =>
        mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hx))) ?_ ?_ ?_
    · simpa [Pi.sub_def] using ((j.self_of_nhds.continuousAt.sub (p a).continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {a}ᶜ)))
    · simpa using (((tendsto_id (α := ℝ) (x := 𝓝 a)).sub_const a).pow (n+2)).mono_left
        (nhdsWithin_le_nhds (s := {a}ᶜ))
    · rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ]
      convert l using 1
      · funext x; rw [div_div,mul_comm ((n:ℝ)+2)]
      · congr 1; rw [div_div]; ring

-- 566:27-34 The last derivative need only exist at the centre; use the actual remainder selection.
theorem midterm_2_4 (f θ : ℝ → ℝ) (n : ℕ) (a D : ℝ)
    (h : ∀ i < n, ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ (iteratedDeriv i f) t)
    (d : HasDerivAt (iteratedDeriv n f) D a) (ne : D ≠ 0)
    (s : ∀ᶠ t in 𝓝[≠] a, θ t ∈ Ioo 0 1 ∧
      f t-taylorWithinEval f n univ a t =
        (iteratedDeriv n f (a+θ t*(t-a))-iteratedDeriv n f a)*(t-a)^n/n.factorial) :
    Tendsto θ (𝓝[≠] a) (𝓝 (1/((n:ℝ)+1))) := by
  let ξ := fun t => a+θ t*(t-a)
  have u : Tendsto ξ (𝓝[≠] a) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      have r : Tendsto id (𝓝[≠] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_iff_dist_tendsto_zero.mp r) (.of_forall fun _ => dist_nonneg) ?_
      filter_upwards [s] with t ht
      simp only [ξ,id,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos ht.1.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.1.2.le
    filter_upwards [s,self_mem_nhdsWithin] with t ht ha
    exact fun e => mul_ne_zero ht.1.1.ne' (sub_ne_zero.mpr (show t ≠ a from ha))
      (by change a + θ t*(t-a) = a at e; linarith)
  have l := ((pointTaylor f n a D h d).mul_const (n.factorial:ℝ)).div
    ((hasDerivAt_iff_tendsto_slope.mp d).comp u) ne
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,show D/(((n:ℝ)+1)*n.factorial)*n.factorial/D =
    1/((n:ℝ)+1) by field_simp] at l
  apply l.congr'
  filter_upwards [s,self_mem_nhdsWithin,((hasDerivAt_iff_tendsto_slope.mp d).comp u).eventually
    (eventually_ne_nhds ne)] with x hx ha hn
  have z : x-a ≠ 0 := sub_ne_zero.mpr ha
  have k := hx.1.1.ne'
  simp only [Pi.div_apply,Function.comp_apply,slope_def_field,ξ,add_sub_cancel_left] at hn ⊢
  have w := (div_ne_zero_iff.mp hn).1
  rw [hx.2,pow_succ]
  field_simp
abbrev LimitingLagrangeFraction := @midterm_2_4

-- 566:46-49 Restrict derivatives to the segment first, including possible one-sided endpoint tangents.
theorem midterm_2_6 {I : Set ℝ} {a b : ℝ} (f v : ℝ → ℝ)
    (sub : Icc a b ⊆ I) (h : ∀ x ∈ I, HasDerivWithinAt f (v x) I x) :
    OrdConnected (v '' Icc a b) :=
  (convex_Icc a b).ordConnected.image_hasDerivWithinAt fun x hx => (h x (sub hx)).mono sub
abbrev SegmentTangentSlopes := @midterm_2_6

-- 566:50-54 Zero weights allowed, with zero to the zero power interpreted as one.
theorem midterm_2_7 {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ^ w i ≤ ∑ i, w i*x i :=
  Real.geom_mean_le_arith_mean_weighted _ w x (fun i _ => hw i) hs (fun i _ => hx i)
abbrev NonnegativeWeightedArithmeticGeometric := @midterm_2_7

end
end Zorich.MathematicalAnalysis1.Midterms
