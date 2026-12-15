import Zorich.MathematicalAnalysis1.Chapter08.Fitting
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Ring.Units

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff
variable {m n p : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E] [CompleteSpace V]
  {F : E × V → V} {z : E × V} {U : Set (E × V)}

-- 500:54-501:14 The circle over a closed-disk abscissa is the union of the two indicated branches.
theorem figure_8_4 (x y : ℝ) (hx : |x| ≤ 1) : x^2+y^2-1=0 ↔ y=√(1-x^2) ∨ y= -√(1-x^2) := by
  have h := Real.sq_sqrt (show 0 ≤ 1-x^2 by nlinarith [sq_abs x,abs_nonneg x])
  rw [← sq_eq_sq_iff_eq_or_eq_neg]; constructor <;> intro <;> linarith

-- 501:15-26 Any sign selector, e.g. rational versus irrational, solves the equation; different selectors on the open interval give different functions.
theorem p501_l15 (A B : Set ℝ) : let g := fun (S : Set ℝ) (x : ℝ) => by classical exact if x ∈ S then √(1-x^2) else -√(1-x^2)
    (∀ x, |x| ≤ 1 → x^2+g A x ^2-1=0) ∧
    (∀ x, |x| < 1 → g A x = g B x → (x ∈ A ↔ x ∈ B)) := by
  classical
  intro g; constructor
  · intro x h; rw [figure_8_4 x _ h]; unfold g; split <;> simp
  · intro x h; have a := Real.sqrt_pos_of_pos (show 0<1-x^2 by nlinarith [sq_abs x,abs_nonneg x])
    intro e; by_cases u : x ∈ A <;> by_cases v : x ∈ B <;> simp [g,u,v] at e ⊢ <;> linarith

-- 501:27-30 Opposite points have the same abscissa, so the whole level cannot be a function graph.
theorem p501_l27 : ¬ ∃ f : ℝ → ℝ, ∀ x y, x^2+y^2-1 = 0 → f x = y := by
  rintro ⟨f,h⟩; linarith [h 0 1 (by norm_num),h 0 (-1) (by norm_num)]

-- 501:31-40 The sign of either nonzero coordinate selects a unique continuous root locally. Swap coordinates for charts at the endpoints.
theorem p501_l31 (a b : ℝ) (h : a^2+b^2=1) (hb : b ≠ 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g a = b ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b),
      q.1^2+q.2^2=1 ↔ q.2=g q.1 := by
  have e : (0:ℝ)<1-a^2 := by nlinarith [sq_pos_of_ne_zero hb]
  have u := (show Continuous (fun q : ℝ × ℝ => 1-q.1^2) by fun_prop).continuousAt (x := (a,b)) |>.eventually (lt_mem_nhds e)
  rcases lt_or_gt_of_ne hb with k|k
  · refine ⟨fun x => -√(1-x^2),by fun_prop,by dsimp only; rw [show 1-a^2=b^2 by linarith,Real.sqrt_sq_eq_abs,abs_of_neg k,neg_neg],?_⟩
    filter_upwards [u,continuous_snd.continuousAt.eventually (gt_mem_nhds k)] with q qh qs
    have eq := Real.sq_sqrt qh.le; have pos := Real.sqrt_nonneg (1-q.1^2)
    constructor <;> intro <;> nlinarith
  · refine ⟨fun x => √(1-x^2),by fun_prop,by dsimp only; rw [show 1-a^2=b^2 by linarith,Real.sqrt_sq_eq_abs,abs_of_pos k],?_⟩
    filter_upwards [u,continuous_snd.continuousAt.eventually (lt_mem_nhds k)] with q qh qs
    have eq := Real.sq_sqrt qh.le; have pos := Real.sqrt_nonneg (1-q.1^2)
    constructor <;> intro <;> nlinarith

-- 501:35-37 Near either endpoint, both signs of arbitrarily small ordinates give the same abscissa.
theorem p501_l35 (a : ℝ) (h : a^2=1) (S : Set (ℝ × ℝ)) (hs : S ∈ 𝓝 (a,0)) :
    ∃ x y : ℝ, (x,y) ∈ S ∧ (x,-y) ∈ S ∧ y ≠ -y ∧ x^2+y^2=1 := by
  let g := fun t : ℝ => a*√(1-t^2)
  have c : Continuous g := by unfold g; fun_prop
  have u : ∀ᶠ t in 𝓝 (0:ℝ), (g t,t) ∈ S := (c.prodMk continuous_id).continuousAt (by simpa [g] using hs)
  have v : ∀ᶠ t in 𝓝 (0:ℝ), (g t,-t) ∈ S := (c.prodMk continuous_id.neg).continuousAt (by simpa [g] using hs)
  obtain ⟨t,⟨⟨e,f⟩,l⟩,p⟩ := (((u.and v).and (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  change 0<t at p; refine ⟨g t,t,e,f,by linarith,?_⟩
  unfold g; rw [mul_pow,h,Real.sq_sqrt (by nlinarith)]; ring

-- 502:4-37 The circle increments have a quadratic error and its tangent, after cancelling 2, is solvable whenever the dependent coordinate is nonzero.
theorem p502_l04 (x y u v : ℝ) (h : y ≠ 0) :
    (x+u)^2+(y+v)^2-1 = (x^2+y^2-1)+2*(x*u+y*v)+(u^2+v^2) ∧
    (x*u+y*v=0 ↔ v= -x*u/y) := by
  refine ⟨by ring,?_⟩; rw [eq_div_iff h]; constructor <;> intro <;> nlinarith

abbrev dx (F : E × V → V) (z : E × V) := fderiv ℝ F z ∘L .inl ℝ E V
abbrev dy (F : E × V → V) (z : E × V) := fderiv ℝ F z ∘L .inr ℝ E V

lemma unitEnd (A : V →L[ℝ] V) : IsUnit A ↔ A.IsInvertible := by
  constructor
  · rintro ⟨u,rfl⟩
    exact IsInvertible.of_inverse (g := (↑(u⁻¹) : V →L[ℝ] V)) u.val_inv u.inv_val
  · intro h; exact ⟨⟨A,A.inverse,h.self_comp_inverse,h.inverse_comp_self⟩,rfl⟩

lemma nearbyUnits {A : E → V →L[ℝ] V} {x : E} (c : ContinuousAt A x) (h : (A x).IsInvertible) :
    ∀ᶠ t in 𝓝 x, (A t).IsInvertible := by
  exact (c.eventually (Units.isOpen.eventually_mem ((unitEnd _).mpr h))).mono fun t ht => (unitEnd _).mp ht

lemma scalarUnit (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  have e (x : ℝ) : L x = x*L 1 := by simpa using L.map_smul x 1
  apply IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) <;>
    ext x <;> simp only [comp_apply,smul_apply,id_apply,smul_eq_mul] <;> rw [e] <;> field_simp

lemma localBranch (hu : U ∈ 𝓝 z) (hf : ContDiffAt ℝ p F z) (hp : (p : ℕ∞ω) ≠ 0)
    (hz : F z = 0) (hy : (dy F z).IsInvertible) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ball z.1 a ×ˢ ball z.2 b ⊆ U ∧ ∃ g : E → V,
      MapsTo g (ball z.1 a) (ball z.2 b) ∧ ContDiffOn ℝ p g (ball z.1 a) ∧
      (∀ x ∈ ball z.1 a, ∀ y ∈ ball z.2 b, F (x,y) = 0 ↔ y = g x) ∧
      ∀ x ∈ ball z.1 a, (dy F (x,g x)).IsInvertible ∧
        HasFDerivAt g (-(dy F (x,g x)).inverse ∘L dx F (x,g x)) x := by
  let g := hf.implicitFunction hp hy
  have c : ContDiffAt ℝ p g z.1 := hf.contDiffAt_implicitFunction hp hy
  have e : g z.1 = z.2 := hf.implicitFunction_apply_self hp hy
  have k : ContinuousAt (dy F) z := (hf.continuousAt_fderiv hp).clm_comp continuousAt_const
  have R : ∀ᶠ q in 𝓝 z, (F q = 0 ↔ q.2=g q.1) ∧ (dy F q).IsInvertible ∧ q ∈ U ∧ ContDiffAt ℝ p F q := by
    filter_upwards [hf.eventually_apply_eq_iff_implicitFunction hp hy,nearbyUnits k hy,hu,hf.eventually (by simp)] with q h i u s
    exact ⟨by rw [← hz];exact h.trans eq_comm,i,u,s⟩
  obtain ⟨b,hb,B⟩ := Metric.eventually_nhds_iff.mp R
  have M : ∀ᶠ x in 𝓝 z.1, g x ∈ ball z.2 b := c.continuousAt (by rw [e]; exact ball_mem_nhds _ hb)
  obtain ⟨a,ha,A⟩ := Metric.eventually_nhds_iff.mp ((M.and (c.eventually (by simp))).and (ball_mem_nhds z.1 hb))
  have D (x) (hx : x ∈ ball z.1 a) (y) (hy : y ∈ ball z.2 b) := B (y := (x,y))
    (by rw [Prod.dist_eq];exact max_lt (A hx).2 hy)
  refine ⟨a,b,ha,hb,fun q h => (D _ h.1 _ h.2).2.2.1,g,fun x h => (A h).1.1,
    fun x h => (A h).1.2.contDiffWithinAt,fun x h y i => (D x h y i).1,?_⟩
  intro x h
  obtain ⟨r,i,_,s⟩ := D x h (g x) (A h).1.1
  have w := r.mpr rfl
  let g' := s.implicitFunction hp i
  have t : Tendsto (fun u => (u,g u)) (𝓝 x) (𝓝 (x,g x)) := tendsto_id.prodMk_nhds (A h).1.2.continuousAt.tendsto
  have eq : g =ᶠ[𝓝 x] g' := by
    filter_upwards [t.eventually (s.eventually_apply_eq_iff_implicitFunction hp i),isOpen_ball.mem_nhds h] with u hu a
    exact (hu.mp (((D u a _ (A a).1.1).1.mpr rfl).trans w.symm)).symm
  exact ⟨i,(s.hasStrictFDerivAt_implicitFunction hp i).hasFDerivAt.congr_of_eventuallyEq eq⟩

-- 503:4-42 The scalar implicit theorem on centered open intervals, retaining Cᵖ regularity, uniqueness and the derivative on the whole interval.
theorem proposition_8_5_1 {H : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {S : Set (ℝ × ℝ)} (h : S ∈ 𝓝 q) (c : ContDiffAt ℝ p H q)
    (hp : (p : ℕ∞ω) ≠ 0) (hz : H q=0) (hy : dy H q 1 ≠ 0) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ball q.1 a ×ˢ ball q.2 b ⊆ S ∧ ∃ g : ℝ → ℝ,
      MapsTo g (ball q.1 a) (ball q.2 b) ∧ ContDiffOn ℝ p g (ball q.1 a) ∧
      (∀ x ∈ ball q.1 a, ∀ y ∈ ball q.2 b, H (x,y) = 0 ↔ y = g x) ∧
      ∀ x ∈ ball q.1 a, HasDerivAt g (-(dx H (x,g x) 1)/dy H (x,g x) 1) x := by
  obtain ⟨a,b,u,v,j,g,t,s,k,d⟩ := localBranch h c hp hz (scalarUnit _ hy)
  refine ⟨a,b,u,v,j,g,t,s,k,fun x hx => ?_⟩
  obtain ⟨i,l⟩ := d x hx
  have n : dy H (x,g x) 1 ≠ 0 := fun e => one_ne_zero (i.injective (e.trans (map_zero _).symm))
  convert! l.hasDerivAt using 1
  simp only [comp_apply,neg_apply,neg_div]; congr 1; symm; rw [i.inverse_apply_eq]
  conv_rhs => rw [← mul_one (_/_),← smul_eq_mul,map_smul,smul_eq_mul]
  exact (div_mul_cancel₀ _ n).symm

-- 503:43-54 A second solution continuous at the same base value agrees on a smaller neighborhood.
theorem p503_l43 {g h : E → V} (u : ∀ᶠ q in 𝓝 z, F q = 0 ↔ q.2=g q.1)
    (e : h z.1 = z.2) (c : ContinuousAt h z.1) (k : ∀ᶠ x in 𝓝 z.1, F (x,h x)=0) : h =ᶠ[𝓝 z.1] g := by
  have t : Tendsto (fun x => (x,h x)) (𝓝 z.1) (𝓝 z) := by simpa [e] using tendsto_id.prodMk_nhds c
  filter_upwards [t.eventually u,k] with x hu hx; exact hu.mp hx

-- 503:55-57 The two opposite roots at zero differ, and a selector may switch away from its initial branch immediately.
theorem p503_l55 : (√(1-(0:ℝ)^2) ≠ -√(1-(0:ℝ)^2)) ∧ ∀ x : ℝ, 0 < |x| → |x|<1 → -√(1-x^2) ≠ √(1-x^2) := by
  refine ⟨by norm_num,fun x h k => ?_⟩
  linarith [Real.sqrt_pos_of_pos (show 0<1-x^2 by nlinarith [sq_abs x])]

-- 503:59-504:27 The elementary construction on each monotone vertical segment with opposite boundary signs gives exactly one interior zero.
theorem p503_l59 (g : ℝ → ℝ) (a b : ℝ) (h : a<b) (c : ContinuousOn g (Icc a b)) (k : StrictMonoOn g (Icc a b))
    (l : g a < 0) (r : 0 < g b) : ∃! y, y ∈ Ioo a b ∧ g y = 0 := by
  obtain ⟨y,t,e⟩ := intermediate_value_Ioo h.le c (show (0:ℝ) ∈ Ioo (g a) (g b) from ⟨l,r⟩)
  exact ⟨y,⟨t,e⟩,fun z hz => k.injOn (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self t) (hz.2.trans e.symm)⟩

-- 504:28-66 Arbitrarily narrow vertical solution strips imply continuity of the selected root.
theorem p504_l28 (g : E → V) (x : E) (h : ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ MapsTo g (ball x δ) (ball (g x) ε)) :
    ContinuousAt g x := Metric.continuousAt_iff.mpr fun ε he => by
  obtain ⟨δ,d,m⟩ := h ε he; exact ⟨δ,d,fun _ e => m e⟩

-- 504:67-505:33 On a secant with vanishing directional increment, the mean-point partials determine the slope.
theorem p504_l67 (A B h k : ℝ) (e : A*h+B*k=0) (hh : h≠0) (hb : B≠0) : k/h= -A/B := by field_simp; nlinarith

-- 505:34-56 Differentiate the two restricted partials A=Fₓ, B=Fᵧ along the graph to obtain the second implicit derivative.
theorem p505_l34 (A B : ℝ → ℝ) (x a b c d : ℝ) (u : HasDerivAt A (a+b*d) x) (v : HasDerivAt B (b+c*d) x) (h : B x ≠ 0) :
    HasDerivAt (fun t => -(A t/B t)) (-(((a+b*d)*B x-A x*(b+c*d))/(B x)^2)) x := (u.div v h).neg

-- 505:58-506:46 Both explicit branches of the unit circle give the slope −x/y at every nonvertical point.
theorem example_8_5_1 (x : ℝ) (h : |x|<1) : HasDerivAt (fun u : ℝ => √(1-u^2)) (-x/√(1-x^2)) x ∧
    HasDerivAt (fun u : ℝ => -√(1-u^2)) (-x/(-√(1-x^2))) x := by
  have k := ((hasDerivAt_pow 2 x).const_sub 1).sqrt (by nlinarith [sq_abs x,abs_nonneg x])
  constructor
  · convert! k using 1 <;> norm_num <;> ring
  · convert! k.neg using 1 <;> norm_num <;> ring

abbrev CircleBranches := @figure_8_4
abbrev CircleSelectors := @p501_l15
abbrev CircleNotGraph := @p501_l27
abbrev CircleCharts := @p501_l31
abbrev CircleEndpointFailure := @p501_l35
abbrev LevelLinearization := @p502_l04
abbrev ScalarImplicit := @proposition_8_5_1
abbrev BranchGermUniqueness := @p503_l43
abbrev BranchChoiceMatters := @p503_l55
abbrev BracketedRoot := @p503_l59
abbrev SmallerRectangle := @p504_l28
abbrev ImplicitSecantRatio := @p504_l67
abbrev SecondImplicitDerivative := @p505_l34
abbrev CircleDerivative := @example_8_5_1

end
end Zorich.MathematicalAnalysis1.Chapter08
