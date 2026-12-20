import Lebl.BasicAnalysis2.Chapter11.Approximation
import Lebl.BasicAnalysis2.Chapter11.Operators
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Polynomial Set Filter MeasureTheory
open scoped Topology Asymptotics

abbrev p189_l27 := @Real.isLittleO_pow_exp_atTop
abbrev PowersBelowExponential := @p189_l27 -- 189:27-34 Each fixed power is negligible relative to exponential growth.
theorem exercise_11_7_2 (P : ℝ[X]) (M : ℝ) : ∃ x : ℝ, M < |Real.exp x-P.eval x| := by
  have z := P.isLittleO_atTop_of_degree_lt (X^(P.natDegree+1)) (by
    rw [degree_X_pow]; exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  have v : P.eval =o[atTop] Real.exp := z.trans (by
    rw [show (X^(P.natDegree+1) : ℝ[X]).eval = (fun x => x^(P.natDegree+1)) by funext x; simp]
    exact (Real.isLittleO_pow_exp_atTop (n := P.natDegree+1)))
  obtain ⟨x,h,t⟩ := ((v.def (by norm_num : (0:ℝ) < 1/2)).and
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*M)))).exists
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at h
  refine ⟨x,lt_of_lt_of_le (by linarith [le_abs_self (P.eval x)]) (le_abs_self (Real.exp x-P.eval x))⟩
abbrev RealLineObstruction := exercise_11_7_2 -- 189:26-34 Even the error against one polynomial has no global bound.

private def node (i : ℕ) := (precision i : ℂ)
private theorem nodeMem (i : ℕ) : precision i ∈ Icc (0:ℝ) 1 :=
  ⟨(sharp i).le,div_le_self zero_le_one (by simp)⟩
private theorem nodeInj : Function.Injective node := by
  intro i j h
  simpa [node,precision,one_div] using h

variable {P : ℕ → ℂ[X]} {d : ℕ} {f : ℝ → ℂ}
private theorem recover (b : ∀ n, (P n).natDegree ≤ d) (n : ℕ) :
    P n = Lagrange.interpolate (Finset.range (d+1)) node (fun i => (P n).eval (node i)) :=
  Lagrange.eq_interpolate nodeInj.injOn (by
    rw [Finset.card_range]; exact degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le (b n)))

theorem p189_l38 (b : ∀ n, (P n).natDegree ≤ d)
    (t : TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (x:ℂ)) (fun _ => 0) atTop (Icc 0 1))
    (k : ℕ) : Tendsto (fun n => (P n).coeff k) atTop (𝓝 0) := by
  have h (i : ℕ) := (t.tendsto_at (nodeMem i)).mul_const
    ((Lagrange.basis (Finset.range (d+1)) node i).coeff k)
  have w := tendsto_finsetSum (Finset.range (d+1)) (fun i _ => h i)
  have e (n) : (P n).coeff k = ∑ i ∈ Finset.range (d+1),
      (P n).eval (node i)*(Lagrange.basis (Finset.range (d+1)) node i).coeff k := by
    conv_lhs => rw [recover b n]
    simp [Lagrange.interpolate_apply,coeff_sum]
  simpa [e,node] using w
abbrev CoefficientsFromNodes := @p189_l38 -- 189:38-40 Fixed interpolation nodes turn every coefficient into a finite linear combination of values.

theorem exercise_11_7_3 (b : ∀ n, (P n).natDegree ≤ d)
    (t : TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (x:ℂ)) f atTop (Icc 0 1)) :
    ∃ Q : ℂ[X], Q.natDegree ≤ d ∧ ∀ x ∈ Icc (0:ℝ) 1, f x = Q.eval (x:ℂ) := by
  let S := Finset.range (d+1)
  let u i := f (precision i)
  refine ⟨Lagrange.interpolate S node u,?_,fun x hx => ?_⟩
  · have h := Lagrange.degree_interpolate_lt u (nodeInj.injOn (s := (S : Set ℕ)))
    rw [show S.card = d+1 by simp [S]] at h
    by_cases e : Lagrange.interpolate S node u = 0
    · simp [e]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt e).mpr (by exact_mod_cast h))
  have e (n) : (P n).eval (x:ℂ) = ∑ i ∈ S,
      (P n).eval (node i)*(Lagrange.basis S node i).eval (x:ℂ) := by
    conv_lhs => rw [recover b n]
    simp [Lagrange.interpolate_apply,eval_finsetSum,S]
  apply tendsto_nhds_unique (t.tendsto_at hx)
  simp_rw [e,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
  exact tendsto_finsetSum _ fun i _ => (t.tendsto_at (nodeMem i)).mul_const _
abbrev BoundedDegreeClosure := @exercise_11_7_3 -- 189:35-37 Evaluation and interpolation commute with the limit for a fixed degree bound.

theorem p189_l36 (t : TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (x:ℂ)) f atTop (Icc 0 1))
    (h : ¬ ∃ Q : ℂ[X], ∀ x ∈ Icc (0:ℝ) 1, f x = Q.eval (x:ℂ)) :
    Tendsto (fun n => (P n).natDegree) atTop atTop := by
  refine tendsto_atTop.2 fun d => ?_
  by_contra z
  have w : ∃ᶠ n in atTop, (P n).natDegree < d := by simpa [Filter.Frequently] using z
  obtain ⟨s,hs,r⟩ := extraction_of_frequently_atTop w
  obtain ⟨Q,_,q⟩ := exercise_11_7_3 (P := P ∘ s) (fun n => (r n).le)
    (Metric.tendstoUniformlyOn_iff.mpr fun ε e =>
      hs.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp t ε e))
  exact h ⟨Q,q⟩
abbrev DegreeEscapes := @p189_l36 -- 189:36-37 Any persistent finite degree bound on a subsequence forces a polynomial limit.

theorem p189_l44 (g : ℝ → ℝ) (c : ContinuousOn g (Icc 0 1))
    (h : ∀ n : ℕ, (∫ x in (0:ℝ)..1, g x*x^n) = 0) :
    (∫ x in (0:ℝ)..1, g x^2) = 0 := by
  have w (P : ℝ[X]) : ContinuousOn (fun x => g x*P.eval x) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact c.mul P.continuous.continuousOn
  have v (P : ℝ[X]) : (∫ x in (0:ℝ)..1, g x*P.eval x) = 0 := by
    induction P using Polynomial.induction_on' with
    | add P Q hp hq =>
      simp_rw [eval_add,mul_add]
      rw [intervalIntegral.integral_add (w P).intervalIntegrable (w Q).intervalIntegrable,hp,hq,zero_add]
    | monomial n r =>
      simp_rw [eval_monomial,mul_left_comm (g _) r]
      rw [intervalIntegral.integral_const_mul,h,mul_zero]
  obtain ⟨P,t⟩ := realApprox 0 1 g c
  obtain ⟨M,m⟩ := isCompact_Icc.bddAbove_image c.norm
  have u : TendstoUniformlyOn (fun n x => g x*(P n).eval x) (fun x => g x^2) atTop (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp t (ε/(|M|+1)) (by positivity)] with n hn x hx
    rw [dist_eq_norm,sq,← mul_sub,norm_mul]
    have b : ‖g x‖ ≤ |M| := (m (mem_image_of_mem _ hx)).trans (le_abs_self _)
    have y := hn x hx
    rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at y
    nlinarith [mul_le_mul_of_nonneg_right b (norm_nonneg (g x-(P n).eval x)),
      norm_nonneg (g x-(P n).eval x)]
  exact tendsto_nhds_unique (u.tendsto_intervalIntegral_of_continuousOn
    (Eventually.of_forall fun n => w (P n))) (by simp_rw [v]; exact tendsto_const_nhds)
abbrev VanishingSquareIntegral := p189_l44 -- 189:44-47 Multiplication by the bounded input preserves uniform approximation.
theorem exercise_11_7_4 (g : ℝ → ℝ) (c : ContinuousOn g (Icc 0 1))
    (h : ∀ n : ℕ, (∫ x in (0:ℝ)..1, g x*x^n) = 0) : ∀ x ∈ Icc (0:ℝ) 1, g x = 0 := by
  intro x hx
  by_contra e
  have k := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuousOn_const (c := (0:ℝ))) (c.pow 2) (fun _ _ => sq_nonneg _)
    ⟨x,hx,sq_pos_of_ne_zero e⟩
  simpa [p189_l44 g c h] using k
abbrev ZeroMoments := exercise_11_7_4 -- 189:41-47 Continuous data with zero polynomial moments vanish identically.

def monoCurve (n : ℕ) : C(Segment,ℝ) := ⟨fun x => x.val^n,by fun_prop⟩
theorem exercise_11_7_5 (L : C(Segment,ℝ) →L[ℝ] ℝ)
    (h : ∀ n, L (monoCurve n) = 1/(n+1:ℝ)) (g : C(Segment,ℝ)) :
    L g = ∫ x in (0:ℝ)..1, g (clamp x) := by
  let u (P : ℝ[X]) : C(Segment,ℝ) := ⟨fun x => P.eval x.val,P.continuous.comp continuous_subtype_val⟩
  have v (P : ℝ[X]) : L (u P) = ∫ x in (0:ℝ)..1, P.eval x := by
    induction P using Polynomial.induction_on' with
    | add P Q hp hq =>
      rw [show u (P+Q) = u P + u Q by ext; simp [u],map_add,hp,hq,
        ← intervalIntegral.integral_add (P.continuous.intervalIntegrable _ _) (Q.continuous.intervalIntegrable _ _)]
      simp [eval_add]
    | monomial n r =>
      rw [show u (monomial n r) = r • monoCurve n by ext; simp [u,monoCurve,eval_monomial],map_smul,h]
      simp_rw [eval_monomial,intervalIntegral.integral_const_mul,integral_pow]
      simp [div_eq_mul_inv]
  have c := g.continuous.comp (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1)))
  obtain ⟨P,t⟩ := realApprox 0 1 _ c.continuousOn
  have l : Tendsto (fun n => u (P n)) atTop (𝓝 g) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
    intro ε e
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp t ε e] with n hn x
    simpa [u,Function.comp_def,Set.projIcc_of_mem _ x.property] using hn x.val x.property
  have k := L.continuous.continuousAt.tendsto.comp l
  simp only [Function.comp_def,v] at k
  rw [← uIcc_of_le zero_le_one] at t
  exact tendsto_nhds_unique k (t.tendsto_intervalIntegral_of_continuousOn
    (Eventually.of_forall fun n => (P n).continuous.continuousOn))
abbrev IntegrationFromMonomials := exercise_11_7_5 -- 189:48-55 Determine a continuous linear functional first on monomials, then on the closed span.

private theorem primitive (P : ℂ[X]) (a : ℝ) (z : ℂ) :
    ∃ Q : ℂ[X], derivative Q = P ∧ Q.eval (a:ℂ) = z := by
  suffices ∃ R : ℂ[X], derivative R = P by
    obtain ⟨R,r⟩ := this
    exact ⟨R + C (z-R.eval (a:ℂ)),by simp [r],by simp⟩
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,by simp [hu,hv]⟩
  | monomial n c =>
    refine ⟨C (c/(n+1:ℂ))*X^(n+1),?_⟩
    rw [derivative_C_mul,derivative_X_pow,← mul_assoc,← C_mul,Nat.add_sub_cancel,
      Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n),C_mul_X_pow_eq_monomial]

def DerivativeChain (a b : ℝ) (k : ℕ) (F : ℕ → ℝ → ℂ) :=
  (∀ i ≤ k, ContinuousOn (F i) (Icc a b)) ∧
  ∀ i < k, ∀ x ∈ Ioo a b, HasDerivAt (F i) (F (i+1) x) x
def UniformJet (a b : ℝ) (k : ℕ) (F : ℕ → ℝ → ℂ) (P : ℕ → ℂ[X]) :=
  ∀ j ≤ k, TendstoUniformlyOn (fun n (x : ℝ) => (derivative^[j] (P n)).eval (x:ℂ))
    (F j) atTop (Icc a b)

private theorem approximateJet (a b : ℝ) (k : ℕ) (F : ℕ → ℝ → ℂ) (h : DerivativeChain a b k F) :
    ∃ P, UniformJet a b k F P := by
  induction k generalizing F with
  | zero =>
    obtain ⟨P,t⟩ := (theorem_11_7_1 a b).2 (F 0) (h.1 0 le_rfl)
    exact ⟨P,fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; exact t⟩
  | succ k ih =>
    obtain ⟨P,r⟩ := ih (fun i => F (i+1))
      ⟨fun i hi => h.1 _ (by omega),fun i hi => h.2 _ (by omega)⟩
    choose Q d v using fun n => primitive (P n) a (F 0 a)
    refine ⟨Q,fun j hj => ?_⟩
    cases j with
    | succ j =>
      simp_rw [Function.iterate_succ_apply,d]
      exact r j (by omega)
    | zero =>
      have t : TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (x:ℂ)) (F 1) atTop (Icc a b) :=
        r 0 (Nat.zero_le _)
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_
      let η := ε/(|b-a|+1)
      have u : 0 < η := by unfold η; positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp t η u] with n hn x hx
      have sub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
      have c := (h.1 1 (by omega)).mono sub
      have z : Continuous (fun s : ℝ => (P n).eval (s:ℂ)) := (P n).continuous.comp Complex.continuous_ofReal
      have bnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x)
        (f := fun y => F 1 y - (P n).eval (y:ℂ)) (C := η) (fun y hy => by
          rw [uIoc_of_le hx.1] at hy
          simpa only [dist_eq_norm] using (hn y (sub (Ioc_subset_Icc_self hy))).le)
      have ic := (show ContinuousOn (F 1) (uIcc a x) by rwa [uIcc_of_le hx.1]).intervalIntegrable (μ := volume)
      rw [intervalIntegral.integral_sub ic (z.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 ((h.1 0 (by omega)).mono sub)
          (fun y hy => h.2 0 (by omega) y ⟨hy.1,hy.2.trans_le hx.2⟩) ic,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => (Q n).eval (s:ℂ))
          (fun s _ => by simpa [d] using ((Q n).hasDerivAt s).comp_ofReal) (z.intervalIntegrable _ _),
        v,sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr hx.1)] at bnd
      rw [dist_eq_norm]
      exact bnd.trans_lt (by
        have q : η*(|b-a|+1) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith [hx.2,le_abs_self (b-a)])

def jetError (a b : ℝ) (F : ℕ → ℝ → ℂ) (P : ℕ → ℂ[X]) (j n : ℕ) :=
  ⨆ x : Icc a b, ‖F j x - (derivative^[j] (P n)).eval (x.val : ℂ)‖

theorem exercise_11_7_12_b (a b : ℝ) (k : ℕ) (F : ℕ → ℝ → ℂ) (h : DerivativeChain a b k F) :
    ∃ P, UniformJet a b k F P ∧
      Tendsto (fun n => ∑ j ∈ Finset.range (k+1), jetError a b F P j n) atTop (𝓝 0) := by
  obtain ⟨P,t⟩ := approximateJet a b k F h
  refine ⟨P,t,?_⟩
  have e (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      Tendsto (jetError a b F P j) atTop (𝓝 0) := by
    have l := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    let u : C(Icc a b,ℂ) := ⟨fun x => F j x,(h.1 j l).restrict⟩
    let v : ℕ → C(Icc a b,ℂ) := fun n =>
      ⟨fun x => (derivative^[j] (P n)).eval (x.val : ℂ),
        (derivative^[j] (P n)).continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩
    have q : Tendsto v atTop (𝓝 u) := ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (t j l))
    have r := ((tendsto_const_nhds (x := u)).sub q).norm
    rw [sub_self,norm_zero] at r
    simp_rw [ContinuousMap.norm_eq_iSup_norm] at r
    exact r
  simpa using tendsto_finsetSum (f := jetError a b F P) (a := fun _ => (0:ℝ))
    (Finset.range (k+1)) e
abbrev ApproximateFiniteJets := exercise_11_7_12_b -- 191:8-24 Integrate polynomial approximants of the derivative and sum the uniform errors over all orders through k.
theorem exercise_11_7_12_a (a b : ℝ) (F : ℕ → ℝ → ℂ) (h : DerivativeChain a b 1 F) :
    ∃ P, UniformJet a b 1 F P ∧
      Tendsto (fun n => jetError a b F P 0 n + jetError a b F P 1 n) atTop (𝓝 0) := by
  simpa [Finset.sum_range_succ] using exercise_11_7_12_b a b 1 F h
abbrev ApproximateFirstJet := exercise_11_7_12_a -- 191:3-7 The sum of the value and first-derivative errors tends to zero.

private theorem polynomialLimitContinuous {g : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (t : TendstoUniformlyOn (fun n x => (P n).eval x) g atTop (Icc (-1) 1)) :
    ContinuousOn g (Icc (-1) 1) :=
  t.continuousOn (Eventually.of_forall fun n => (P n).continuous.continuousOn).frequently

theorem exercise_11_7_13_a_counterexample :
    ∃ g : ℝ → ℝ, Function.Even g ∧ ∀ P : ℕ → ℝ[X],
      ¬ TendstoUniformlyOn (fun n x => (P n).eval x) g atTop (Icc (-1) 1) := by
  let g := fun x : ℝ => if x = 0 then (1:ℝ) else 0
  refine ⟨g,fun x => by simp [g,neg_div],fun P t => ?_⟩
  have h := polynomialLimitContinuous t
  have v := (h 0 (by norm_num)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨fade,Eventually.of_forall (fun i => Icc_subset_Icc_left (by norm_num : (-1:ℝ) ≤ 0) (nodeMem i))⟩)
  have k := tendsto_nhds_unique v (show Tendsto (g ∘ precision) atTop (𝓝 0) from by
    simpa [Function.comp_def,g,(sharp _).ne'] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ))))
  simp [g] at k
abbrev EvenSpike := exercise_11_7_13_a_counterexample -- 191:25-27 No polynomial sequence converges uniformly to the even point indicator.
theorem exercise_11_7_13_b_counterexample :
    ∃ g : ℝ → ℝ, Function.Odd g ∧ ∀ P : ℕ → ℝ[X],
      ¬ TendstoUniformlyOn (fun n x => (P n).eval x) g atTop (Icc (-1) 1) := by
  let g := fun x : ℝ => x/|x|
  refine ⟨g,fun x => by simp [g,neg_div],fun P t => ?_⟩
  have h := polynomialLimitContinuous t
  have v := (h 0 (by norm_num)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨fade,Eventually.of_forall (fun i => Icc_subset_Icc_left (by norm_num : (-1:ℝ) ≤ 0) (nodeMem i))⟩)
  have e : g ∘ precision = fun _ => 1 := funext fun i => by
    simp [g,abs_of_pos (sharp i),(sharp i).ne']
  rw [e] at v
  have k := tendsto_nhds_unique v tendsto_const_nhds
  simp [g] at k
abbrev OddJump := exercise_11_7_13_b_counterexample -- 191:28-29 The jump of the odd sign function rules out every uniform polynomial approximation.

end Lebl.BasicAnalysis2.Chapter11
