import Lebl.BasicAnalysis2.Chapter11.Exponential
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.EuclideanDomain

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Metric Polynomial Bornology
open scoped Topology Real

variable {a : ℂ} {r : ℝ} {f : ℂ → ℂ}

theorem lemma_11_5_1 (hr : 0 < r) (h : AnalyticOnNhd ℂ f (ball a r))
    (hn : ¬ EqOn f (fun _ => f a) (ball a r)) (ha : f a ≠ 0) :
    ∃ z ∈ ball a r, ‖f z‖ < ‖f a‖ := by
  by_contra! e
  have d : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z :=
    (eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono fun z hz => (h z hz).differentiableAt
  have m : IsLocalMin (norm ∘ f) a := (eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono (fun z hz => e z hz)
  exact hn (h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball a r).isPreconnected (mem_ball_self hr)
    ((Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm d m).resolve_right ha))
abbrev DescendingModulus := @lemma_11_5_1 -- 169:12-79 Nonconstant analytic expansions attain strictly smaller modulus than any nonzero center value.
abbrev exercise_11_5_1 := @lemma_11_5_1
abbrev AnalyticDescent := @exercise_11_5_1 -- 171:5-7 The descent argument already works for the full analytic series.

theorem p169_l81 (h : AnalyticAt ℂ f a) (ha : f a ≠ 0) :
    AnalyticAt ℂ (fun z => 1/f z) a := analyticAt_const.div h ha
abbrev LocalReciprocal := @p169_l81 -- 169:80-85 Analytic inversion off the zero set.

theorem theorem_11_5_2 {U : Set ℂ} (o : IsOpen U) (c : IsConnected U)
    (h : AnalyticOnNhd ℂ f U) (ha : a ∈ U) (m : IsLocalMax (norm ∘ f) a) :
    EqOn f (fun _ => f a) U := by
  apply h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const c.isPreconnected ha
  by_cases z : f a = 0
  · filter_upwards [show ∀ᶠ w in 𝓝 a, ‖f w‖ ≤ ‖f a‖ from m] with w hw
    simpa [z] using hw
  obtain ⟨ε,e,b⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds ha)
    (((h a ha).continuousAt.eventually_ne z).and (show ∀ᶠ w in 𝓝 a, ‖f w‖ ≤ ‖f a‖ from m)))
  refine (eventually_mem_set.mpr (ball_mem_nhds _ e)).mono fun w hw => ?_
  by_contra k
  have q : AnalyticOnNhd ℂ (fun t => 1/f t) (ball a ε) :=
    fun t ht => p169_l81 (h t (b ht).1) (b ht).2.1
  obtain ⟨t,ht,l⟩ := lemma_11_5_1 e q (fun u => k (by simpa using u hw)) (one_div_ne_zero z)
  simp only [one_div,norm_inv] at l
  exact (not_lt_of_ge (inv_anti₀ (norm_pos_iff.mpr (b ht).2.1) (b ht).2.2)) l
abbrev MaximumPrinciple := @theorem_11_5_2 -- 169:86-95 Descent of the reciprocal and analytic continuation force constancy.
abbrev exercise_11_5_2 := @theorem_11_5_2
abbrev ReciprocalProof := @exercise_11_5_2 -- 171:8-10 Apply the minimum principle on a smaller disk.

theorem remark_11_5_3 :
    (∀ x : ℝ, 1 ≤ |x^2+1|) ∧ (∀ x : ℝ, |1/(x^2+1)| ≤ 1) ∧
    ∀ t : ℝ, 0 < t → t < 1 → ‖((t : ℂ)*Complex.I)^2+1‖ < 1 := by
  refine ⟨fun x => by rw [abs_of_pos (by positivity)]; nlinarith [sq_nonneg x],
    fun x => by rw [abs_of_pos (by positivity)]; exact div_le_self zero_le_one (by nlinarith [sq_nonneg x]),
    fun t ht lt => ?_⟩
  rw [mul_pow,Complex.I_sq,mul_neg_one,← Complex.ofReal_pow,← Complex.ofReal_neg,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by nlinarith)]
  nlinarith
abbrev RealAxisExtrema := remark_11_5_3 -- 170:3-9 A quadratic and its inverse have real extrema not shared by their complex extensions.

private theorem polynomialOfScaledLimit (n : ℕ) (c : ℂ) (d : Differentiable ℂ f)
    (t : Tendsto (fun z => f z * (z⁻¹)^n) (cobounded ℂ) (𝓝 c)) :
    ∃ P : ℂ[X], ∀ z, f z = P.eval z := by
  induction n generalizing f with
  | zero =>
    have l : Tendsto f (cocompact ℂ) (𝓝 c) := by
      simpa [Metric.cobounded_eq_cocompact] using t
    exact ⟨C c,fun z => by rw [eval_C]; exact d.apply_eq_of_tendsto_cocompact z l⟩
  | succ n ih =>
    have a : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr d.differentiableOn)
    have w : Tendsto (fun z : ℂ => f 0 * (z⁻¹)^(n+1)) (cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f 0)).mul
        ((tendsto_inv₀_cobounded (α := ℂ)).pow (n+1))
    have l : Tendsto (fun z => dslope f 0 z * (z⁻¹)^n) (cobounded ℂ) (𝓝 c) := by
      rw [← sub_zero c]
      refine (t.sub w).congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0:ℝ))] with z hz
      rw [dslope_of_ne f (norm_pos_iff.mp hz),slope_def_field,sub_zero,pow_succ]
      ring
    obtain ⟨P,h⟩ := ih a l
    refine ⟨X*P+C (f 0),fun z => ?_⟩
    have k := sub_smul_dslope f 0 z
    simp only [smul_eq_mul,sub_zero,h] at k
    rw [eval_add,eval_mul,eval_X,eval_C,k,sub_add_cancel]

theorem p170_l44 (h : AnalyticOnNhd ℂ f univ)
    (e : Tendsto (fun z => ‖f z‖) (cobounded ℂ) atTop) :
    ∃ P : ℂ[X], ∀ z, f z = P.eval z := by
  have d : Differentiable ℂ f := fun z => (h z trivial).differentiableAt
  let u := fun w : ℂ => if w = 0 then 0 else (f w⁻¹)⁻¹
  have t : Tendsto (fun w : ℂ => f w⁻¹) (𝓝[≠] 0) (cobounded ℂ) :=
    (tendsto_norm_atTop_iff_cobounded.mp e).comp tendsto_inv₀_nhdsNE_zero
  have ne : ∀ᶠ w : ℂ in 𝓝[≠] 0, f w⁻¹ ≠ 0 :=
    ((tendsto_norm_cobounded_atTop.comp t).eventually (eventually_gt_atTop (0:ℝ))).mono
      fun _ hz => norm_pos_iff.mp hz
  have a : AnalyticAt ℂ u 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [ne,self_mem_nhdsWithin] with w hw wn
      have wn' : w ≠ 0 := wn
      refine ((d w⁻¹).comp w (differentiableAt_id.inv wn') |>.inv hw).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds wn'] with z hz using if_neg hz
    rw [← continuousWithinAt_compl_self]
    change Tendsto u (𝓝[≠] 0) (𝓝 (u 0))
    rw [show u 0 = 0 by simp [u]]
    refine (tendsto_inv₀_cobounded.comp t).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (if_neg hz).symm
  have nz : ¬∀ᶠ w in 𝓝 (0:ℂ), u w = 0 := by
    intro l
    obtain ⟨w,⟨hw,wn⟩,b⟩ := ((ne.and self_mem_nhdsWithin).and
      (l.filter_mono nhdsWithin_le_nhds)).exists
    exact inv_ne_zero hw (by simpa [u,show w ≠ 0 from wn] using b)
  obtain ⟨n,g,b,v,r⟩ := a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nz
  refine polynomialOfScaledLimit n (g 0)⁻¹ d
    (((b.continuousAt.inv₀ v).tendsto.comp tendsto_inv₀_cobounded).congr' ?_)
  filter_upwards [tendsto_inv₀_cobounded.eventually r,
    tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z hz zn
  change (g z⁻¹)⁻¹ = f z * (z⁻¹)^n
  have k : (f z)⁻¹ = (z⁻¹)^n * g z⁻¹ := by
    simpa [u,show z⁻¹ ≠ 0 from zn] using hz
  rw [← inv_inv (f z),k,mul_inv_rev, mul_assoc,inv_mul_cancel₀ (pow_ne_zero n zn),mul_one]
abbrev ProperEntirePolynomial := @p170_l44 -- 170:43-45 A reciprocal at infinity has finite vanishing order; divided slopes reduce the scaled limit to Liouville's theorem.

theorem lemma_11_5_4 {p : ℂ[X]} (hp : 0 < p.degree) :
    Tendsto (fun z => ‖p.eval z‖) (cobounded ℂ) atTop :=
  p.tendsto_norm_atTop hp tendsto_norm_cobounded_atTop
abbrev PolynomialEscape := @lemma_11_5_4 -- 170:10-40 The norm tends to infinity off bounded sets.

theorem p170_l41 (R : ℝ) : ∃ z : ℂ, R < ‖z‖ ∧ ‖Complex.cos z‖ ≤ 1 := by
  obtain ⟨x,h⟩ := exists_gt R
  exact ⟨x,h.trans_le (by simpa using Complex.re_le_norm (x : ℂ)),
    by rw [← Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs]; exact Real.abs_cos_le_one x⟩
abbrev CosineDoesNotEscape := p170_l41 -- 170:41-43 Cosine stays bounded on an unbounded ray.
theorem p170_l46 (P : ℂ[X]) :
    Asymptotics.IsEquivalent (cobounded ℂ) P.eval
      (fun z => P.leadingCoeff*z^P.natDegree) :=
  Polynomial.isEquivalent_cobounded_leading_monomial
abbrev DominantMonomial := p170_l46 -- 170:46-47 The leading monomial is an asymptotic equivalent at complex infinity.
theorem theorem_11_5_5 {p : ℂ[X]} (hp : 0 < p.degree) : ∃ z, p.eval z = 0 :=
  Complex.exists_root hp
abbrev FundamentalAlgebra := @theorem_11_5_5 -- 170:48-105 Every positive-degree complex polynomial has a zero.
theorem p170_l106 : AnalyticOnNhd ℂ Complex.exp univ ∧ ∀ z, Complex.exp z ≠ 0 :=
  ⟨fun _ _ => analyticAt_id.cexp,Complex.exp_ne_zero⟩
abbrev ZeroFreeEntire := p170_l106 -- 170:106-107 The exponential rules out extending the root theorem to arbitrary entire functions.

theorem exercise_11_5_3_corrected (h : AnalyticAt ℂ f a) :
    (∀ᶠ z in 𝓝[≠] a, f z ≠ 0) ∨ (∀ᶠ z in 𝓝 a, f z = 0) :=
  h.eventually_eq_zero_or_eventually_ne_zero.symm
abbrev IsolateAtCenter := @exercise_11_5_3_corrected -- 171:11-13 Puncture at the given center, not at the origin.

theorem exercise_11_5_3_counterexample :
    ∃ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ (1:ℂ) ∈ U ∧ AnalyticOnNhd ℂ g U ∧
      g 1 = 0 ∧ (∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ U ∧ g z = 0) ∧
      (∀ᶠ z in 𝓝[≠] (1:ℂ), z ∈ U ∧ g z ≠ 0) := by
  let A := {z : ℂ | ‖z‖ < 1/2}
  let B := {z : ℂ | 1/2 < ‖z‖}
  have a : IsOpen A := isOpen_lt continuous_norm continuous_const
  have b : IsOpen B := isOpen_lt continuous_const continuous_norm
  have x : (0:ℂ) ∈ A := by norm_num [A]
  have y : (1:ℂ) ∈ B := by norm_num [B]
  let g := fun z : ℂ => if ‖z‖ < 1/2 then 0 else z-1
  refine ⟨A ∪ B,g,a.union b,Or.inr y,?_,by norm_num [g],?_,?_⟩
  · rintro z (hz|hz)
    · refine (analyticAt_const (v := (0:ℂ))).congr ?_
      filter_upwards [a.mem_nhds hz] with w hw using (if_pos hw).symm
    refine (analyticAt_id.sub (analyticAt_const (v := (1:ℂ)))).congr ?_
    filter_upwards [b.mem_nhds hz] with w hw using (if_neg (not_lt.mpr (le_of_lt hw))).symm
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (a.mem_nhds x)] with z hz
    exact ⟨Or.inl hz,if_pos hz⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (b.mem_nhds y), self_mem_nhdsWithin] with z hz h
  exact ⟨Or.inr hz,by rw [show g z = z-1 from if_neg (not_lt.mpr (le_of_lt hz))]; exact sub_ne_zero.mpr h⟩
abbrev DistinctZeroGerms := exercise_11_5_3_counterexample -- 171:11-13 On different components the origin can have a zero germ while one is an isolated zero.

structure p171_l14 where
  p : ℂ[X]
  q : ℂ[X]
  hq : q ≠ 0
abbrev RationalPresentation := p171_l14 -- 171:14-16 Retain uncancelled numerator and nonzero denominator.

namespace p171_l14
def value (u : p171_l14) (z : ℂ) := u.p.eval z / u.q.eval z
end p171_l14
variable (u : p171_l14)
def p171_l16 := {z | u.q.eval z ≠ 0 ∧ u.value z = 0}
abbrev RationalZeros := p171_l16 -- 171:16-16 Zeros must lie in the original domain.
def p171_l17 := {z | u.q.eval z = 0}
abbrev SingularSet := p171_l17 -- 171:16-18 All denominator roots are excluded, even when cancellable.
def p171_l19 (a : ℂ) := a ∈ SingularSet u ∧ ∃ b, Tendsto u.value (𝓝[≠] a) (𝓝 b)
abbrev Removable := p171_l19 -- 171:18-19 A singularity with finite punctured limit.
def p171_l25 (a : ℂ) := a ∈ SingularSet u ∧ Tendsto (fun z => ‖u.value z‖) (𝓝[≠] a) atTop
abbrev FinitePole := p171_l25 -- 171:19-25 Divergence in norm at a finite singularity.
def p171_l26 := Tendsto (fun z => ‖u.value z‖) (cobounded ℂ) atTop
abbrev PoleAtInfinity := p171_l26 -- 171:25-41 Divergence in norm along points leaving bounded sets.

private theorem finiteRoots (p : ℂ[X]) (h : p ≠ 0) :
    {z | p.eval z = 0}.Finite := by
  classical
  exact p.roots.toFinset.finite_toSet.subset fun z hz =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr hz)

theorem p171_l18 : ∀ᶠ z in 𝓝[≠] a, u.q.eval z ≠ 0 := by
  have h := ((finiteRoots u.q u.hq).diff (t := {a})).isClosed.isOpen_compl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.mem_nhds (x := a) (by simp)),self_mem_nhdsWithin]
    with z hz k using fun b => hz ⟨b,k⟩
abbrev IsolatedDenominatorRoots := @p171_l18 -- 171:17-18 Every punctured neighborhood can be shrunk to avoid denominator roots.

theorem p171_l44 (P : ℂ[X]) (z w : ℂ) :
    (P.comp (X+C z)).eval w = P.eval (w+z) ∧
    ((P.comp (X+C z)).eval 0 = 0 ↔ P.eval z = 0) ∧
    (P.comp (X+C z)).natDegree = P.natDegree := by
  simp [eval_comp,natDegree_comp]
abbrev TranslateRootToZero := p171_l44 -- 171:44-49 Translation moves a chosen root to zero without changing degree, for either numerator or denominator.

theorem exercise_11_5_4 (h : u.p ≠ 0) :
    (RationalZeros u ∪ SingularSet u).Finite ∧
    ∀ p : ℂ[X], 0 < p.degree → {z | p.eval z = 0}.ncard ≤ p.natDegree := by
  classical
  constructor
  · apply Set.Finite.union _ (finiteRoots _ u.hq)
    exact (finiteRoots _ h).subset fun z hz =>
      (div_eq_zero_iff.mp hz.2).resolve_right hz.1
  intro p hp
  have h0 : p ≠ 0 := by rintro rfl; simp at hp
  have e : {z | p.eval z = 0} = (p.roots.toFinset : Set ℂ) := by
    ext z; simp [Polynomial.mem_roots h0,IsRoot]
  rw [e,Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans p.card_roots'
abbrev CountRationalExceptions := exercise_11_5_4 -- 171:42-44 Count distinct roots by the multiset with multiplicity.

private theorem reduction : ∃ P Q : ℂ[X], Q ≠ 0 ∧ IsCoprime P Q ∧
    ∀ z, u.q.eval z ≠ 0 → Q.eval z ≠ 0 ∧ u.value z = P.eval z/Q.eval z := by
  let d := GCDMonoid.gcd u.p u.q
  refine ⟨u.p/d,u.q/d,right_div_gcd_ne_zero u.hq,isCoprime_div_gcd_div_gcd u.hq,?_⟩
  have hd : d ≠ 0 := gcd_ne_zero_of_right u.hq
  have hp := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_left u.p u.q)
  have hq := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_right u.p u.q)
  intro z hz
  have t : d.eval z ≠ 0 ∧ (u.q/d).eval z ≠ 0 := by
    rw [← mul_ne_zero_iff,← eval_mul,hq]; exact hz
  refine ⟨t.2,?_⟩
  unfold p171_l14.value
  conv_lhs => rw [← hp,← hq,eval_mul,eval_mul]
  exact mul_div_mul_left _ _ t.1

private theorem reduceLimit {P Q : ℂ[X]} (co : IsCoprime P Q)
    (red : ∀ z, u.q.eval z ≠ 0 → Q.eval z ≠ 0 ∧ u.value z = P.eval z/Q.eval z)
    (hz : Q.eval a = 0) : Tendsto (fun z => ‖u.value z‖) (𝓝[≠] a) atTop := by
  have hp : P.eval a ≠ 0 := by
    obtain ⟨A,B,h⟩ := co
    intro e
    have v := congrArg (Polynomial.eval a) h
    simp [hz,e] at v
  have k : Tendsto (fun z => Q.eval z / P.eval z) (𝓝[≠] a) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [hz,Pi.div_def] using! ((Q.continuous.continuousAt.div P.continuous.continuousAt hp).continuousWithinAt
        (s := {a}ᶜ)).tendsto
    filter_upwards [p171_l18 u,mem_nhdsWithin_of_mem_nhds (P.continuous.continuousAt.eventually_ne hp)]
      with z h b using div_ne_zero (red z h).1 b
  apply (tendsto_norm_inv_nhdsNE_zero_atTop.comp k).congr'
  filter_upwards [p171_l18 u] with z h
  simp [Function.comp_def,(red z h).2]

private theorem noPole (h : Removable u a) (k : Tendsto (fun z => ‖u.value z‖) (𝓝[≠] a) atTop) :
    False := by
  obtain ⟨b,t⟩ := h.2
  obtain ⟨z,l,r⟩ := ((k.eventually (eventually_gt_atTop (‖b‖+1))).and
    (t.norm.eventually (gt_mem_nhds (lt_add_one _)))).exists
  exact l.not_ge r.le

theorem exercise_11_5_5 (h : Removable u a) : ∃ P Q : ℂ[X], Q.eval a ≠ 0 ∧
    ∀ z, u.q.eval z ≠ 0 → u.value z = P.eval z/Q.eval z := by
  obtain ⟨P,Q,_,co,red⟩ := reduction u
  exact ⟨P,Q,fun hz => noPole u h (reduceLimit u co red hz),fun z e => (red z e).2⟩
abbrev CancelAtRemovable := @exercise_11_5_5 -- 171:45-49 Reduce the presentation and use the incompatibility of finite and infinite limits.

theorem exercise_11_5_6 (h : a ∈ SingularSet u) : Removable u a ∨ FinitePole u a := by
  obtain ⟨P,Q,_,co,red⟩ := reduction u
  by_cases q : Q.eval a = 0
  · exact .inr ⟨h,reduceLimit u co red q⟩
  refine .inl ⟨h,_,((P.continuous.continuousAt.div Q.continuous.continuousAt q).continuousWithinAt.tendsto).congr' ?_⟩
  exact (p171_l18 u).mono fun z hz => (red z hz).2.symm
abbrev RationalDichotomy := @exercise_11_5_6 -- 171:50-52 The reduced denominator distinguishes removable points from poles.

theorem exercise_11_5_7 :
    (∃ P : ℂ[X], 0 < P.degree ∧ ∀ z, u.q.eval z ≠ 0 → u.value z = P.eval z) ↔
    PoleAtInfinity u ∧ ∀ z ∈ SingularSet u, Removable u z := by
  have ev : ∀ᶠ z in cobounded ℂ, u.q.eval z ≠ 0 := (finiteRoots _ u.hq).isBounded
  constructor
  · rintro ⟨P,d,k⟩
    exact ⟨(lemma_11_5_4 d).congr' (ev.mono fun z h => congrArg norm (k z h).symm),
      fun z hz => ⟨hz,_,P.continuous.continuousWithinAt.tendsto.congr'
        ((p171_l18 u).mono fun w hw => (k w hw).symm)⟩⟩
  rintro ⟨inf,fin⟩
  obtain ⟨P,Q,_,co,red⟩ := reduction u
  have nd : Q.degree ≤ 0 := by
    by_contra! d
    obtain ⟨z,hz⟩ := theorem_11_5_5 d
    have s : z ∈ SingularSet u := by_contra fun h => (red z h).1 hz
    exact noPole u (fin z s) (reduceLimit u co red hz)
  let T := P*C (Q.coeff 0)⁻¹
  have k (z : ℂ) (h : u.q.eval z ≠ 0) : u.value z = T.eval z := by
    rw [(red z h).2]
    simp [T,div_eq_mul_inv,show Q.eval z = Q.coeff 0 by
      conv_lhs => rw [eq_C_of_degree_le_zero nd,eval_C]]
  refine ⟨T,?_,k⟩
  by_contra! d
  obtain ⟨z,h,e⟩ := (ev.and (inf.eventually (eventually_gt_atTop ‖T.coeff 0‖))).exists
  rw [k z h,eq_C_of_degree_le_zero d,eval_C] at e
  exact (lt_irrefl ‖T.coeff 0‖) (by simpa using e)
abbrev PolynomialByPoles := exercise_11_5_7 -- 171:53-56 No finite poles forces constant reduced denominator; escape excludes constant quotients.

end Lebl.BasicAnalysis2.Chapter11
