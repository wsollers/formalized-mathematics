import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Complexification
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Lines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Weight

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Metric Set Chapter01 InnerProductSpace
open scoped Topology NNReal ENNReal ComplexConjugate ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem p105_l08 (c : MultiIndex n → ℂ) (a : RealSpace n) (r : Radius n)
    (h : ∀ x : RealSpace n, (∀ i, |x i - a i| < r.val i) →
      Summable (SeriesTerm c ((realPoints n).e a) ((realPoints n).e x)))
    {z : Space n} (hz : z ∈ Polydisc ((realPoints n).e a) r) :
    Summable (SeriesTerm c ((realPoints n).e a) z) := by
  let x : RealSpace n := fun i => a i + ‖z i - (a i:ℂ)‖
  have q (i) : |x i - a i| = ‖z i - (a i:ℂ)‖ := by simp [x]
  apply Summable.of_norm_bounded (h x fun i => by rw [q,← dist_eq_norm_sub]; exact hz i).norm
  intro α
  simp only [SeriesTerm,p019_l30,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply dominates
  intro i
  change ‖z i - (a i:ℂ)‖ ≤ ‖(x i:ℂ) - (a i:ℂ)‖
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs,q]
abbrev AbsoluteConvergenceOnComplexBox := @p105_l08

def p106_l03 (P : E → ℂ) (d : ℕ) := ∀ (s : ℝ) (x : E), P (s • x) = s^d • P x
abbrev HomogeneousReal := @p106_l03

open MvPolynomial in
theorem p106_l05 (P : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    p106_l03 (fun x : RealSpace n => eval (fun i => (x i:ℂ)) P) k ↔
      ∀ d ∈ P.support, d.degree = k := by
  classical
  let Q (s : ℝ) := ∑ d ∈ P.support, monomial d ((s:ℂ)^d.degree * P.coeff d)
  have eq (s : ℝ) (x : RealSpace n) :
      eval (fun i => (x i:ℂ)) (Q s) = eval (fun i => ((s • x) i:ℂ)) P := by
    unfold Q; rw [map_sum,eval_eq _ P]
    apply Finset.sum_congr rfl
    intro d _
    rw [eval_monomial,Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
    simp only [Pi.smul_apply,smul_eq_mul,ofReal_mul,mul_pow,Finset.prod_mul_distrib,Finsupp.prod]
    ring
  constructor
  · intro h
    have e : Q 2 = C ((2:ℂ)^k) * P := by
      refine MvPolynomial.funext_set (fun _ => range (fun r : ℝ => (r:ℂ)))
        (fun _ => infinite_range_of_injective ofReal_injective) ?_
      intro y hy
      choose x hx using fun i => hy i (mem_univ i)
      rw [← _root_.funext hx,eq,map_mul,eval_C]
      simpa [Complex.real_smul] using h 2 x
    intro d hd
    have v := congrArg (coeff d) e
    rw [coeff_C_mul] at v
    simp [Q,coeff_sum,hd] at v
    have t := v.resolve_right (mem_support_iff.mp hd)
    apply pow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num)
    exact ofReal_injective (by simpa using t)
  intro h s x
  dsimp only
  rw [← eq,Complex.real_smul,ofReal_pow]
  unfold Q; rw [map_sum,eval_eq _ P,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [eval_monomial,h d hd,mul_assoc]
  rfl
abbrev HomogeneityBySupport := @p106_l05

theorem p106_l06 {f : E → ℂ} {a : E} (hf : AnalyticAt ℝ f a) :
    ∃ p : FormalMultilinearSeries ℝ E ℂ,
      (∀ m, p106_l03 (fun x => p m fun _ => x) m) ∧
      ∀ᶠ x in 𝓝 a, HasSum (fun m => p m fun _ => x-a) (f x) := by
  obtain ⟨p,h⟩ := hf
  refine ⟨p,fun m s x => ?_,h.eventually_hasSum_sub⟩
  simpa using (p m).map_smul_univ (fun _ => s) (fun _ => x)
abbrev HomogeneousExpansion := @p106_l06

def p106_l34 (c : MultiIndex n × MultiIndex n → ℂ) (a z w : Space n)
    (i : MultiIndex n × MultiIndex n) :=
  c i * Monomial (z-a) i.1 * Monomial (w-bar a) i.2
abbrev PolarizedTerm := @p106_l34

theorem p107_l16 (c : MultiIndex n × MultiIndex n → ℂ) (a : Space n) (r : Radius n)
    (h : ∀ x ∈ Polydisc a r, Summable (p106_l34 c a x (bar x))) {z w : Space n}
    (hz : z ∈ Polydisc a r) (hw : w ∈ Polydisc (bar a) r) :
    Summable (p106_l34 c a z w) := by
  let b (i : Fin n) := max ‖z i-a i‖ ‖w i-conj (a i)‖
  let x : Space n := fun i => a i + b i
  have q (i) : ‖x i-a i‖ = b i := by
    have hn : 0 ≤ b i := (norm_nonneg _).trans (le_max_left _ _)
    simp [x,abs_of_nonneg hn]
  have hx : x ∈ Polydisc a r := fun i => by
    rw [mem_ball,dist_eq_norm_sub,q]
    exact max_lt (by rw [← dist_eq_norm_sub]; exact hz i)
      (by rw [← dist_eq_norm_sub]; exact hw i)
  apply Summable.of_norm_bounded (h x hx).norm
  intro i
  simp only [p106_l34,norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (dominates _ _ (fun j => by
      simp only [Pi.sub_apply,q]; exact le_max_left _ _) _) (norm_nonneg _)
  · apply dominates
    intro j
    simp only [Pi.sub_apply,bar,← map_sub,norm_conj,q]
    exact le_max_right _ _
abbrev IndependentConjugateRadii := @p107_l16

theorem exercise_3_1_1 {U W : Set E} (hu : Chapter00.Domain U)
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f U) (o : IsOpen W) (s : W ⊆ U)
    (nW : W.Nonempty) (h : EqOn f 0 W) : EqOn f 0 U := by
  obtain ⟨x,hx⟩ := nW
  apply hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hu.2.isPreconnected (s hx)
  filter_upwards [o.mem_nhds hx] with y hy using h hy
abbrev RealIdentity := @exercise_3_1_1

theorem exercise_3_1_2 {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {U W : Set X} (hu : Chapter00.Domain U)
    {f : X → ℝ} (hf : AnalyticOnNhd ℝ f U) (o : IsOpen W) (s : W ⊆ U)
    (nW : W.Nonempty) (h : HarmonicOnNhd f W) : HarmonicOnNhd f U := by
  let v := stdOrthonormalBasis ℝ X
  have d : AnalyticOnNhd ℝ (Laplacian.laplacian f) U := by
    rw [show Laplacian.laplacian f = fun x => ∑ i, Chapter02.p058_l58 f x (v i) (v i)
      from funext (Chapter02.p078_l48 v f)]
    intro x hx
    apply Finset.analyticAt_fun_sum
    intro i _
    let ev := ContinuousLinearMap.apply ℝ ℝ (v i)
    let ev' := ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (v i)
    have d := (ev'.analyticAt _).comp (hf x hx).fderiv.fderiv
    have t := (ev.analyticAt _).comp d
    exact t
  have z := exercise_3_1_1 hu d o s nW (fun x hx => (h x hx).2.self_of_nhds)
  intro x hx
  refine ⟨(hf x hx).contDiffAt,?_⟩
  filter_upwards [hu.1.mem_nhds hx] with y hy using z hy
abbrev PropagateHarmonicity := @exercise_3_1_2

theorem p105_l21 {ε : ℝ} (h : 0 < ε) :
    AnalyticOnNhd ℝ (fun x : ℝ => (ε^2+x^2)⁻¹) univ ∧
    ∀ (V : Set ℂ), Chapter00.Domain V → MapsTo (fun x : ℝ => (x:ℂ)) univ V →
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F V → (∀ x : ℝ, F x = ↑((ε^2+x^2)⁻¹)) →
        (ε:ℂ)*I ∉ V ∧ -(ε:ℂ)*I ∉ V := by
  refine ⟨fun x _ => (analyticAt_const.add (analyticAt_id.pow 2)).inv (by change ε^2+x^2 ≠ 0; positivity),
    fun V hv m F d e => ?_⟩
  have t : EqOn (fun z => F z * ((ε:ℂ)^2+z^2)) (fun _ => 1) V := by
    refine real_test hv (d.mul (by fun_prop)) (differentiableOn_const 1) (m (mem_univ 0)) ?_
    filter_upwards with x
    rw [e,← ofReal_pow,← ofReal_pow,← ofReal_add,← ofReal_mul,inv_mul_cancel₀ (by positivity),ofReal_one]
  constructor <;> intro q <;> have u := t q <;> simp [mul_pow,I_sq] at u
abbrev PolesApproachRealAxis := @p105_l21

def rectangle (ε : ℝ) : Set ℂ := re ⁻¹' Ioo 0 1 ∩ im ⁻¹' Ioo (-ε) ε

private def divisor (z : ℂ) := sin ((1+I)/z) * sin ((1-I)/z)

private lemma divisor_ne {x : ℝ} (h : 0 < x) : divisor x ≠ 0 := by
  have k (a : ℂ) (ha : a.im ≠ 0) : sin (a/x) ≠ 0 := by
    intro e
    obtain ⟨m,hm⟩ := Complex.sin_eq_zero_iff.mp e
    have t := congrArg Complex.im ((div_eq_iff (ofReal_ne_zero.mpr h.ne')).mp hm)
    simp at t
    exact ha t
  exact mul_ne_zero (k _ (by simp)) (k _ (by simp))

set_option maxHeartbeats 800000 in
theorem exercise_3_1_3 :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Ioo 0 1) ∧
      ∀ ε > 0, ¬ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (rectangle ε) ∧
        ∀ x ∈ Ioo (0:ℝ) 1, F x = f x := by
  let f (x : ℝ) := ((divisor x)⁻¹).re
  have e (x : ℝ) : (f x : ℂ) = (divisor x)⁻¹ := by
    have eq : sin ((1-I)/(x:ℂ)) = conj (sin ((1+I)/(x:ℂ))) := by
      rw [← sin_conj]; simp [sub_eq_add_neg]
    unfold f divisor
    rw [eq,mul_conj,← ofReal_inv,ofReal_re]
  refine ⟨f,fun x hx => ?_,?_⟩
  · have nx := ofReal_ne_zero.mpr hx.1.ne'
    have d : AnalyticAt ℂ divisor x :=
      (Complex.analyticAt_sin.comp (analyticAt_const.div analyticAt_id nx)).mul
        (Complex.analyticAt_sin.comp (analyticAt_const.div analyticAt_id nx))
    exact (reCLM.analyticAt _).comp (((d.inv (divisor_ne hx.1)).restrictScalars (𝕜 := ℝ)).comp
      (ofRealCLM.analyticAt x))
  intro ε hε
  rintro ⟨F,d,t⟩
  have a : ((1/2:ℝ):ℂ) ∈ rectangle ε := by
    simp [rectangle,hε,neg_lt_zero.mpr hε]; norm_num
  have hv : Chapter00.Domain (rectangle ε) :=
    ⟨(isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im),
      ⟨⟨_,a⟩,((convex_Ioo _ _).linear_preimage reCLM.toLinearMap |>.inter
        ((convex_Ioo _ _).linear_preimage imCLM.toLinearMap)).isPreconnected⟩⟩
  have j : DifferentiableOn ℂ divisor (rectangle ε) := by
    intro z hz
    have nz : z ≠ 0 := fun r => by simpa [r] using hz.1.1
    exact (((differentiableAt_const _).div differentiableAt_fun_id nz).csin.mul
      ((differentiableAt_const _).div differentiableAt_fun_id nz).csin).differentiableWithinAt
  have l : EqOn (fun z => F z * divisor z) (fun _ => 1) (rectangle ε) := by
    refine real_test hv (d.mul j) (differentiableOn_const 1) a ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)] with x hx
    rw [t x hx,e,inv_mul_cancel₀ (divisor_ne hx.1)]
  obtain ⟨m,hm⟩ := exists_nat_gt ((max 1 ε⁻¹)/Real.pi)
  have h := (div_lt_iff₀ Real.pi_pos).mp hm
  let b := (m:ℝ) * Real.pi
  have b1 : 1 < b := (le_max_left _ _).trans_lt h
  have bp : 0 < b := zero_lt_one.trans b1
  have small : b⁻¹ < ε := (inv_lt_comm₀ bp hε).mpr ((le_max_right _ _).trans_lt h)
  let z : ℂ := (1+I)/(b:ℂ)
  have hz : z ∈ rectangle ε := by
    have u := inv_pos.mpr bp
    have v := inv_lt_one_of_one_lt₀ b1
    simp [rectangle,z,div_eq_mul_inv,← ofReal_inv,u,v,small,(neg_lt_zero.mpr hε).trans u]
  have zero : sin ((1+I)/z) = 0 := by
    have nz : (1+I:ℂ) ≠ 0 := by intro q; simpa using congrArg Complex.re q
    rw [show (1+I)/z = (b:ℂ) by unfold z; field_simp]
    rw [← ofReal_sin,show Real.sin b = 0 from Real.sin_nat_mul_pi m, ofReal_zero]
  have bad := l hz
  simp [divisor,zero] at bad
abbrev NoUniformStrip := exercise_3_1_3

abbrev example_3_1_8 := expNegInvGlue
abbrev FlatCutoff := example_3_1_8

theorem exercise_3_1_7 :
    ContDiff ℝ ∞ expNegInvGlue ∧ (∀ k, iteratedDeriv k expNegInvGlue 0 = 0) ∧
    (∀ x : ℝ, HasSum (fun k => iteratedDeriv k expNegInvGlue 0 / k.factorial * x^k) 0) ∧
    ¬ AnalyticAt ℝ expNegInvGlue 0 ∧
    ¬ ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, F t = expNegInvGlue t := by
  have d : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have z (k) : iteratedDeriv k expNegInvGlue 0 = 0 := by
    have h : EqOn (iteratedDeriv k expNegInvGlue) 0 (Iio 0) := by
      intro x hx
      have e : expNegInvGlue =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
        filter_upwards [gt_mem_nhds hx] with y hy using expNegInvGlue.zero_of_nonpos hy.le
      rw [e.iteratedDeriv_eq k]; simp
    exact h.closure (d.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)) continuous_const (by simp)
  refine ⟨d,z,fun x => by simpa [z] using (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero),
    expNegInvGlue.not_analyticAt_zero,?_⟩
  rintro ⟨F,hf,e⟩
  apply expNegInvGlue.not_analyticAt_zero
  have a : AnalyticAt ℂ F (ofRealCLM 0) := by simpa
  apply ((reCLM.analyticAt _).comp ((a.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt 0))).congr
  filter_upwards [e] with t ht
  simp [ht]
abbrev FlatJetAndNonextension := exercise_3_1_7

abbrev p109_l39 {m : ℕ} (U : Set (RealSpace n)) (f : RealSpace n → RealSpace m) :=
  ∀ i, AnalyticOnNhd ℝ (fun x => f x i) U
abbrev AnalyticComponents := @p109_l39

theorem proposition_3_1_10 {k m : ℕ} {U : Set (RealSpace n)} {V : Set (RealSpace k)}
    (_ : IsOpen U) (_ : IsOpen V) {f : RealSpace n → RealSpace k} {g : RealSpace k → RealSpace m}
    (mf : MapsTo f U V) (hf : p109_l39 U f) (hg : p109_l39 V g) : p109_l39 U (g ∘ f) :=
  fun i x hx => (hg i _ (mf hx)).comp (analyticAt_pi_iff.mpr fun j => hf j x hx)
abbrev AnalyticComposition := @proposition_3_1_10

-- Even an arbitrary pointwise test of the entire jet cannot characterize
-- analyticity on every open set. Across the seam the jets are those of zero.
theorem p110_l13 (i : Fin n) :
    ¬ ∃ P : RealSpace n → (RealSpace n → ℝ) → Prop,
      (∀ x f g, (∀ j, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x) → (P x f ↔ P x g)) ∧
      ∀ U : Set (RealSpace n), IsOpen U → ∀ f, ContDiffOn ℝ ∞ f U →
        (AnalyticOnNhd ℝ f U ↔ ∀ x ∈ U, P x f) := by
  rintro ⟨P,jet,test⟩
  let L : RealSpace n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f := expNegInvGlue ∘ L
  have cf : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp L.contDiff
  have cz : ContDiff ℝ ∞ (fun _ : RealSpace n => (0:ℝ)) := contDiff_const
  have zero := (test univ isOpen_univ _ cz.contDiffOn).mp (fun _ _ => analyticAt_const)
  have op : IsOpen (L ⁻¹' Ioi 0) := isOpen_Ioi.preimage L.continuous
  have pos : AnalyticOnNhd ℝ f (L ⁻¹' Ioi 0) := by
    intro x hx
    have h : 0 < L x := hx
    apply (((L.analyticAt x).inv h.ne').neg.rexp').congr
    filter_upwards [op.mem_nhds hx] with y hy
    simp [f,expNegInvGlue,not_le.mpr (show 0 < L y from hy)]
  have all : AnalyticOnNhd ℝ f univ := by
    apply (test univ isOpen_univ _ cf.contDiffOn).mpr
    intro x _
    rcases lt_or_ge 0 (L x) with hx|hx
    · exact (test _ op _ cf.contDiffOn).mp pos x hx
    refine (jet x f (fun _ => 0) ?_).mpr (zero x trivial)
    intro j
    let γ (t : ℝ) : RealSpace n := fun k => x k + t
    have c : Continuous γ := by unfold γ; fun_prop
    have e : EqOn (iteratedFDeriv ℝ j f ∘ γ)
        (iteratedFDeriv ℝ j (fun _ : RealSpace n => (0:ℝ)) ∘ γ) (Iio 0) := by
      intro t ht
      have h : L (γ t) < 0 := add_neg_of_nonpos_of_neg hx ht
      have a : f =ᶠ[𝓝 (γ t)] fun _ => 0 := by
        filter_upwards [L.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
        exact expNegInvGlue.zero_of_nonpos hy.le
      exact (a.iteratedFDeriv ℝ j).eq_of_nhds
    have z : γ 0 = x := by ext; simp [γ]
    simpa only [Function.comp_apply,z] using e.closure
      ((cf.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).comp c)
      ((cz.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).comp c)
      (show (0:ℝ) ∈ closure (Iio 0) by simp)
  let δ (t : ℝ) : RealSpace n := fun _ => t
  have a : AnalyticAt ℝ δ 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  exact expNegInvGlue.not_analyticAt_zero ((all _ trivial).comp a)
abbrev NoPointwiseJetCriterion := @p110_l13

theorem exercise_3_1_9 (i : Fin n) :
    ∃ (f : RealSpace n → ℝ) (F : Space n → ℂ), AnalyticOnNhd ℝ f univ ∧
      (∀ x, |f x| ≤ 1) ∧ (∃ x y, f x ≠ f y) ∧ Differentiable ℂ F ∧
      ∀ x, F ((realPoints n).e x) = f x := by
  refine ⟨fun x => Real.sin (x i),fun z => sin (z i),fun x _ =>
    Real.analyticAt_sin.comp ((ContinuousLinearMap.proj i : RealSpace n →L[ℝ] ℝ).analyticAt x),
    fun x => Real.abs_sin_le_one _,⟨0,fun _ => Real.pi/2,by simp⟩,by fun_prop,fun x => ?_⟩
  exact (ofReal_sin _).symm
abbrev BoundedRealEntireTrace := @exercise_3_1_9

theorem exercise_3_1_10 {U : Set E} (_ : IsOpen U) {γ : ℝ → E} {f : E → ℝ}
    (m : MapsTo γ (Ioo 0 1) U) (d : AnalyticOnNhd ℝ γ (Ioo 0 1)) (h : AnalyticOnNhd ℝ f U)
    {ε : ℝ} (p : 0 < ε) (z : EqOn (f ∘ γ) 0 (Ioo 0 ε)) :
    EqOn f 0 (γ '' Ioo 0 1) := by
  have e := exercise_3_1_1 ⟨isOpen_Ioo,isConnected_Ioo zero_lt_one⟩
    (show AnalyticOnNhd ℝ (f ∘ γ) (Ioo 0 1) from fun t ht => (h _ (m ht)).comp (d t ht))
    (W := Ioo 0 (min 1 ε)) isOpen_Ioo (Ioo_subset_Ioo le_rfl (min_le_left _ _))
    (nonempty_Ioo.mpr (lt_min zero_lt_one p)) (z.mono (Ioo_subset_Ioo le_rfl (min_le_right _ _)))
  rintro _ ⟨t,ht,rfl⟩
  exact e ht
abbrev IdentityAlongAnalyticArc := @exercise_3_1_10

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
