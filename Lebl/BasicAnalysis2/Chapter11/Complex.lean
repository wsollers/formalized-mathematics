import Lebl.BasicAnalysis1.Chapter05.Fundamental
import Lebl.BasicAnalysis2.Chapter10.Intervals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Complex Lebl.BasicAnalysis1.Chapter05
open scoped Topology ComplexConjugate Real

abbrev p139_l13 := Complex.equivRealProd
abbrev PlaneCoordinates := p139_l13 -- 139:13-16 The plane coordinates have real axis y=0 and imaginary axis x=0.

theorem p139_l18 (x y s t : ℝ) :
    (⟨x,y⟩ : ℂ) + ⟨s,t⟩ = ⟨x+s,y+t⟩ ∧
    (⟨x,y⟩ : ℂ) * ⟨s,t⟩ = ⟨x*s-y*t,x*t+y*s⟩ ∧
    (0 : ℂ) = ⟨0,0⟩ ∧ (1 : ℂ) = ⟨1,0⟩ ∧ I = ⟨0,1⟩ ∧
    (x : ℂ) = ⟨x,0⟩ ∧ (x : ℂ) + I*y = ⟨x,y⟩ := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  apply Complex.ext <;> simp
abbrev ArithmeticInCoordinates := p139_l18 -- 139:17-24 The two operations, identities, coordinate axes and rectangular notation.

theorem p139_l25 : I^2 = -1 ∧ I^2 + 1 = 0 := by simp
abbrev ImaginaryUnitRoot := p139_l25 -- 139:25-27 The imaginary unit solves the quadratic.

theorem definition_11_1_1 (x y : ℝ) :
    let z := (x : ℂ) + I*y
    z.re = x ∧ z.im = y ∧ conj z = x - I*y ∧ ‖z‖ = √(x^2+y^2) := by
  simp [norm_def,normSq_apply,sq,sub_eq_add_neg,mul_comm]
abbrev RectangularComponents := definition_11_1_1 -- 140:3-18 Real and imaginary coordinates, reflected point and length.

theorem p140_l20 (z : ℂ) :
    (conj z).re = z.re ∧ (conj z).im = -z.im ∧
    (conj z = z ↔ z.im = 0) ∧ (conj z = z ↔ ∃ r : ℝ, z = r) :=
  ⟨rfl,rfl,conj_eq_iff_im,conj_eq_iff_real⟩
abbrev RealAxisFixedPoints := p140_l20 -- 140:19-23 Reflection fixes exactly the real axis.

theorem p140_l24 (z w : ℂ) :
    ‖z‖ = dist z 0 ∧ dist z w = ‖z-w‖ ∧
    dist z w = √((z.re-w.re)^2 + (z.im-w.im)^2) ∧ CompleteSpace ℂ := by
  refine ⟨(dist_zero_right _).symm,dist_eq_norm ..,?_,inferInstance⟩
  simp [dist_eq_norm,norm_def,normSq_apply,sq]
abbrev EuclideanComplexDistance := p140_l24 -- 140:24-31 Euclidean distance and completeness in rectangular coordinates.

theorem p140_l32 (z w : ℂ) : ‖z+w‖ ≤ ‖z‖+‖w‖ ∧ |‖z‖-‖w‖| ≤ ‖z-w‖ :=
  ⟨norm_add_le ..,abs_norm_sub_norm_le ..⟩
abbrev TriangleBounds := p140_l32 -- 140:31-40 Both triangle inequalities for modulus.

theorem p140_l41 (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 ∧ z*conj z = (‖z‖ : ℂ)^2 :=
  ⟨by rw [Complex.sq_norm,normSq_apply]; ring,mul_conj' z⟩
abbrev SquaredModulus := p140_l41 -- 140:41-42 Product with the conjugate computes the squared length.

theorem remark_11_1_2 (o : LinearOrder ℂ) : ¬ IsStrictOrderedRing ℂ := by
  intro h
  have t := sq_nonneg I
  rw [I_sq] at t
  exact (not_lt_of_ge t) (neg_neg_of_pos one_pos)
abbrev NoOrderedComplexField := remark_11_1_2 -- 140:43-45 No field-compatible total order exists.

theorem p141_l05 {α : Type*} {l : Filter α} {u : α → ℂ} {z : ℂ} :
    Tendsto u l (𝓝 z) ↔ Tendsto (fun n => (u n).re) l (𝓝 z.re) ∧
      Tendsto (fun n => (u n).im) l (𝓝 z.im) := by
  refine ⟨fun h => ⟨(continuous_re.tendsto _).comp h,(continuous_im.tendsto _).comp h⟩,?_⟩
  rintro ⟨a,b⟩
  simpa only [Function.comp_def,re_add_im] using
    ((continuous_ofReal.tendsto _).comp a).add (((continuous_ofReal.tendsto _).comp b).mul_const I)
abbrev ComponentwiseLimits := @p141_l05 -- 141:5-22 Convergence is equivalent to convergence in both coordinates.

theorem p141_l23 : Continuous (fun z : ℂ => ‖z‖) ∧ Continuous (fun z : ℂ => conj z) :=
  ⟨continuous_norm,continuous_star⟩
abbrev ModulusAndReflectionContinuous := p141_l23 -- 141:23-24 Modulus and conjugation are continuous.

theorem proposition_11_1_3 {u v : ℕ → ℂ} {z w : ℂ}
    (a : Tendsto u atTop (𝓝 z)) (b : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => u n + v n) atTop (𝓝 (z+w)) ∧
    Tendsto (fun n => u n * v n) atTop (𝓝 (z*w)) ∧
    ((∀ n, v n ≠ 0) → w ≠ 0 → Tendsto (fun n => u n / v n) atTop (𝓝 (z/w))) ∧
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖z‖) ∧ Tendsto (fun n => conj (u n)) atTop (𝓝 (conj z)) :=
  ⟨a.add b,a.mul b,fun _ h => a.div b h,a.norm,p141_l23.2.continuousAt.tendsto.comp a⟩
abbrev FiveComplexLimitRules := @proposition_11_1_3 -- 141:25-46 Addition, multiplication, division, modulus and reflection commute with limits.

def p141_l47 (u : ℕ → ℂ) (z : ℂ) :=
  Tendsto (fun k => ∑ j ∈ Finset.range k, u j) atTop (𝓝 z)
abbrev OrderedSum := p141_l47 -- 141:47-61 Ordered summation by finite prefixes, with u 0 the first term.

def p141_l62 (u : ℕ → ℂ) := ∃ r, Tendsto (fun k => ∑ j ∈ Finset.range k, ‖u j‖) atTop (𝓝 r)
abbrev AbsoluteSum := p141_l62 -- 141:62-63 Absolute convergence tests the series of lengths.

def p142_l03 (u : ℕ → ℂ) := CauchySeq (fun k => ∑ j ∈ Finset.range k, u j)
abbrev CauchySeries := p142_l03 -- 142:3-5 Cauchy condition on finite prefixes.

theorem proposition_11_1_4 (u : ℕ → ℂ) : CauchySeries u ↔
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, ∀ k > n, ‖∑ j ∈ Finset.Ico n k, u j‖ < ε := by
  let S := fun k => ∑ j ∈ Finset.range k, u j
  have d {n k : ℕ} (e : n ≤ k) : ‖∑ j ∈ Finset.Ico n k, u j‖ = dist (S k) (S n) := by
    rw [Finset.sum_Ico_eq_sub _ e,dist_eq_norm]
  change CauchySeq S ↔ _
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε he
    obtain ⟨M,t⟩ := h ε he
    exact ⟨M,fun n hn k hk => (d hk.le).trans_lt (t _ (hn.trans hk.le) _ hn)⟩
  · intro h ε he
    obtain ⟨M,t⟩ := h ε he
    refine ⟨M,fun n hn k hk => ?_⟩
    rcases lt_trichotomy n k with e|e|e
    · rw [dist_comm,← d e.le]; exact t n hn k e
    · simpa [e] using he
    · rw [← d e.le]; exact t k hk n e
abbrev CauchyTailCriterion := proposition_11_1_4 -- 142:6-27 A tail starts just after the n-th term and includes the k-th.

theorem p142_l30 (u : ℕ → ℂ) : AbsoluteSum u ↔ Summable (fun j => ‖u j‖) := by
  constructor
  · rintro ⟨r,h⟩
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun i => norm_nonneg (u i)) r).mpr h |>.summable
  · exact fun h => ⟨_,h.hasSum.tendsto_sum_nat⟩
abbrev TransferRealTests := p142_l30 -- 142:30-34 Nonnegative real series tests apply directly to the norm series.

theorem proposition_11_1_5 {u : ℕ → ℂ} (h : AbsoluteSum u) : ∃ z, OrderedSum u z :=
  ⟨_,((p142_l30 u).mp h).of_norm.hasSum.tendsto_sum_nat⟩
abbrev AbsoluteImpliesOrdered := @proposition_11_1_5 -- 142:28-29 Absolute convergence implies ordinary convergence.

theorem p142_l37 {X : Type*} (f : X → ℂ) :
    f = fun x => ((f x).re : ℂ) + I*(f x).im := by
  funext x; rw [mul_comm I,re_add_im]
abbrev ResolveIntoRealFunctions := @p142_l37 -- 142:37-38 Decompose a function pointwise.

def p142_l54 {X : Type*} (H : (X → ℝ) → ℝ → Prop) (f : X → ℂ) (z : ℂ) :=
  H (fun t => (f t).re) z.re ∧ H (fun t => (f t).im) z.im
abbrev ComplexifyIntegral := @p142_l54 -- 142:54-54 Any real integral relation extends by components.

def p142_l39 (f : ℝ → ℂ) (a b : ℝ) := RI (fun x => (f x).re) a b ∧ RI (fun x => (f x).im) a b
abbrev CRI := p142_l39 -- 142:39-41 Proper Riemann integrability requires both real integrals.

def p142_l42 (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ⟨area (fun x => (f x).re) a b,area (fun x => (f x).im) a b⟩
abbrev CArea := p142_l42 -- 142:41-53 The complex Darboux integral combines the two real values.

open MeasureTheory

theorem properReal {a b : ℝ} {g : ℝ → ℝ} (h : RI g a b) :
    IntervalIntegrable g volume a b := by
  have k := Chapter10.integrable ((Chapter10.p091_l07 h.1 g).2.2.1.mpr h)
  have v := volume_preserving_funUnique (Fin 1) ℝ
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mpr
  apply (v.integrableOn_comp_preimage (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp
  rw [show (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc a b = Chapter10.segmentBox a b by
    ext x; exact Chapter10.segmentMem.symm]
  exact k

theorem p142_l53 {a b : ℝ} {f : ℝ → ℂ} (h : CRI f a b) :
    IntervalIntegrable f volume a b ∧ CArea f a b = ∫ t in a..b, f t := by
  have u := properReal h.1
  have v := properReal h.2
  have lift {g : ℝ → ℝ} (i : IntervalIntegrable g volume a b) :
      IntervalIntegrable (fun t => (g t : ℂ)) volume a b := ⟨i.1.ofReal,i.2.ofReal⟩
  constructor
  · rw [p142_l37 f]
    exact (lift u).add ((lift v).const_mul I)
  conv_rhs => rw [p142_l37 f,intervalIntegral.integral_add (lift u) ((lift v).const_mul I),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal]
  unfold CArea p142_l42
  rw [p185_l60 h.1 u,p185_l60 h.2 v]
  apply Complex.ext <;> simp
abbrev ProperComplexIntegral := @p142_l53 -- 142:39-54 The one-axis Darboux criterion supplies interval integrability and agreement with the component definition.

theorem continuousArea {a b : ℝ} (e : a ≤ b) {f : ℝ → ℂ} (c : ContinuousOn f (Icc a b)) :
    CRI f a b ∧ CArea f a b = ∫ t in a..b, f t := by
  have h : CRI f a b := ⟨lemma_5_2_7 e (continuous_re.comp_continuousOn c),
    lemma_5_2_7 e (continuous_im.comp_continuousOn c)⟩
  exact ⟨h,(p142_l53 h).2⟩

theorem p142_l55 {f : ℝ → ℂ} {s : Set ℝ} {x : ℝ} {d : ℂ} :
    HasDerivWithinAt f d s x ↔ HasDerivWithinAt (fun t => (f t).re) d.re s x ∧
      HasDerivWithinAt (fun t => (f t).im) d.im s x := by
  constructor
  · exact fun h => ⟨reCLM.hasFDerivAt.comp_hasDerivWithinAt x h,
      imCLM.hasFDerivAt.comp_hasDerivWithinAt x h⟩
  rintro ⟨r,i⟩
  simpa only [re_add_im,Pi.add_def] using! r.ofReal_comp.add (i.ofReal_comp.mul_const I)
abbrev DerivativeByComponents := @p142_l55 -- 142:55-59 Both real derivatives characterize the complex velocity, including relative endpoints.

theorem p142_l60 {f : ℝ → ℂ} {x : ℝ} {d : ℂ} (h : HasDerivAt f d x) (t : ℝ) :
    fderiv ℝ f x t = (t : ℂ)*d := by rw [h.hasFDerivAt.fderiv]; simp [real_smul]
abbrev VelocityAsOperator := @p142_l60 -- 142:60-61 The real linear derivative acts by multiplication.

def exercise_11_1_1 : Field ℂ := inferInstance
abbrev ComplexField := exercise_11_1_1 -- 142:64-64 The coordinate operations above form a field.

theorem exercise_11_1_2 (z w : ℂ) : ‖z*w‖ = ‖z‖*‖w‖ := norm_mul ..
abbrev NormOfProduct := exercise_11_1_2 -- 142:65-65 Multiplicative modulus.
abbrev exercise_11_1_3 := @proposition_11_1_3
abbrev FinishLimitRules := @exercise_11_1_3 -- 142:66-67 Apply the five proved limit identities.
abbrev exercise_11_1_4 := proposition_11_1_4
abbrev ProveTailCriterion := exercise_11_1_4 -- 142:68-69 Use the finite block criterion in both directions.
abbrev exercise_11_1_5 := @proposition_11_1_5
abbrev ProveAbsoluteConvergenceRule := @exercise_11_1_5 -- 143:3-4 Use norm summability and completeness.

def p143_l05 (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![z.re,-z.im;z.im,z.re]
abbrev Multiplier := p143_l05 -- 143:5-10 Real matrix for complex multiplication.

theorem exercise_11_1_6_a (z w : ℂ) :
    (Multiplier z).mulVec ![w.re,w.im] = ![(z*w).re,(z*w).im] := by
  ext i; fin_cases i <;> simp [Multiplier,p143_l05,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
abbrev MultiplierAction := exercise_11_1_6_a -- 143:11-11 The matrix acts on a column as complex multiplication.

theorem exercise_11_1_6_b : Function.Injective Multiplier ∧
    ∀ z w, Multiplier (z*w) = Multiplier z * Multiplier w := by
  constructor
  · intro z w h
    exact Complex.ext (congrArg (fun A => A 0 0) h) (congrArg (fun A => A 1 0) h)
  intro z w
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Multiplier,p143_l05,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
abbrev FaithfulMatrixProduct := exercise_11_1_6_b -- 143:12-14 Multiplication passes through the injective representation.

theorem exercise_11_1_6_c (z mu : ℂ) :
    (((Multiplier z).map Complex.ofReal - mu • 1).det = 0) ↔ mu = z ∨ mu = conj z := by
  have eq : ((Multiplier z).map Complex.ofReal - mu • 1).det = (mu-z)*(mu-conj z) := by
    simp [Matrix.det_fin_two,Multiplier,p143_l05]
    apply Complex.ext <;> simp <;> ring
  rw [eq,mul_eq_zero,sub_eq_zero,sub_eq_zero]
abbrev MultiplierEigenvalues := exercise_11_1_6_c -- 143:15-22 The eigenvalues over the complex field are the two conjugates, possibly equal.

theorem exercise_11_1_7 {u : ℕ → ℂ} {M : ℝ} (h : ∀ n, ‖u n‖ ≤ M) :
    ∃ z : ℂ, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 z) := by
  obtain ⟨z,_,k,i,l⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq
    (x := u) (fun n => by simpa [Metric.mem_closedBall] using h n)
  exact ⟨z,k,i,l⟩
abbrev BoundedComplexSubsequence := @exercise_11_1_7 -- 143:23-27 Extract a converging subsequence in a compact disk.

private def wave (t : ℝ) := exp ((2*π*t : ℝ)*I)
private def speed (t : ℝ) := wave t * ((2*π : ℝ)*I)
private theorem waveVelocity (t : ℝ) : HasDerivAt wave (speed t) t := by
  unfold wave; simpa [speed,wave] using! (((hasDerivAt_id' t).const_mul (2*π)).ofReal_comp.mul_const I).cexp
private theorem moving (t : ℝ) : speed t ≠ 0 := by
  unfold speed wave; exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (by norm_cast; positivity) I_ne_zero)

theorem exercise_11_1_8_a : ∃ f d : ℝ → ℂ, f 0 = 0 ∧ f 1 = 0 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (d t) t ∧ d t ≠ 0 := by
  refine ⟨fun t => wave t - 1,speed,by simp [wave],?_,fun t _ => ⟨(waveVelocity t).sub_const 1,moving t⟩⟩
  simp [wave,exp_two_pi_mul_I]
abbrev NonstationaryReturn := exercise_11_1_8_a -- 143:28-30 A translated circle returns to zero with nonvanishing velocity throughout.

theorem exercise_11_1_8_b {a b M : ℝ} (e : a ≤ b) {f d : ℝ → ℂ}
    (c : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (m : ∀ t ∈ Ioo a b, ‖d t‖ ≤ M) : ‖f b-f a‖ ≤ M*|b-a| := by
  rcases e.eq_or_lt with rfl|e
  · simp
  let z := f b-f a
  obtain ⟨w,l,q⟩ := Complex.exists_norm_mul_eq_self z
  obtain ⟨t,ht,k⟩ := exists_hasDerivAt_eq_slope (fun t => (f t * conj w).re)
    (fun t => (d t * conj w).re) e (continuous_re.comp_continuousOn (c.mul continuousOn_const))
    (fun t ht => reCLM.hasFDerivAt.comp_hasDerivAt t ((h t ht).mul_const _))
  have u : z * conj w = (‖z‖ : ℂ) := by
    calc
      _ = (w*conj w)*(‖z‖ : ℂ) := by rw [mul_right_comm,q]
      _ = _ := by simp [mul_conj',l]
  rw [← Complex.sub_re,← sub_mul,u,ofReal_re] at k
  rw [abs_of_pos (sub_pos.mpr e),← div_le_iff₀ (sub_pos.mpr e),← k]
  exact (re_le_norm _).trans (by simpa [norm_mul,l] using m t ht)
abbrev ComplexMeanValueBound := @exercise_11_1_8_b -- 143:31-45 Project onto the chord before applying the real slope theorem.

theorem exercise_11_1_9 : ∃ f : ℝ → ℂ, Continuous f ∧ CRI f 0 1 ∧ CArea f 0 1 = 0 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
  have c : Continuous speed := by unfold speed wave; fun_prop
  obtain ⟨r,v⟩ := continuousArea zero_le_one c.continuousOn
  refine ⟨speed,c,r,?_,fun t _ => moving t⟩
  rw [v,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => waveVelocity t)
    (c.intervalIntegrable _ _)]
  simp [wave,exp_two_pi_mul_I]
abbrev VanishingAverageWithoutZero := exercise_11_1_9 -- 143:46-49 The velocity of a complete turn has zero integral but no zero.

end Lebl.BasicAnalysis2.Chapter11
