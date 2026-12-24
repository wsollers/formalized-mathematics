import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.PNat.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
open Complex Filter Set
open scoped ComplexConjugate ContDiff Topology

abbrev p006_l05 := ℕ+
abbrev PositiveIndex := p006_l05

def p006_l08 {E : Type*} [TopologicalSpace E] (U : Set E) : Prop :=
  IsOpen U ∧ IsConnected U
abbrev Domain := @p006_l08

abbrev p006_l16 := Complex.equivRealProdCLM
abbrev RealPlaneCoordinates := p006_l16

theorem p006_l17 (z : ℂ) : z = (z.re : ℂ) + I * z.im := by
  rw [mul_comm, re_add_im]
abbrev ReconstructComplexNumber := p006_l17

theorem p006_l18 (z : ℂ) : (z ^ 2 = -1 ↔ z = I ∨ z = -I) ∧ I ≠ -I := by
  constructor
  · simpa only [I_sq] using (sq_eq_sq_iff_eq_or_eq_neg (a := z) (b := I))
  · intro h
    have e := congrArg Complex.im h
    norm_num at e
abbrev TwoImaginaryUnits := p006_l18

theorem p006_l21 : ∃ e : ℂ ≃A[ℝ] ℂ, e I = -I ∧ ∀ z, ‖e z‖ = ‖z‖ :=
  ⟨conjCAE, conj_I, norm_conj⟩
abbrev ExchangeImaginaryUnits := p006_l21

theorem p006_l23 (z : ℂ) : conj z = (z.re : ℂ) - I * z.im := by
  apply Complex.ext <;> simp
abbrev ConjugateCoordinates := p006_l23

theorem p006_l28 (z : ℂ) :
    z * conj z = (↑(‖z‖ ^ 2) : ℂ) ∧ ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [sq, norm_mul_self_eq_normSq, mul_conj, Complex.norm_def, normSq_apply, sq, sq]
  exact ⟨rfl, rfl⟩
abbrev EuclideanModulus := p006_l28

theorem p006_l36 (x y : ℝ) (z : ℂ) (hz : z = (x : ℂ) + I * y) :
    z.re = x ∧ z.im = y ∧
    (z.re : ℂ) = (z + conj z) / 2 ∧ (z.im : ℂ) = (z - conj z) / (2 * I) :=
  ⟨by simp [hz], by simp [hz], re_eq_add_conj z, im_eq_sub_conj z⟩
abbrev ExtractCoordinates := p006_l36

section Smooth
open Function Metric
variable {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℂ}

namespace RealPartials

-- At a successor order, require genuine derivatives on each coordinate
-- line and apply the lower-order condition to the resulting functions.
def regular (U : Set (Fin n → ℝ)) : ℕ → ((Fin n → ℝ) → ℝ) → Prop
  | 0, g => ContinuousOn g U
  | k + 1, g => ∀ i : Fin n, ∃ p : (Fin n → ℝ) → ℝ,
      (∀ x ∈ U, HasDerivAt (fun t => g (update x i t)) (p x) (x i)) ∧ regular U k p

private def replace (x y : Fin n → ℝ) (s : Finset (Fin n)) (j : Fin n) :=
  if j ∈ s then y j else x j

variable {g p : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}

-- Change just coordinate i. On its interval, subtract the linear term
-- at the original point x, then bound the remainder by the variation
-- of the partial derivative, uniformly in the other coordinates.
private lemma step (op : IsOpen U) (hx : x ∈ U) (s : Finset (Fin n)) {i : Fin n}
    (fresh : i ∉ s) (d : ∀ z ∈ U, HasDerivAt (fun t => g (update z i t)) (p z) (z i))
    (c : ContinuousOn p U) :
    HasFDerivAt (fun y => g (replace x y (insert i s)) - g (replace x y s))
      (p x • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun ε pos => ?_
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hx)
    ((c.continuousAt (op.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds (p x) pos)))
  filter_upwards [ball_mem_nhds x hr] with y hy
  let z := replace x y s
  let along (t) := update z i t
  have close (t) (ht : t ∈ ball (x i) r) : along t ∈ ball x r := by
    apply (dist_pi_lt_iff hr).mpr
    intro j
    by_cases ji : j = i
    · subst j
      simpa [along] using mem_ball.mp ht
    rw [show along t j = z j from update_of_ne ji _ _]
    by_cases js : j ∈ s
    · simpa [z,replace,js] using (dist_pi_lt_iff hr).mp hy j
    · simp [z,replace,js,hr]
  let error (t) := g (along t) - p x * t
  have rate (t) (ht : t ∈ ball (x i) r) :
      HasDerivAt error (p (along t) - p x) t := by
    have slice := d _ (near (close t ht)).1
    simp only [along,update_idem,update_self] at slice
    simpa only [mul_one,error,along,Pi.sub_def] using! slice.sub ((hasDerivAt_id' t).const_mul (p x))
  have bound := (convex_ball (x i) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (rate t ht).hasDerivWithinAt)
    (fun t ht => (mem_ball_iff_norm.mp (near (close t ht)).2).le)
    (mem_ball_self hr) ((dist_pi_lt_iff hr).mp hy i)
  have left : along (x i) = z := by
    have value : z i = x i := by simp [z,replace,fresh]
    exact value ▸ update_eq_self i z
  have right : along (y i) = replace x y (insert i s) := by
    funext j
    by_cases eq : j = i
    · simp [along,eq,replace]
    · simp [along,z,replace,eq]
  have fixed (u : Finset (Fin n)) : replace x x u = x := by funext j; simp [replace]
  simp only [error,left,right] at bound
  simp only [fixed,sub_self,sub_zero,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Pi.sub_apply]
  rw [show g (replace x y (insert i s)) - g z - p x * (y i - x i) =
    g (replace x y (insert i s)) - p x * y i - (g z - p x * x i) by ring]
  exact bound.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (y-x) i) pos.le)

private lemma total (op : IsOpen U) (hx : x ∈ U) (q : Fin n → (Fin n → ℝ) → ℝ)
    (d : ∀ i z, z ∈ U → HasDerivAt (fun t => g (update z i t)) (q i z) (z i))
    (c : ∀ i, ContinuousOn (q i) U) :
    HasFDerivAt g (∑ i, q i x • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  have part (s : Finset (Fin n)) : HasFDerivAt (fun y => g (replace x y s))
      (∑ i ∈ s, q i x • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    induction s using Finset.induction_on with
    | empty =>
      have empty (y) : replace x y ∅ = x := by funext j; simp [replace]
      simpa only [empty,Finset.sum_empty] using! hasFDerivAt_const (𝕜 := ℝ) (g x) x
    | @insert i s fresh ih =>
      rw [Finset.sum_insert fresh]
      convert! (step op hx s fresh (d i) (c i)).add ih using 1
      funext y
      exact (sub_add_cancel _ _).symm
  have full (y) : replace x y Finset.univ = y := by funext j; simp [replace]
  simpa only [full] using part Finset.univ

theorem criterion (op : IsOpen U) (k : ℕ) :
    regular U k g ↔ ContDiffOn ℝ k g U := by
  induction k generalizing g with
  | zero => simp [regular]
  | succ k ih =>
    rw [regular,Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op]
    constructor
    · intro partials
      choose q d lower using partials
      have smooth (i) := ih.mp (lower i)
      have derivative (z) (hz : z ∈ U) := total op hz q d (fun i => (smooth i).continuousOn)
      refine ⟨fun z hz => (derivative z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
      exact (ContDiffOn.sum (s := Finset.univ) (fun i _ => (smooth i).smul_const
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))).congr fun z hz =>
          (derivative z hz).fderiv
    · rintro ⟨d,_,smooth⟩ i
      refine ⟨fun z => fderiv ℝ g z (Pi.single i 1),fun z hz => ?_,
        ih.mpr (smooth.clm_apply contDiffOn_const)⟩
      exact (d.differentiableAt (op.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt_of_eq (z i)
        (hasDerivAt_update z i (z i)) (by simp)

end RealPartials

def p006_l44 (U : Set (Fin n → ℝ)) (k : ℕ) (f : (Fin n → ℝ) → ℂ) : Prop :=
  RealPartials.regular U k (fun x => (f x).re) ∧ RealPartials.regular U k (fun x => (f x).im)
abbrev ContinuousPartials := @p006_l44

theorem p006_l46 (hu : IsOpen U) (k : ℕ) :
    p006_l44 U k f ↔ ContDiffOn ℝ k f U := by
  rw [p006_l44, RealPartials.criterion hu, RealPartials.criterion hu]
  constructor
  · rintro ⟨hr, hi⟩
    have h := (ofRealCLM.contDiff.comp_contDiffOn hr).add
      ((ofRealCLM.contDiff.comp_contDiffOn hi).mul (contDiffOn_const (c := Complex.I)))
    exact h.congr fun x _ => (re_add_im (f x)).symm
  · intro h
    exact ⟨reCLM.contDiff.comp_contDiffOn h, imCLM.contDiff.comp_contDiffOn h⟩
abbrev PartialRegularityCriterion := @p006_l46

theorem p006_l49 (hu : IsOpen U) :
    ContDiffOn ℝ ∞ f U ↔ ∀ k : ℕ, 0 < k → p006_l44 U k f := by
  rw [contDiffOn_infty]
  constructor
  · exact fun h k _ => (p006_l46 hu k).mpr (h k)
  · intro h k
    cases k with
    | zero => exact ((p006_l46 hu 1).mp (h 1 one_pos)).of_le (by simp)
    | succ k => exact (p006_l46 hu _).mp (h _ (Nat.succ_pos k))
abbrev SmoothInAllPositiveOrders := @p006_l49
end Smooth

theorem p006_l51 (P : Polynomial ℂ) : Differentiable ℂ (fun z => P.eval z) :=
  fun z => (P.hasDerivAt z).differentiableAt
abbrev PolynomialsAreEntire := p006_l51

theorem p006_l54 (P : Polynomial ℂ)
    (h : ∀ z, HasDerivAt (fun w => P.eval w) (P.eval z) z) : P = 0 := by
  have e : P.derivative = P := Polynomial.funext fun z => (P.hasDerivAt z).unique (h z)
  by_contra hn
  have hlt := Polynomial.degree_derivative_lt hn
  rw [e] at hlt
  exact lt_irrefl _ hlt
abbrev PolynomialFixedByDerivative := p006_l54

theorem p006_l55 : Differentiable ℂ Complex.exp ∧ Complex.exp 0 ≠ 0 ∧
    ∀ z, HasDerivAt Complex.exp (Complex.exp z) z :=
  ⟨fun z => (Complex.hasDerivAt_exp z).differentiableAt, Complex.exp_ne_zero _,
    Complex.hasDerivAt_exp⟩
abbrev NonzeroExponentialSolution := p006_l55

theorem p007_l03 (P : Polynomial ℂ) (h : P ≠ 0) :
    P.coeff P.natDegree ≠ 0 ∧
    ∀ z, P.eval z = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * z ^ k :=
  ⟨Polynomial.leadingCoeff_ne_zero.mpr h, fun z => Polynomial.eval_eq_sum_range z⟩
abbrev PolynomialDegreeAndEvaluation := p007_l03

def p007_l11 (c : ℕ → ℂ) (z value : ℂ) : Prop :=
  Tendsto (fun d : ℕ => ∑ k ∈ Finset.range (d + 1), c k * z ^ k) atTop (𝓝 value)
abbrev OrderedPowerSum := p007_l11

theorem p007_l28 {c : ℕ → ℂ} {z w : ℂ} (h : p007_l11 c z w) :
    ∃! v, p007_l11 c z v :=
  ⟨w, h, fun _ hv => tendsto_nhds_unique hv h⟩
abbrev PowerSumSingleValued := @p007_l28

abbrev p007_l31 (U : Set ℂ) (f : ℂ → ℂ) := DifferentiableOn ℂ f U
abbrev HolomorphicOn := p007_l31

theorem p007_l33 {U : Set ℂ} {f : ℂ → ℂ} (hu : IsOpen U) :
    p007_l31 U f ↔ ∀ z ∈ U, ∃ d : ℂ,
      Tendsto (fun ξ : ℂ => (f (z + ξ) - f z) / ξ) (𝓝[≠] 0) (𝓝 d) := by
  constructor
  · intro h z hz
    exact ⟨deriv f z, by simpa only [smul_eq_mul, div_eq_inv_mul] using
      (DifferentiableOn.differentiableAt h (hu.mem_nhds hz)).hasDerivAt.tendsto_slope_zero⟩
  · intro h z hz
    obtain ⟨d, hd⟩ := h z hz
    have e : HasDerivAt f d z := hasDerivAt_iff_tendsto_slope_zero.mpr
      (by simpa only [smul_eq_mul, div_eq_inv_mul] using hd)
    exact e.differentiableAt.differentiableWithinAt
abbrev ComplexIncrementCriterion := @p007_l33

theorem p007_l82 {U : Set ℂ} {f : ℂ → ℂ} (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U :=
  (hf.contDiffOn (n := ∞) hu).restrict_scalars ℝ
abbrev HolomorphicImpliesSmooth := @p007_l82

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
