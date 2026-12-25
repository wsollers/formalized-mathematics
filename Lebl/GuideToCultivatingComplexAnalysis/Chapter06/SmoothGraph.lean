import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Wirtinger
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Complex Chapter02 Filter
open scoped Topology ContDiff
namespace SmoothBoundary

variable {γ : ℝ → ℂ} {z : ℂ}

/-- Taylor polynomial in the imaginary displacement from the boundary.
Its coefficients depend smoothly on the real coordinate. -/
def extend (γ : ℝ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun z => γ z.re
  | n + 1 => fun z => extend γ n z +
      iteratedDeriv (n + 1) γ z.re * (I * z.im) ^ (n + 1) * ((n + 1).factorial : ℂ)⁻¹

lemma trace (γ : ℝ → ℂ) (n : ℕ) (t : ℝ) : extend γ n t = γ t := by
  induction n with
  | zero => simp [extend]
  | succ n ih => simp [extend, ih]

lemma smoothCoefficient {t : ℝ} (h : ContDiffAt ℝ ∞ γ t) (n : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv n γ) t := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

lemma smooth (h : ContDiffAt ℝ ∞ γ z.re) (n : ℕ) :
    ContDiffAt ℝ ∞ (extend γ n) z := by
  have coordinate : ContDiffAt ℝ ∞ (fun w : ℂ => (w.im : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z imCLM.contDiff.contDiffAt
  induction n with
  | zero => exact h.comp z reCLM.contDiff.contDiffAt
  | succ n ih =>
    exact ih.add ((((smoothCoefficient h (n + 1)).comp z reCLM.contDiff.contDiffAt).mul
      ((contDiffAt_const.mul coordinate).pow (n + 1))).mul contDiffAt_const)

/-- Differentiating the new term in the imaginary direction cancels
precisely the previous error. The real derivative gives the next error. -/
lemma defect (h : ContDiffAt ℝ ∞ γ z.re) (n : ℕ) :
    Dbar (extend γ n) z =
      iteratedDeriv (n + 1) γ z.re * (I * z.im) ^ n * (n.factorial : ℂ)⁻¹ / 2 := by
  induction n with
  | zero =>
    have d := (h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp z reCLM.hasFDerivAt
    unfold Dbar p032_l18 X Y
    change (lineDeriv ℝ (γ ∘ re) z 1 + I * lineDeriv ℝ (γ ∘ re) z I) / 2 = _
    rw [(d.hasLineDerivAt 1).lineDeriv, (d.hasLineDerivAt I).lineDeriv]
    simp
  | succ n ih =>
    have a := ((smoothCoefficient h (n + 1)).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
      z reCLM.hasFDerivAt
    have b := ((ofRealCLM.hasFDerivAt.comp z imCLM.hasFDerivAt).const_mul I).pow (n + 1)
    have c := ((a.mul b).mul_const ((n + 1).factorial : ℂ)⁻¹)
    have d := ((smooth h n).differentiableAt (by simp)).hasFDerivAt
    have ds := d.add c
    unfold Dbar p032_l18 X Y at ih ⊢
    rw [(d.hasLineDerivAt 1).lineDeriv, (d.hasLineDerivAt I).lineDeriv] at ih
    have step (v : ℂ) : lineDeriv ℝ (extend γ (n + 1)) z v = _ := (ds.hasLineDerivAt v).lineDeriv
    rw [step, step]
    simp
    have cancel : ((n + 1).factorial : ℂ)⁻¹ * ((n : ℂ) + 1) = (n.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have pos : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ pos, mul_one]
    rw [← iteratedDeriv_succ]
    linear_combination 2 * ih -
      iteratedDeriv (n + 1) γ z.re * (I * z.im) ^ n * cancel +
      ((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) γ z.re *
        ((n : ℂ) + 1) * (I * z.im) ^ n * I_mul_I

lemma boundaryDerivative {t : ℝ} (h : ContDiffAt ℝ ∞ γ t) (n : ℕ) (v : ℂ) :
    fderiv ℝ (extend γ (n + 1)) t v = deriv γ t * v := by
  have d := (smooth (z := t) h (n + 1)).differentiableAt (by simp)
  have zero : Dbar (extend γ (n + 1)) t = 0 := by
    rw [defect h]
    simp
  have tangent : fderiv ℝ (extend γ (n + 1)) t 1 = deriv γ t := by
    have eq : extend γ (n + 1) ∘ ofReal = γ := funext (trace γ (n + 1))
    have chain := (d.hasFDerivAt.comp t ofRealCLM.hasFDerivAt).hasDerivAt.deriv
    rw [eq] at chain
    simpa using chain.symm
  rw [splitD d 1, zero, zero_mul, add_zero, mul_one] at tangent
  rw [splitD d, zero, zero_mul, add_zero, tangent]

/-- Comparing two points with equal real parts in the strict differential
gives a uniform lower bound for the signed height above the graph. -/
lemma compareHeight {δ : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} (d : HasStrictFDerivAt δ L 0)
    (transverse : 1 ≤ L I) (zero : ∀ x : ℝ, δ x = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (0 < δ z ↔ 0 < z.im) ∧ |z.im| / 2 ≤ |δ z| := by
  have pair : Tendsto (fun z : ℂ => (z, (z.re : ℂ))) (𝓝 0) (𝓝 (0, 0)) := by
    have c : Continuous (fun z : ℂ => (z, (z.re : ℂ))) := by fun_prop
    simpa using c.tendsto 0
  filter_upwards [pair.eventually (d.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num))] with z hz
  have displacement : z - z.re = z.im • I := by
    rw [real_smul, sub_eq_iff_eq_add, add_comm]
    exact (re_add_im z).symm
  change ‖δ z - δ z.re - L (z - z.re)‖ ≤ 1 / 2 * ‖z - z.re‖ at hz
  rw [zero, sub_zero, displacement, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul,
    Real.norm_eq_abs, norm_I, mul_one, abs_le] at hz
  rcases lt_trichotomy z.im 0 with neg | eq | pos
  · rw [abs_of_neg neg] at hz ⊢
    have le := mul_le_mul_of_nonpos_left transverse neg.le
    have down : δ z < 0 := by linarith
    rw [abs_of_neg down]
    exact ⟨iff_of_false down.not_gt neg.not_gt, by linarith⟩
  · simp [eq] at hz
    have vanish : δ z = 0 := by linarith
    simp [vanish, eq]
  · rw [abs_of_pos pos] at hz ⊢
    have le := mul_le_mul_of_nonneg_left transverse pos.le
    have up : 0 < δ z := by linarith
    rw [abs_of_pos up]
    exact ⟨iff_of_true up pos, by linarith⟩

def graph (g : ℝ → ℝ) (t : ℝ) : ℂ := t + (g t : ℂ) * I

lemma smoothGraph {g : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ ∞ g t) :
    ContDiffAt ℝ ∞ (graph g) t :=
  ofRealCLM.contDiff.contDiffAt.add
    ((ofRealCLM.contDiff.contDiffAt.comp t h).mul contDiffAt_const)

lemma graphDerivative {g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ g 0) :
    deriv (graph g) (0 : ℝ) = 1 + ofReal (deriv g 0) * I := by
  have d := ofRealCLM.hasFDerivAt.comp (0 : ℝ) (h.differentiableAt (by simp)).hasFDerivAt
  have result := ((ofRealCLM.hasFDerivAt (x := 0)).add (d.mul_const I)).hasDerivAt.deriv
  change deriv (graph g) (0 : ℝ) = _ at result
  simpa [mul_comm I] using result

/-- With the boundary point as origin and an arbitrary complex change
of scale, the domain locally lies above the graph of a smooth function. -/
def GraphAt (U : Set ℂ) (p : ℂ) : Prop :=
  ∃ (c : ℂ) (g : ℝ → ℝ), c ≠ 0 ∧ (∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g x) ∧
    g 0 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), p + c * z ∈ U ↔ g z.re < z.im

/-- The chart trace has tangent 1 + i g′. Its normal derivative is i − g′,
so the signed height has vertical derivative 1 + (g′)² at the origin. -/
lemma heightEstimate {g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ g 0) (zero : g 0 = 0) (n : ℕ) :
    let F := extend (graph g) (n + 1)
    ∀ᶠ z in 𝓝 (0 : ℂ), (g (F z).re < (F z).im ↔ 0 < z.im) ∧
      |z.im| / 2 ≤ |(F z).im - g (F z).re| := by
  let F := extend (graph g) (n + 1)
  have origin : F 0 = 0 := by
    simpa [graph, zero] using trace (graph g) (n + 1) 0
  have d : HasStrictFDerivAt F (fderiv ℝ F 0) 0 :=
    (smooth (z := 0) (smoothGraph h) (n + 1)).hasStrictFDerivAt (by simp)
  have hg : ContDiffAt ℝ ∞ g (F 0).re := by simpa [origin]
  have signed := (imCLM.hasStrictFDerivAt.comp 0 d).sub
    ((hg.hasStrictFDerivAt (by simp)).comp 0 (reCLM.hasStrictFDerivAt.comp 0 d))
  have vertical : fderiv ℝ F 0 I = (1 + ofReal (deriv g 0) * I) * I := by
    simpa [graphDerivative h] using boundaryDerivative (smoothGraph h) n I
  have estimate := compareHeight signed (by
    simp [vertical, origin]
    nlinarith [sq_nonneg (deriv g (0 : ℝ))]) (by
      intro t
      change (F t).im - g (F t).re = 0
      simp [F, trace, graph])
  simpa [sub_pos, Pi.sub_apply] using estimate

end SmoothBoundary

open SmoothBoundary

/-- A supplied step toward Remark 6.3.3, p. 158. For each positive
order choose smooth coordinates whose conjugate-linear derivative
is divisible by that power of the imaginary part. The strict differential
also controls the height above the graph on the whole upper side. -/
theorem p158_l34_flatten {U : Set ℂ} {p : ℂ} (chart : GraphAt U p) (n : ℕ) :
    ∃ (c : ℂ) (g : ℝ → ℝ) (F A : ℂ → ℂ) (a : ℂ),
      c ≠ 0 ∧ (∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g x) ∧ g 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), p + c * z ∈ U ↔ g z.re < z.im) ∧
      F 0 = 0 ∧ (∀ t : ℝ, F t = graph g t) ∧ a ≠ 0 ∧ (∀ v, fderiv ℝ F 0 v = a * v) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ A z ∧
        Dbar F z = A z * (z.im : ℂ) ^ (n + 1) ∧ (p + c * F z ∈ U ↔ 0 < z.im) ∧
        |z.im| / 2 ≤ |(F z).im - g (F z).re| := by
  obtain ⟨c, g, scale, hg, zero, region⟩ := chart
  let F := extend (graph g) (n + 1)
  let A (z : ℂ) := iteratedDeriv (n + 1 + 1) (graph g) z.re *
    I ^ (n + 1) * ((n + 1).factorial : ℂ)⁻¹ / 2
  have origin : F 0 = 0 := by
    simpa [graph, zero] using trace (graph g) (n + 1) 0
  have atZero := hg.self_of_nhds
  refine ⟨c, g, F, A, deriv (graph g) 0, scale, hg, zero, region, origin, trace _ _, ?_, ?_, ?_⟩
  · intro vanish
    simp [graphDerivative atZero] at vanish
    have := congrArg re vanish
    simp at this
  · intro v
    simpa using boundaryDerivative (smoothGraph atZero) n v
  · have limit : Tendsto F (𝓝 0) (𝓝 0) := by
      have d : ContDiffAt ℝ ∞ F 0 := smooth (z := 0) (smoothGraph atZero) _
      simpa [origin] using d.continuousAt.tendsto
    have projection : Tendsto re (𝓝 0) (𝓝 0) := by simpa using continuous_re.tendsto 0
    filter_upwards [heightEstimate atZero zero n, limit.eventually region,
      projection.eventually hg] with z geometry member h
    have curve := smoothGraph h
    refine ⟨smooth curve _, ?_, ?_, member.trans geometry.1, geometry.2⟩
    · exact ((((smoothCoefficient curve (n + 1 + 1)).comp z reCLM.contDiff.contDiffAt).mul
        contDiffAt_const).mul contDiffAt_const).div_const _
    · unfold F
      rw [defect curve, mul_pow]
      dsimp [A]
      ring

abbrev FlattenSmoothBoundary := @p158_l34_flatten

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
