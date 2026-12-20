import Lebl.BasicAnalysis1.Chapter04.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology NNReal

variable {I J : Set ℝ} {f g : ℝ → ℝ} {c d e : ℝ}

abbrev p160_l05 := p158_l41
abbrev ProductHintDifference := p160_l05

theorem exercise_4_1_1 (hf : HasDerivWithinAt f d I c) (hg : HasDerivWithinAt g e I c) :
    HasDerivWithinAt (fun x => f x*g x) (f c*e+d*g c) I c :=
  proposition_4_1_8 hf hg
abbrev ProductFromIncrementIdentity := @exercise_4_1_1

theorem p160_l09 (h : c ≠ 0) : HasDerivAt (fun x : ℝ => 1/x) (-(c^2)⁻¹) c := by
  simpa [one_div] using hasDerivAt_inv h
abbrev ReciprocalDifferentiation := @p160_l09

theorem exercise_4_1_2 (hc : c ∈ I) (hf : HasDerivWithinAt f d I c)
    (hg : HasDerivWithinAt g e I c) (hn : ∀ x ∈ I, g x ≠ 0) :
    HasDerivWithinAt (fun x => f x/g x) ((d*g c - f c*e)/(g c)^2) I c := by
  have h := hn c hc
  have t := exercise_4_1_1 hf ((p160_l09 h).comp_hasDerivWithinAt c hg)
  simp only [Function.comp_def, one_div] at t
  simp only [div_eq_mul_inv]
  refine t.congr_deriv ?_
  field_simp
  ring
abbrev QuotientFromProductAndChain := @exercise_4_1_2

private theorem positivePowers (n : ℕ) (c : ℝ) :
    HasDerivAt (fun x => x^(n+1)) (((n:ℝ)+1)*c^n) c := by
  induction n with
  | zero => simpa using hasDerivAt_id' c
  | succ n ih =>
    have h := hasDerivWithinAt_univ.mp (exercise_4_1_1
      (I := univ) ih.hasDerivWithinAt (hasDerivAt_id' c).hasDerivWithinAt)
    simp only [pow_succ, Nat.cast_succ] at h ⊢
    exact h.congr_deriv (by ring)

theorem exercise_4_1_3 (n : ℤ) (c : ℝ) (h : c ≠ 0 ∨ 0 ≤ n) :
    HasDerivAt (fun x => x^n) (if n = 0 then 0 else (n:ℝ)*c^(n-1)) c := by
  by_cases z : n = 0
  · subst n; simpa using hasDerivAt_const c (1:ℝ)
  rw [if_neg z]
  cases n with
  | ofNat n =>
    cases n with
    | zero => simpa using hasDerivAt_const c (1:ℝ)
    | succ n =>
      simp only [Int.ofNat_eq_natCast]
      rw [show ((n+1:ℕ):ℤ) - 1 = (n:ℤ) by omega]
      simpa [Int.ofNat_eq_natCast,zpow_natCast] using! positivePowers n c
  | negSucc n =>
    have hc : c ≠ 0 := h.resolve_right (by omega)
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,
      show -((n+1:ℕ):ℤ)-1 = -((n+2:ℕ):ℤ) by omega]
    simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast]
    have t := (positivePowers n c).fun_inv (pow_ne_zero _ hc)
    apply t.congr_deriv
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp
abbrev IntegerPowersByMultiplication := exercise_4_1_3

theorem exercise_4_1_4 (p : Polynomial ℝ) (c : ℝ) :
    HasDerivAt (fun x => p.eval x) (p.derivative.eval c) c := by
  have power (k : ℕ) : HasDerivAt (fun x : ℝ => x^k) ((k:ℝ)*c^(k-1)) c := by
    cases k with
    | zero => simpa using hasDerivAt_const c (1:ℝ)
    | succ k =>
      have h := exercise_4_1_3 ((k+1:ℕ):ℤ) c (.inr (by positivity))
      rw [if_neg (by omega : ((k+1:ℕ):ℤ) ≠ 0),show ((k+1:ℕ):ℤ)-1 = (k:ℤ) by omega] at h
      simpa only [zpow_natCast,Int.cast_natCast,Nat.add_sub_cancel] using! h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Pi.add_def] using! hp.add hq
  | monomial k a =>
    simpa [Polynomial.derivative_monomial, mul_assoc] using (power k).const_mul a
abbrev PolynomialDerivativeFromPowers := exercise_4_1_4

theorem exercise_4_1_6 (est : ∀ x : ℝ, |x - sin x| ≤ x^2) :
    HasDerivAt sin 1 0 := by
  apply hasDerivWithinAt_univ.mp
  rw [definition_4_1_1, definition_3_1_3 (clusterReal 0)]
  refine fun ε he => ⟨ε, he, fun x hx h => ?_⟩
  have hn : x ≠ 0 := hx.2
  simp only [sin_zero, sub_zero] at h ⊢
  rw [div_sub_one hn, abs_div, abs_sub_comm, div_lt_iff₀ (abs_pos.mpr hn)]
  exact (est x).trans_lt (by simpa [← sq] using mul_lt_mul_of_pos_right h (abs_pos.mpr hn))
abbrev SineAtZeroByEstimate := exercise_4_1_6

theorem p160_l23 (x : ℝ) : |x - sin x| ≤ x^2 := by
  rcases le_total |x| 6 with hx | hx
  · apply (abs_sub_sin_le x).trans
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg |x|), sq_abs x]
  · apply (show |x - sin x| ≤ |x| + |sin x| by
      simpa [sub_eq_add_neg] using abs_add_le x (-sin x)).trans
    nlinarith [abs_sin_le_one x, sq_abs x]
abbrev GlobalQuadraticSineError := p160_l23

theorem p160_l32 (x c : ℝ) :
    sin x-sin c = 2*sin ((x-c)/2)*cos ((x+c)/2) := by
  rw [sin_sub_sin]
abbrev HalfAngleDifferenceHint := p160_l32

theorem exercise_4_1_7 (c : ℝ) : HasDerivAt sin (cos c) c := by
  have t := definition_4_1_1.mp
    ((exercise_4_1_6 p160_l23).hasDerivWithinAt (s := univ))
  simp only [sin_zero, sub_zero] at t
  let F := punct univ c
  have ti : Tendsto (fun x => x) F (𝓝 c) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun x => (x-c)/2) F (punct univ 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (ti.sub (tendsto_const_nhds (x := c))).div_const (2:ℝ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨mem_univ _, div_ne_zero (sub_ne_zero.mpr (show x ≠ c from hx.2)) two_ne_zero⟩
  have tc : Tendsto (fun x => cos ((x+c)/2)) F (𝓝 (cos c)) := by
    have ha := (ti.add (tendsto_const_nhds (x := c))).div_const (2:ℝ)
    rw [show (c+c)/2 = c by ring] at ha
    exact (continuous_cos.tendsto _).comp ha
  apply hasDerivWithinAt_univ.mp
  rw [definition_4_1_1]
  have ht := (t.comp hs).mul tc
  rw [one_mul] at ht
  refine ht.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, p160_l32, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring
abbrev SineFromHalfDifferences := exercise_4_1_7

theorem exercise_4_1_8_counterexample :
    Differentiable ℝ (id : ℝ → ℝ) ∧
    ((0:ℤ) < 0 → ∀ x : ℝ, id x ≠ 0) ∧
    (0:ℤ)-1 < 0 ∧ ¬ ∃ r : ℝ, id (0:ℝ)*r = 1 := by
  exact ⟨differentiable_id,by simp,by decide,by simp⟩
abbrev ZerothPowerCoefficientObstruction := exercise_4_1_8_counterexample

theorem exercise_4_1_8_corrected (n : ℤ) (hf : DifferentiableOn ℝ f I)
    (hn : n < 0 → ∀ x ∈ I, f x ≠ 0) (hc : c ∈ I) :
    HasDerivWithinAt (fun x => (f x)^n)
      (if n = 0 then 0 else (n:ℝ)*(f c)^(n-1)*derivWithin f I c) I c := by
  by_cases z : n = 0
  · subst n; simpa using hasDerivWithinAt_const c I (1:ℝ)
  have h := (exercise_4_1_3 n (f c) (or_iff_not_imp_right.mpr fun t =>
    hn (lt_of_not_ge t) c hc)).comp_hasDerivWithinAt c (hf c hc).hasDerivWithinAt
  simpa [z,Function.comp_def] using h
abbrev IntegerPowerChainRule := @exercise_4_1_8_corrected

theorem exercise_4_1_9 (hf : Differentiable ℝ f) {K : ℝ≥0} (hK : LipschitzWith K f) :
    ∀ x, |deriv f x| ≤ (K:ℝ) := fun x => by
  simpa [Real.norm_eq_abs] using (hf x).hasDerivAt.le_of_lipschitz hK
abbrev LipschitzBoundsDerivative := @exercise_4_1_9

theorem exercise_4_1_10 (hc : c ∈ I) (u : Cluster I c) (bij : BijOn f I J)
    (inv : InvOn g f I J) (hf : HasDerivWithinAt f d I c) (hd : d ≠ 0)
    (hg : HasDerivWithinAt g e J (f c)) : e = 1/d := by
  have h : HasDerivWithinAt id (e*d) I c :=
    (proposition_4_1_10 bij.mapsTo hf hg).congr_of_mem (fun _ hx => (inv.1 hx).symm) hc
  exact (eq_div_iff hd).mpr ((h.derivWithin u.uniqueDiffWithinAt).symm.trans
    (derivWithin_id c I u.uniqueDiffWithinAt))
abbrev InverseFormulaByChain := @exercise_4_1_10

end Lebl.BasicAnalysis1.Chapter04
