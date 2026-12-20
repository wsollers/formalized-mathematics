import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Differentiation
import Mathlib.Analysis.Calculus.Deriv.ZPow

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set
open scoped Topology
variable {U : Set ℂ} {f g : ℂ → ℂ} {z : ℂ}

theorem proposition_2_2_1 (o : IsOpen U) (c : IsPreconnected U) (h : Holomorphic f U)
    (e : ∀ x ∈ U, deriv f x = 0) : ∃ a, ∀ x ∈ U, f x = a :=
  o.exists_is_const_of_deriv_eq_zero c ((p027_l15 o).mp h) (fun _ hx => e _ hx)
abbrev VanishingDerivative := @proposition_2_2_1

theorem proposition_2_2_2 (h : DifferentiableAt ℂ f z) (k : DifferentiableAt ℂ g (f z)) :
    HasDerivAt (g ∘ f) (deriv g (f z) * deriv f z) z := k.hasDerivAt.comp z h.hasDerivAt
abbrev ComplexChainRule := @proposition_2_2_2

theorem p030_l12 (a b c d h : ℂ) (k : c ≠ d) :
    (a-b)/h = ((a-b)/(c-d))*((c-d)/h) := by
  rw [← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr k)]
abbrev QuotientFactorization := p030_l12

theorem p030_l31 (h : DifferentiableAt ℂ f z) (e : deriv f z ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (z+t) ≠ f z := by
  filter_upwards [(p027_l05.mp h.hasDerivAt).eventually (isOpen_ne.mem_nhds e)] with t ht
  intro k; simp [k] at ht
abbrev NonzeroInnerIncrement := @p030_l31

theorem p030_l37 (h : DifferentiableAt ℂ f z) (k : DifferentiableAt ℂ g (f z)) :
    ∀ v, fderiv ℝ (g ∘ f) z v = deriv g (f z) * (deriv f z * v) := by
  intro v
  rw [(k.hasDerivAt.complexToReal_fderiv.comp z h.hasDerivAt.complexToReal_fderiv).fderiv]
  rfl
abbrev CompositionOfJacobians := @p030_l37

theorem p030_l46 {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (re ∘ γ) v.re t ∧ HasDerivAt (im ∘ γ) v.im t :=
  ⟨reCLM.hasFDerivAt.comp_hasDerivAt t h, imCLM.hasFDerivAt.comp_hasDerivAt t h⟩
abbrev CurveCoordinates := @p030_l46

theorem proposition_2_2_3 {γ : ℝ → ℂ} {t : ℝ} (h : DifferentiableAt ℝ γ t)
    (k : DifferentiableAt ℂ f (γ t)) : HasDerivAt (f ∘ γ) (deriv f (γ t) * deriv γ t) t :=
  k.hasDerivAt.complexToReal_fderiv.comp_hasDerivAt t h.hasDerivAt
abbrev CurveChainRule := @proposition_2_2_3

theorem p031_l33 (o : IsOpen U) (h : Holomorphic g U) :
    IsOpen {z ∈ U | g z ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,hg⟩
  exact inter_mem (o.mem_nhds hz) ((h z hz).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hg))
abbrev OpenNonvanishingSet := @p031_l33

theorem p031_l56 (a b c d : ℂ) : a*b-c*d = (a-c)*b+c*(b-d) := by ring
abbrev SplitProductIncrement := p031_l56

theorem exercise_2_2_1 (h : DifferentiableAt ℂ f z) (k : DifferentiableAt ℂ g z) :
    HasDerivAt (f+g) (deriv f z + deriv g z) z ∧
    HasDerivAt (f*g) (deriv f z * g z + f z * deriv g z) z ∧
    (g z ≠ 0 → HasDerivAt g⁻¹ (-deriv g z / g z ^ 2) z) := by
  refine ⟨h.hasDerivAt.add k.hasDerivAt, p027_l05.mpr ?_, k.hasDerivAt.inv⟩
  have t : Tendsto (fun w : ℂ => z+w) (𝓝[≠] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add
      (show Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
  apply (((p027_l05.mp h.hasDerivAt).mul (k.continuousAt.tendsto.comp t)).add
    ((tendsto_const_nhds (x := f z)).mul (p027_l05.mp k.hasDerivAt))).congr'
  exact Eventually.of_forall fun w => by
    simp only [Pi.mul_apply, Function.comp_apply]; rw [p031_l56]; ring
abbrev ArithmeticFromProductSplit := @exercise_2_2_1

theorem proposition_2_2_4_i (h : Holomorphic f U) (k : Holomorphic g U) :
    ∀ z ∈ U, HasDerivAt (f+g) (deriv f z + deriv g z) z :=
  fun z hz => (exercise_2_2_1 (h z hz) (k z hz)).1
abbrev SumDerivative := @proposition_2_2_4_i

theorem proposition_2_2_4_ii (h : Holomorphic f U) (k : Holomorphic g U) :
    ∀ z ∈ U, HasDerivAt (f*g) (deriv f z * g z + f z * deriv g z) z :=
  fun z hz => (exercise_2_2_1 (h z hz) (k z hz)).2.1
abbrev ProductDerivative := @proposition_2_2_4_ii

theorem proposition_2_2_4_iii (k : Holomorphic g U) :
    ∀ z ∈ U, g z ≠ 0 → HasDerivAt g⁻¹ (-deriv g z / g z ^ 2) z :=
  fun z hz => (exercise_2_2_1 (k z hz) (k z hz)).2.2
abbrev ReciprocalDerivative := @proposition_2_2_4_iii

theorem p031_l61 (z : ℂ) (n : ℕ) :
    HasDerivAt (fun w => w^(n+1)) (((n:ℂ)+1)*z^n) z := by
  induction n with
  | zero => simpa using hasDerivAt_id' z
  | succ n ih =>
    convert! ih.mul (hasDerivAt_id' z) using 1
    simp [pow_succ]
    ring
abbrev PowerByInduction := p031_l61

theorem exercise_2_2_2 (n : ℤ) (z : ℂ) (hz : z ≠ 0 ∨ 0 ≤ n) :
    HasDerivAt (fun w => w^n) ((n:ℂ)*z^(n-1)) z := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => simpa using hasDerivAt_const z (1:ℂ)
    | succ k =>
      rw [Int.ofNat_eq_natCast, show ((k.succ : ℕ) : ℤ) - 1 = k by omega, zpow_natCast]
      simp only [zpow_natCast, Int.cast_natCast]
      rw [Nat.cast_succ]
      exact p031_l61 z k
  | negSucc k =>
    have e : z ≠ 0 := hz.resolve_right (by omega)
    have t := (p031_l61 z k).inv (pow_ne_zero _ e)
    rw [show Int.negSucc k = -((k+1:ℕ):ℤ) by omega,
      show -((k+1:ℕ):ℤ)-1 = -((k+2:ℕ):ℤ) by omega]
    simp only [zpow_neg, zpow_natCast]
    convert! t using 1
    push_cast; rw [pow_succ z (k+1),pow_succ z k]; field_simp
abbrev SignedPowerByReciprocal := exercise_2_2_2

theorem proposition_2_2_5_i (n : ℤ) :
    Holomorphic (fun w => w^n) {z | z ≠ 0 ∨ 0 ≤ n} ∧
    ∀ z : ℂ, z ≠ 0 ∨ 0 ≤ n → deriv (fun w => w^n) z =
      if n = 0 then 0 else (n:ℂ)*z^(n-1) :=
  ⟨fun z hz => (exercise_2_2_2 n z hz).differentiableAt,
   fun z hz => by rw [(exercise_2_2_2 n z hz).deriv]; split <;> simp_all⟩
abbrev IntegerPowerRule := proposition_2_2_5_i

theorem proposition_2_2_5_ii (c : ℕ → ℂ) (d : ℕ) (z : ℂ) :
    HasDerivAt (fun w => ∑ n ∈ Finset.range (d+1), c n * w^n)
      (∑ n ∈ Finset.range d, ((n:ℂ)+1)*c (n+1)*z^n) z := by
  have e (w : ℂ) := Finset.sum_range_succ' (fun n => c n * w^n) d
  simp_rw [e, pow_zero, mul_one]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro n _
  convert! (p031_l61 z n).const_mul (c (n+1)) using 1
  ring
abbrev CoefficientDerivative := proposition_2_2_5_ii

theorem proposition_2_2_5_iii (P Q : Polynomial ℂ) :
    Holomorphic (fun w => P.eval w / Q.eval w) {w | Q.eval w ≠ 0} :=
  fun z hz => (P.hasDerivAt z).differentiableAt.div (Q.hasDerivAt z).differentiableAt hz
abbrev RationalHolomorphy := proposition_2_2_5_iii

theorem exercise_2_2_3 (P Q : Polynomial ℂ) :
    (∀ z, HasDerivAt (fun w => P.eval w)
      (∑ n ∈ Finset.range P.natDegree, ((n:ℂ)+1)*P.coeff (n+1)*z^n) z) ∧
      Holomorphic (fun w => P.eval w / Q.eval w) {w | Q.eval w ≠ 0} := by
  refine ⟨fun z => ?_, proposition_2_2_5_iii P Q⟩
  simp_rw [Polynomial.eval_eq_sum_range (p := P)]
  exact proposition_2_2_5_ii _ _ _
abbrev PolynomialAndRationalRules := exercise_2_2_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
