import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Simple
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def mass (μ : Measure X) (f : X → ℝ) := ∫⁻ x, ENNReal.ofReal (f x) ∂μ

def p230_l15 (μ : Measure X) (f : X → ℝ) (r : EReal) : Prop :=
  AEMeasurable f μ ∧ (mass μ f ≠ ∞ ∨ mass μ (-f) ≠ ∞) ∧
    r = (mass μ f : EReal) - (mass μ (-f) : EReal)
abbrev HasSignedIntegral := @p230_l15

private lemma commonExcess {u v : X → ℝ} (m : Measurable u) (n : Measurable v)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    mass μ u = mass μ (u - v) + mass μ (fun x => min (u x) (v x)) := by
  unfold mass
  rw [← lintegral_add_left (m.sub n).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  rw [Pi.sub_apply]
  dsimp only
  rcases le_total (u x) (v x) with l | l
  · rw [min_eq_left l,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr l),zero_add]
  · rw [min_eq_right l,← ENNReal.ofReal_add (sub_nonneg.mpr l) (hv x),sub_add_cancel]

theorem p230_l16 {u v : X → ℝ} (m : Measurable u) (n : Measurable v)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (h : mass μ u ≠ ∞ ∨ mass μ v ≠ ∞) :
    HasSignedIntegral μ (u-v) ((mass μ u : EReal) - (mass μ v : EReal)) := by
  have a := commonExcess (μ := μ) m n hu hv
  have b := commonExcess (μ := μ) n m hv hu
  rw [show (fun x => min (v x) (u x)) = (fun x => min (u x) (v x)) from
    funext fun x => min_comm _ _,← neg_sub u v] at b
  rw [a,b,ENNReal.add_ne_top,ENNReal.add_ne_top] at h
  have t := h.elim And.right And.right
  refine ⟨(m.sub n).aemeasurable,h.imp And.left And.left,?_⟩
  rw [a,b,EReal.coe_ennreal_add,EReal.coe_ennreal_add,
    EReal.add_sub_add_comm (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ennreal_ne_bot _)),
    ← EReal.coe_ennreal_toReal t,← EReal.coe_sub,sub_self,EReal.coe_zero,add_zero]
abbrev SignedDecompositionIndependent := @p230_l16

private lemma finite_mass {f : X → ℝ} (h : Integrable f μ) : mass μ f ≠ ∞ := by
  refine ne_top_of_le_ne_top h.hasFiniteIntegral.ne ?_
  exact lintegral_mono fun x => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem p230_l25 {f : X → ℝ} (h : Integrable f μ) :
    HasSignedIntegral μ f ((∫ x, f x ∂μ) : ℝ) := by
  refine ⟨h.aemeasurable, Or.inl (finite_mass h), ?_⟩
  rw [← EReal.coe_ennreal_toReal (finite_mass h),
    ← EReal.coe_ennreal_toReal (finite_mass h.neg), ← EReal.coe_sub]
  exact congrArg Real.toEReal (integral_eq_lintegral_pos_part_sub_lintegral_neg_part h)
abbrev SignedIntegralAgreesOnL1 := @p230_l25

theorem p230_l29 {f : X → ℂ} (h : Integrable f μ) :
    (∫ x, f x ∂μ) = ((∫ x, (f x).re ∂μ : ℝ) : ℂ) +
      Complex.I * ((∫ x, (f x).im ∂μ : ℝ) : ℂ) := by
  rw [mul_comm Complex.I]
  exact (integral_re_add_im h).symm
abbrev ComplexIntegralComponents := @p230_l29

theorem p230_l42 {f : X → ℂ} (h : Measurable f) :
    Integrable f μ ↔ (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞ :=
  ⟨fun hf => hf.hasFiniteIntegral, fun hf => ⟨h.aestronglyMeasurable,hf⟩⟩
abbrev AbsoluteIntegrability := @p230_l42

theorem p230_l47 (μ : Measure X) (f : X → ℂ) :
    ‖∫ x, f x ∂μ‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm f
abbrev IntegralTriangle := @p230_l47

theorem p230_l47_signed {f : X → ℝ} {r : EReal} (h : HasSignedIntegral μ f r) :
    r ≤ ((∫⁻ x, ‖f x‖ₑ ∂μ) : EReal) ∧ -r ≤ ((∫⁻ x, ‖f x‖ₑ ∂μ) : EReal) := by
  have le (u : X → ℝ) : mass μ u ≤ ∫⁻ x, ‖u x‖ₑ ∂μ := by
    apply lintegral_mono
    intro x
    dsimp only
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [h.2.2]
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ∂μ) ∞ with e | e
  · simp [e]
  have a := le f
  have b : mass μ (-f) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by simpa using le (-f)
  rw [← EReal.coe_ennreal_toReal (ne_top_of_le_ne_top e a),
    ← EReal.coe_ennreal_toReal (ne_top_of_le_ne_top e b), ← EReal.coe_ennreal_toReal e,
    ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  constructor <;> linarith [ENNReal.toReal_mono e a, ENNReal.toReal_mono e b,
    ENNReal.toReal_nonneg (a := mass μ f), ENNReal.toReal_nonneg (a := mass μ (-f))]
abbrev SignedIntegralTriangle := @p230_l47_signed

theorem p230_l65 {f g : X → ℂ} (e : f =ᵐ[μ] g) :
    (Integrable f μ ↔ Integrable g μ) ∧ (∫ x, f x ∂μ) = ∫ x, g x ∂μ :=
  ⟨integrable_congr e, integral_congr_ae e⟩
abbrev NullChangesDoNotMatter := @p230_l65

theorem p230_l66 {f g : X → ℝ} (e : f =ᵐ[μ] g) (r : EReal) :
    HasSignedIntegral μ f r ↔ HasSignedIntegral μ g r := by
  have a : mass μ f = mass μ g := lintegral_congr_ae (e.fun_comp ENNReal.ofReal)
  have b : mass μ (-f) = mass μ (-g) :=
    lintegral_congr_ae (e.mono fun _ h => congrArg (fun t => ENNReal.ofReal (-t)) h)
  simp only [HasSignedIntegral, p230_l15, a, b, aemeasurable_congr e]
abbrev SignedNullChanges := @p230_l66

private lemma positiveApprox [SigmaFinite μ] {f : X → ℝ} (m : Measurable f) :
    ∃ a : ℕ → SimpleFunc X ℝ, (∀ n, Integrable (a n) μ) ∧
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (max (f x) 0))) ∧
      Tendsto (fun n => ((∫ x, a n x ∂μ : ℝ) : EReal)) atTop (𝓝 (mass μ f : EReal)) := by
  obtain ⟨g,h,t,v⟩ := p230_l73_nonnegative (μ := μ) m.ennreal_ofReal
  let a (n : ℕ) := (g n).map ENNReal.toReal
  have hi (n) : Integrable (a n) μ :=
    ((h n).1.map (g := ENNReal.toReal) ENNReal.toReal_zero).integrable
  refine ⟨a,hi,fun x => ?_,(EReal.tendsto_coe_ennreal.mpr v).congr fun n => ?_⟩
  · simpa [a,SimpleFunc.map_apply,Function.comp_def,ENNReal.toReal_ofReal'] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (t x)
  · have nn : 0 ≤ᵐ[μ] ⇑(a n) := Eventually.of_forall fun x => ENNReal.toReal_nonneg
    have e : ENNReal.ofReal (∫ x, a n x ∂μ) = ∫⁻ x, g n x ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (hi n) nn]
      exact lintegral_congr fun x => ENNReal.ofReal_toReal ((h n).2.1 x).ne
    rw [← e, ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae nn)]

theorem p230_l73_signed [SigmaFinite μ] {f : X → ℝ} (m : Measurable f)
    {r : EReal} (h : HasSignedIntegral μ f r) :
    ∃ a : ℕ → SimpleFunc X ℝ, (∀ n, (a n).FinMeasSupp μ) ∧
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ((∫ x, a n x ∂μ : ℝ) : EReal)) atTop (𝓝 r) := by
  obtain ⟨u,iu,tu,vu⟩ := positiveApprox (μ := μ) m
  obtain ⟨v,iv,tv,vv⟩ := positiveApprox (μ := μ) m.neg
  refine ⟨fun n => u n - v n, fun n =>
    (SimpleFunc.integrable_iff_finMeasSupp (f := u n - v n)).mp
      ((iu n).sub (iv n)),fun x => ?_,?_⟩
  · have e : max (f x) 0 - max ((-f) x) 0 = f x := by
      rw [Pi.neg_apply]
      rcases le_total (f x) 0 with l | l
      · rw [max_eq_right l, max_eq_left (neg_nonneg.mpr l),zero_sub,neg_neg]
      · rw [max_eq_left l,max_eq_right (neg_nonpos.mpr l),sub_zero]
    exact e ▸ (tu x).sub (tv x)
  · have c := EReal.continuousAt_add (p := ((mass μ f : EReal),-(mass μ (-f) : EReal)))
      (by simpa only [EReal.neg_eq_bot_iff,EReal.coe_ennreal_eq_top_iff,Ne] using h.2.1)
      (Or.inl (EReal.coe_ennreal_ne_bot _))
    rw [h.2.2]
    refine (c.tendsto.comp (vu.prodMk_nhds vv.neg)).congr fun n => ?_
    rw [SimpleFunc.coe_sub, Pi.sub_def, integral_sub (iu n) (iv n),EReal.coe_sub]
    rfl
abbrev SimpleLimitsForExtendedSignedIntegrals := @p230_l73_signed

theorem p233_l06 {f : X → ℂ} (h : Measurable f) :
    MemLp f 2 μ ↔ (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) < ∞ := by
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable, lt_top_iff_ne_top]
  exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Eventually.of_forall fun _ => sq_nonneg _)).symm
abbrev SquareIntegrability := @p233_l06

private lemma norm2 {f : X → ℂ} (h : MemLp f 2 μ) :
    ‖h.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_complex_ofReal (f := fun x => ‖f x‖ ^ 2) (μ := μ))
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem theorem_E_1_7 {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * conj (g x)) μ ∧
    ‖∫ x, f x * conj (g x) ∂μ‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have ae : (fun x => ⟪hg.toLp g x, hf.toLp f x⟫_ℂ) =ᵐ[μ] fun x => f x * conj (g x) := by
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr ae,?_⟩
  have e : ⟪hg.toLp g, hf.toLp f⟫_ℂ = ∫ x, f x * conj (g x) ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae ae
  rw [← e, ← norm2 hf, ← norm2 hg, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
abbrev IntegralCauchySchwarz := @theorem_E_1_7

abbrev p233_l35 := @IsProbabilityMeasure
abbrev ProbabilitySpace := @p233_l35

-- Jensen does not assume that the composition is integrable. An affine
-- lower bound controls the negative part even when the positive mass diverges.
theorem theorem_E_1_8 [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    {f : X → ℝ} (hf : Integrable f μ) :
    ∃ r : EReal, HasSignedIntegral μ (φ ∘ f) r ∧ (φ (∫ x, f x ∂μ) : EReal) ≤ r := by
  have hc := hφ.continuousOn isOpen_univ
  obtain ⟨a,b,lo⟩ := hφ.exists_affine_le_real isClosed_univ hc.lowerSemicontinuousOn
  let g := φ ∘ f
  have mg : AEStronglyMeasurable g μ :=
    (continuousOn_univ.mp hc).comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hn : Integrable (fun x => max (-g x) 0) μ := by
    refine ((hf.const_mul a).add (integrable_const b)).neg_part.mono'
      (mg.neg.sup aestronglyMeasurable_const) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (neg_le_neg (lo _ (mem_univ _))) le_rfl
  by_cases h : Integrable g μ
  · exact ⟨_, p230_l25 h, EReal.coe_le_coe_iff.mpr
      (hφ.map_integral_le hc isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hf h)⟩
  have neg : mass μ (-g) ≠ ∞ := by
    exact ne_top_of_le_ne_top (finite_mass hn) (lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (le_max_left (-g x) 0))
  have pos : mass μ g = ∞ := by
    by_contra e
    have hp : Integrable (fun x => max (g x) 0) μ := by
      apply (lintegral_ofReal_ne_top_iff_integrable (f := fun x => max (g x) 0)
        (mg.sup aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => le_max_right _ _)).mp
      simpa [mass, ENNReal.ofReal_max] using e
    apply h
    exact (hp.sub hn).congr (Eventually.of_forall fun x => by
      change max (g x) 0 - max (-g x) 0 = g x
      rcases le_total (g x) 0 with u | u
      · rw [max_eq_right u, max_eq_left (neg_nonneg.mpr u), zero_sub, neg_neg]
      · rw [max_eq_left u, max_eq_right (neg_nonpos.mpr u), sub_zero])
  refine ⟨⊤, ⟨mg.aemeasurable, Or.inr neg, ?_⟩, le_top⟩
  change (⊤ : EReal) = (mass μ g : EReal) - (mass μ (-g) : EReal)
  rw [pos, EReal.coe_ennreal_top, EReal.top_sub (mt EReal.coe_ennreal_eq_top_iff.mp neg)]
abbrev JensenWithExtendedUpperIntegral := @theorem_E_1_8

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
