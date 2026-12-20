import Lebl.BasicAnalysis2.Chapter10.Products
import Lebl.BasicAnalysis2.Chapter10.Oscillation
import Lebl.BasicAnalysis2.Chapter09.Leibniz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open MeasureTheory Filter Set Real Function
open Lebl.BasicAnalysis1.Chapter05
open scoped Topology Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {s : Set (X ι)} {t : Set (X κ)}
  {f : X ι → ℝ} {g : X κ → ℝ}

abbrev axes (ι κ : Type) := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
abbrev crossBox (s : Set (X ι)) (t : Set (X κ)) := axes ι κ ⁻¹' (s ×ˢ t)
abbrev tensor (f : X ι → ℝ) (g : X κ → ℝ) (x : X (ι ⊕ κ)) :=
  f (fun i => x (.inl i)) * g (fun j => x (.inr j))

theorem exercise_10_4_12 (a : Riemann s f) (b : Riemann t g) :
    Riemann (crossBox s t) (tensor f g) ∧
    RInt (crossBox s t) (tensor f g) = RInt s f * RInt t g := by
  have h := volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
  have k : IsCompact (crossBox s t) :=
    (Homeomorph.sumPiEquivProdPi ι κ (fun _ => ℝ)).isCompact_preimage.mpr (a.1.prod b.1)
  have m : ∀ᵐ x : X ι × X κ, x.1 ∈ s → ContinuousWithinAt f s x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (regularOfRiemann a)
  have n : ∀ᵐ x : X ι × X κ, x.2 ∈ t → ContinuousWithinAt g t x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (regularOfRiemann b)
  have r : Riemann (crossBox s t) (tensor f g) := by
    apply ofRegular k
    · obtain ⟨C,c,p⟩ := a.2.1
      obtain ⟨D,d,q⟩ := b.2.1
      exact ⟨C*D,mul_nonneg c d,fun x hx => by
        unfold tensor
        rw [abs_mul]
        exact mul_le_mul (p _ hx.1) (q _ hx.2) (abs_nonneg _) c⟩
    filter_upwards [h.quasiMeasurePreserving.ae m,h.quasiMeasurePreserving.ae n] with x p q hx
    have a' : ContinuousWithinAt f s (fun i => x (.inl i)) := p hx.1
    have b' : ContinuousWithinAt g t (fun j => x (.inr j)) := q hx.2
    exact (a'.comp (show ContinuousWithinAt (fun (y : X (ι ⊕ κ)) i => y (.inl i))
      (crossBox s t) x by apply Continuous.continuousWithinAt; exact continuous_pi fun _ => continuous_apply _) (fun _ u => u.1)).mul
      (b'.comp (show ContinuousWithinAt (fun (y : X (ι ⊕ κ)) j => y (.inr j))
        (crossBox s t) x by apply Continuous.continuousWithinAt; exact continuous_pi fun _ => continuous_apply _) (fun _ u => u.2))
  refine ⟨r,?_⟩
  rw [bridge r,bridge a,bridge b,← setIntegral_prod_mul]
  have e := setIntegral_map_equiv (μ := volume) (axes ι κ)
    (fun x : X ι × X κ => f x.1 * g x.2) (s ×ˢ t)
  rw [h.map_eq] at e
  exact e.symm
abbrev SeparatedProduct := @exercise_10_4_12 -- 122:50-65 Split the axes, pull back the two good sets, then factor the integral of the Riemann product.

theorem exercise_10_2_5 (a : IsCompact s) (b : IsCompact t)
    (c : ContinuousOn f s) (d : ContinuousOn g t) :
    Riemann (crossBox s t) (tensor f g) ∧
    RInt (crossBox s t) (tensor f g) = RInt s f * RInt t g :=
  exercise_10_4_12 (theorem_10_1_15 a c) (theorem_10_1_15 b d)
abbrev ContinuousProduct := @exercise_10_2_5 -- 107:20-34 Continuous factors on the separate closed intervals give a product of integrals.

theorem exercise_10_2_7 (a : Riemann s f) (b : IsCompact t) :
    Riemann (crossBox s t) (fun x => f (fun i => x (.inl i))) ∧
    RInt (crossBox s t) (fun x => f (fun i => x (.inl i))) = volume.real t * RInt s f := by
  obtain ⟨c,e⟩ := example_10_1_9 b 1
  have h := exercise_10_4_12 a c
  unfold tensor at h
  simpa [e,mul_comm] using h
abbrev IgnoredVariable := @exercise_10_2_7 -- 107:56-64 The independent direction contributes its full volume.

theorem p103_l11 {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) {F : ℝ → ℝ → ℝ}
    (u : ContinuousOn (uncurry F) (Icc a b ×ˢ Icc c d)) :
    (∀ y ∈ Icc c d, RI (fun x => F x y) a b) ∧
    Has (fun y => area (fun x => F x y) a b) c d
      (∫ y in c..d, ∫ x in a..b, F x y) := by
  have l (y) (hy : y ∈ Icc c d) : ContinuousOn (fun x => F x y) (Icc a b) :=
    u.comp (f := fun x => (x,y)) (by fun_prop) (fun _ hx => ⟨hx,hy⟩)
  have q : ContinuousOn (fun y => area (fun x => F x y) a b) (Icc c d) :=
    Chapter09.p065_l13 h u
  refine ⟨fun y hy => lemma_5_2_7 h (l y hy),lemma_5_2_7 k q,?_⟩
  rw [continuousBridge k q]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le k]
  exact fun y hy => continuousBridge h (l y hy)
abbrev ProperIteratedIntegral := @p103_l11 -- 103:6-29 For continuous data, the two successive ordinary Darboux integrals exist and agree with the corresponding nested interval integrals.

private lemma exponentialValue :
    (∫ y in (0:ℝ)..1, ∫ x in (-1:ℝ)..1, x*exp (x*y)) = exp 1 - exp (-1) - 2 := by
  have c (x : ℝ) : (∫ y in (0:ℝ)..1, x*exp (x*y)) = exp x - 1 := by
    have d (y : ℝ) : HasDerivAt (fun z => exp (x*z)) (x*exp (x*y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id' y).const_mul x).exp
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun y _ => d y) ((show Continuous (fun y => x*exp (x*y)) by fun_prop).intervalIntegrable _ _)
  have h : IntegrableOn (uncurry fun (y x : ℝ) => x*exp (x*y))
      (uIoc 0 1 ×ˢ uIoc (-1) 1) :=
    (show Continuous (uncurry fun (y x : ℝ) => x*exp (x*y)) by
      unfold uncurry; fun_prop).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc) |>.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap h]
  simp_rw [c]
  rw [intervalIntegral.integral_sub (continuous_exp.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_exp,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem exercise_10_2_1 :
    (∀ y ∈ Icc (0:ℝ) 1, RI (fun x => x*exp (x*y)) (-1) 1) ∧
    Has (fun y => area (fun x => x*exp (x*y)) (-1) 1) 0 1 (exp 1 - exp (-1) - 2) := by
  rw [← exponentialValue]
  exact p103_l11 (F := fun x y => x*exp (x*y)) (by norm_num) zero_le_one
    (by unfold uncurry; fun_prop)
abbrev ExponentialOnRectangle := exercise_10_2_1 -- 107:5-9 Reversing the order avoids division by the parameter.

def p107_l42 (x y : ℝ) := (x^2-y^2)/(x^2+y^2)^2
abbrev SingularKernel := p107_l42 -- 107:35-52 The integrand is evaluated only away from the joint singularity.

theorem p107_l53 {x : ℝ} (hx : 0 < x) :
    (∫ y in (0:ℝ)..1, SingularKernel x y) = 1/(1+x^2) ∧
    (∫ y in (0:ℝ)..1, SingularKernel y x) = -(1/(1+x^2)) := by
  have d (y : ℝ) : HasDerivAt (fun t => t/(x^2+t^2)) (SingularKernel x y) y := by
    have r := (hasDerivAt_id' y).div (((hasDerivAt_id' y).pow 2).const_add (x^2))
      (show x^2+y^2 ≠ 0 by positivity)
    convert! r using 1
    simp only [Pi.pow_apply]
    unfold SingularKernel p107_l42
    ring
  have c : Continuous (SingularKernel x) :=
    Continuous.div (by fun_prop) (by fun_prop) (by intro; positivity)
  have e : (∫ y in (0:ℝ)..1, SingularKernel x y) = 1/(1+x^2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y) (c.intervalIntegrable _ _)]
    simp [add_comm]
  have a : (fun y => SingularKernel y x) = fun y => -SingularKernel x y := by
    funext y; unfold SingularKernel p107_l42; rw [add_comm (y^2),← neg_div,neg_sub]
  exact ⟨e,by rw [a,intervalIntegral.integral_neg,e]⟩
abbrev SingularSlices := @p107_l53 -- 107:35-55 Both sections at positive outer parameters have elementary primitives.

private lemma improperValues :
    Tendsto (fun ε : ℝ => ∫ y in ε..1, ∫ x in (0:ℝ)..1, SingularKernel x y)
      (𝓝[>] 0) (𝓝 (-(π/4))) ∧
    Tendsto (fun ε : ℝ => ∫ x in ε..1, ∫ y in (0:ℝ)..1, SingularKernel x y)
      (𝓝[>] 0) (𝓝 (π/4)) := by
  have h : Tendsto (fun ε : ℝ => arctan 1 - arctan ε) (𝓝[>] 0) (𝓝 (π/4)) := by
    simpa [arctan_one] using
      (show ContinuousWithinAt (fun ε : ℝ => arctan 1 - arctan ε) (Ioi 0) 0 from
        (continuous_const.sub continuous_arctan).continuousWithinAt).tendsto
  have u : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ uIcc ε 1, 0 < x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε h x hx
    rw [uIcc_of_le h.2.le] at hx
    exact h.1.trans_le hx.1
  constructor
  · apply h.neg.congr'
    filter_upwards [u] with ε k
    rw [← integral_one_div_one_add_sq,← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x hx => (p107_l53 (k x hx)).2.symm
  apply h.congr'
  filter_upwards [u] with ε k
  rw [← integral_one_div_one_add_sq]
  exact intervalIntegral.integral_congr fun x hx => (p107_l53 (k x hx)).1.symm

theorem exercise_10_2_6 :
    (∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ x ∈ Icc ε 1, RI (SingularKernel x) 0 1 ∧ RI (fun y => SingularKernel y x) 0 1) ∧
      RI (fun y => area (fun x => SingularKernel x y) 0 1) ε 1 ∧
      RI (fun x => area (SingularKernel x) 0 1) ε 1) ∧
    Tendsto (fun ε => area (fun y => area (fun x => SingularKernel x y) 0 1) ε 1)
      (𝓝[>] 0) (𝓝 (-(π/4))) ∧
    Tendsto (fun ε => area (fun x => area (SingularKernel x) 0 1) ε 1)
      (𝓝[>] 0) (𝓝 (π/4)) := by
  have c {ε : ℝ} (h : ε ∈ Ioo (0:ℝ) 1) :
      ContinuousOn (uncurry SingularKernel) (Icc 0 1 ×ˢ Icc ε 1) ∧
      ContinuousOn (uncurry (flip SingularKernel)) (Icc 0 1 ×ˢ Icc ε 1) := by
    simp only [uncurry,flip,SingularKernel,p107_l42]
    constructor <;> apply ContinuousOn.div (by fun_prop) (by fun_prop)
    all_goals
      intro z hz
      have p : 0 < z.2 := h.1.trans_le hz.2.1
      positivity
  refine ⟨?_,improperValues.1.congr' ?_,improperValues.2.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε h
    have a := p103_l11 zero_le_one h.2.le (c h).1
    have b := p103_l11 zero_le_one h.2.le (c h).2
    exact ⟨fun x hx => ⟨b.1 x hx,a.1 x hx⟩,a.2.1,b.2.1⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε h
    exact (p103_l11 zero_le_one h.2.le (c h).1).2.2.symm
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε h
  exact (p103_l11 zero_le_one h.2.le (c h).2).2.2.symm
abbrev OppositeImproperValues := exercise_10_2_6 -- 107:35-55 Cutting off the outer variable, rather than taking a square cutoff, gives opposite quarter-pi limits.

end Lebl.BasicAnalysis2.Chapter10
