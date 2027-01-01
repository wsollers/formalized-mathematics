import Kinsey.TopologyOfSurfaces.Chapter11.Forms
import Kinsey.TopologyOfSurfaces.Chapter06.Boundary
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter06 MeasureTheory Set
open scoped Interval
noncomputable section

def p247_l13 {n : ℕ} {x y : Point n} (w : Point n → Point n →L[ℝ] ℝ)
    (c : Path x y) (_ : CurveIntegrable w c) : ℝ := curveIntegral w c
abbrev OrientedLineIntegral := @p247_l13

def p247_l16 {n : ℕ} (s : Set (Fin 2 → ℝ)) (p : (Fin 2 → ℝ) → Point n)
    (_ : Differentiable ℝ p) (a : EuclideanForm n 2)
    (_ : IntegrableOn (fun x => a (p x) (fun i => fderiv ℝ p x (Pi.single i 1))) s) :=
  ∫ x in s, a (p x) (fun i => fderiv ℝ p x (Pi.single i 1))
abbrev OrientedSurfaceIntegral := @p247_l16

def p247_l19 {n : ℕ} (s : Set R3) (p : R3 → Point n)
    (_ : Differentiable ℝ p) (a : EuclideanForm n 3)
    (_ : IntegrableOn (fun x => a (p x) (fun i => fderiv ℝ p x (Pi.single i 1))) s) :=
  ∫ x in s, a (p x) (fun i => fderiv ℝ p x (Pi.single i 1))
abbrev OrientedVolumeIntegral := @p247_l19

theorem p248_l16 {n : ℕ} {x y : Point n} (w : Point n → Point n →L[ℝ] ℝ)
    (c : Path x y) (h : CurveIntegrable w c) :
    OrientedLineIntegral w c.symm h.symm = -OrientedLineIntegral w c h :=
  curveIntegral_symm w c
abbrev ReversedPathIntegral := @p248_l16

theorem p248_l20_counterexample :
    (∫ _x in (0:ℝ)..1, ∫ _y in (0:ℝ)..1, (1:ℝ)) ≠
      -(∫ _y in (0:ℝ)..1, ∫ _x in (0:ℝ)..1, (1:ℝ)) := by
  norm_num
abbrev IterationOrderIsNotOrientation := p248_l20_counterexample

-- The sign comes from the form, not from the order of integration:
-- added because of Errata Kinsey-049.
theorem p248_l20_corrected {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (a b c d : ℝ) (i j : Fin 3) (u v : R3) :
    (∫ x in a..b, ∫ y in c..d, f x y) = (∫ y in c..d, ∫ x in a..b, f x y) ∧
      minor i j u v = -minor j i u v :=
  ⟨intervalIntegral_intervalIntegral_swap
    ((hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)),theorem_11_22 i j u v⟩
abbrev IterationOrderKeepsValue := @p248_l20_corrected

theorem theorem_11_25 {F f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf.intervalIntegrable
abbrev OrientedFundamentalTheorem := @theorem_11_25

theorem theorem_11_23_1_obstruction :
    ∃ F : Coeff, Differentiable ℝ F ∧ ¬ DifferentiableAt ℝ (partialD 0 F) 0 := by
  let g (x : ℝ) := ∫ t in (0:ℝ)..x, |t|
  have hc : Continuous (abs : ℝ → ℝ) := continuous_abs
  have hg (x : ℝ) : HasDerivAt g |x| x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  let F (x : R3) := g (x 0)
  have hF : Differentiable ℝ F :=
    (show Differentiable ℝ g from fun x => (hg x).differentiableAt).comp
      (by fun_prop : Differentiable ℝ (fun x : R3 => x 0))
  refine ⟨F,hF,fun h => not_differentiableAt_abs_zero ?_⟩
  let l (t : ℝ) : R3 := t • Pi.single 0 1
  have hl (t : ℝ) : HasDerivAt l (Pi.single 0 1) t := by
    simpa [l] using (hasDerivAt_id' t).smul_const (Pi.single 0 1 : R3)
  have he : partialD 0 F ∘ l = abs := by
    funext t
    have hid : F ∘ l = g := by funext s; simp [F,l]
    have hdl := (hF (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
    rw [hid] at hdl
    exact hdl.unique (hg t)
  have h0 : DifferentiableAt ℝ (partialD 0 F) (l 0) := by simpa [l] using h
  rw [← he]
  exact h0.comp 0 (hl 0).differentiableAt
abbrev FirstPartialNeedNotBeDifferentiable := theorem_11_23_1_obstruction

def endChain : Chain (ℝ × ℝ) →ₗ[ℤ] Chain ℝ :=
  ExtendCells fun p => atom p.2 - atom p.1

theorem p250_l10 (F : ℝ → ℝ) (a b : ℝ) :
    ExtendCells F (endChain (atom (a,b))) = F b - F a := by
  simp [ExtendCells,endChain]
abbrev EvaluateBoundary := p250_l10

theorem p250_l15 {F f : ℝ → ℝ} (hf : Continuous f) (hF : ∀ x, HasDerivAt F (f x) x)
    (c : Chain (ℝ × ℝ)) :
    ExtendCells (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) c = ExtendCells F (endChain c) := by
  have e : ExtendCells (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) =
      (ExtendCells F).comp endChain := by
    apply cells_ext
    rintro ⟨a,b⟩
    rw [LinearMap.comp_apply,p250_l10,onAtom]
    exact theorem_11_25 hf.continuousOn (fun x _ => hF x)
  exact DFunLike.congr_fun e c
abbrev StokesForIntervals := @p250_l15

def circuit (P Q : XY → ℝ) (a b : XY) : ℝ :=
  ((∫ x in a.1..b.1, P (x,a.2)) - ∫ x in a.1..b.1, P (x,b.2)) +
    (∫ y in a.2..b.2, Q (b.1,y)) - ∫ y in a.2..b.2, Q (a.1,y)

theorem theorem_11_27_counterexample :
    let P : XY → ℝ := Prod.snd
    let Q : XY → ℝ := fun _ => 0
    ContDiff ℝ 2 P ∧ ContDiff ℝ 2 Q ∧
      circuit P Q (0,0) (1,1) ≠
        ∫ x in Icc ((0,0) : XY) (1,1), fderiv ℝ Q x (1,0) - fderiv ℝ P x (1,0) := by
  exact ⟨by fun_prop, by fun_prop, by norm_num [circuit,fderiv_snd]⟩
abbrev HorizontalDerivativeMisprint := theorem_11_27_counterexample

theorem theorem_11_27_rectangle (P Q : XY → ℝ) (a b : XY) (hab : a ≤ b)
    (hp : ContinuousOn P (Icc a b)) (hq : ContinuousOn Q (Icc a b))
    (dp : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, DifferentiableAt ℝ P x)
    (dq : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, DifferentiableAt ℝ Q x)
    (hi : IntegrableOn (fun x => fderiv ℝ Q x (1,0) - fderiv ℝ P x (0,1)) (Icc a b)) :
    circuit P Q a b =
      -- direction of the second derivative changed because of Errata Kinsey-008
      ∫ x in Icc a b, fderiv ℝ Q x (1,0) - fderiv ℝ P x (0,1) := by
  have e := integral_divergence_prod_Icc_of_hasFDerivAt_of_le Q (-P) (fderiv ℝ Q)
    (fun x => -fderiv ℝ P x) a b hab hq hp.neg (fun x h => (dq x h).hasFDerivAt)
    (fun x h => (dp x h).hasFDerivAt.neg) (by simpa [sub_eq_add_neg] using hi)
  simp only [ContinuousLinearMap.neg_apply,Pi.neg_apply,intervalIntegral.integral_neg,
    ← sub_eq_add_neg] at e
  rw [e]; unfold circuit; ring
abbrev CounterclockwiseRectangleGreen := theorem_11_27_rectangle

end
end Kinsey.TopologyOfSurfaces.Chapter11
