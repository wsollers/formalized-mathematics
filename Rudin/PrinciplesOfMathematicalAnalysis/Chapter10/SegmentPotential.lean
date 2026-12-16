import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Exact
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Stokes
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
local notation "S" => definition_10_26_simplex
local notation "F" => definition_10_11_integral
variable {n : ℕ} {E : Set (R n)}
variable {ω : (Fin 1 → Fin n) → (R n) → ℝ}

def helper_covector (ω : (Fin 1 → Fin n) → (R n) → ℝ) (x : R n) :=
  ∑ i : Fin n, ω (fun _ => i) x • (ContinuousLinearMap.proj i : (R n) →L[ℝ] ℝ)
noncomputable abbrev CoefficientsAsCovector := @helper_covector
local notation "L" => helper_covector

def helper_segment_period (ω : (Fin 1 → Fin n) → (R n) → ℝ) (x y : R n) :=
  F ω (Q 1) (S ![x,y])
noncomputable abbrev OrientedSegmentIntegral := @helper_segment_period
local notation "P" => helper_segment_period

theorem helper_covector_cont (c : ∀ I, ContinuousOn (ω I) E) : ContinuousOn (L ω) E := by
  unfold helper_covector
  exact continuousOn_finsetSum _ fun i _ => (c _).smul continuousOn_const
noncomputable abbrev ContinuousCovector := @helper_covector_cont

theorem helper_segment_integral (ω : (Fin 1 → Fin n) → (R n) → ℝ) (x y : R n) :
    P ω x y = ∫ t in (0:ℝ)..1, L ω (AffineMap.lineMap x y t) (y-x) := by
  have a : Q 1 = (fun u : R 1 => u 0) ⁻¹' Icc (0:ℝ) 1 := by
    ext u; simp [example_10_4_simplex,Pi.le_def,Fin.forall_fin_one]
  let γ := fun t : ℝ => x + t • (y-x)
  have d (i : Fin n) (t : ℝ) : HasDerivAt (fun u => γ u i) ((y-x) i) t := by
    simpa [γ] using ((hasDerivAt_id' t).mul_const ((y-x) i)).const_add (x i)
  have b : S ![x,y] = fun u : R 1 => γ (u 0) := by
    funext u; simp [definition_10_26_simplex,γ]
  rw [helper_segment_period,a,b,definition_10_11_line _ zero_le_one
    (fun t _ i => (d i t).differentiableAt)]
  apply intervalIntegral.integral_congr
  intro t _
  have e : AffineMap.lineMap x y t = γ t := by
    rw [AffineMap.lineMap_apply_module]; unfold γ; module
  simp [e,helper_covector, (d _ _).deriv]
noncomputable abbrev SegmentIntegralCovector := @helper_segment_integral

theorem helper_increments {g : (R n) → ℝ} (o : IsOpen E) (c : ∀ I, ContinuousOn (ω I) E)
    (h : ∀ x ∈ E, ∀ᶠ y in 𝓝 x, g y - g x = P ω x y) :
    ContDiffOn ℝ 1 g E ∧ ∀ x ∈ E, ∀ i : Fin n, fderiv ℝ g x (Pi.single i 1) = ω (fun _ => i) x := by
  have a (x) (m : x ∈ E) : HasFDerivAt g (L ω x) x := by
    have q := HasFDerivAt.curveIntegral_segment_source' (a := x) (ω := L ω)
      (Filter.eventually_of_mem (o.mem_nhds m) fun y hy =>
        (helper_covector_cont c).continuousAt (o.mem_nhds hy))
    apply (q.add_const (g x)).congr_of_eventuallyEq
    filter_upwards [h x m] with y hy
    rw [helper_segment_integral] at hy
    simp only [curveIntegral_segment]
    exact sub_eq_iff_eq_add.mp hy
  constructor
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) o).mpr
      ⟨fun x hx => (a x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (helper_covector_cont c).congr fun x hx => (a x hx).fderiv
  intro x hx i
  simp [(a x hx).fderiv,helper_covector,Pi.single_apply]
noncomputable abbrev PrimitiveFromLocalIncrements := @helper_increments

theorem helper_triangle_stokes (h : definition_10_34_closed E ω)
    {p x y : R n} (s : definition_10_30 E (id ∘ S ![p,x,y])) :
    P ω p y - P ω p x = P ω x y := by
  have t := theorem_10_33_simplex s h.2.1
  rw [definition_10_30_compat,definition_10_29_triangle,
    definition_10_13_zero.mp h.2.2 _ _ (Or.inr rfl) s.2.1
      (fun u hu => (s.2.2 u hu).of_le (by norm_num))] at t
  simp [definition_10_30_integral,definition_10_30_transform] at t
  unfold helper_segment_period
  linarith
noncomputable abbrev SimplexSegmentDifference := @helper_triangle_stokes

theorem exercise_10_24_triangle (v : Convex ℝ E) (h : definition_10_34_closed E ω)
    {p x y : R n} (a : p ∈ E) (b : x ∈ E) (c : y ∈ E) :
    P ω p y - P ω p x = P ω x y := by
  have s : definition_10_30 E (id ∘ S ![p,x,y]) := by
    refine definition_10_30_image h.1 h.1 contDiffOn_id (mapsTo_id E) _ ?_
    intro u hu
    rw [helper_weights_affine]
    apply v.sum_mem (fun i _ => (helper_weights_nonneg u).mp hu i) (helper_weights_sum u)
    intro i _
    fin_cases i <;> simp [a,b,c]
  exact helper_triangle_stokes h s
noncomputable abbrev TrianglePeriodByStokes := @exercise_10_24_triangle

theorem exercise_10_24 (v : Convex ℝ E) (h : definition_10_34_closed E ω)
    {p : R n} (a : p ∈ E) :
    definition_10_34 E ω ∧ ContDiffOn ℝ 1 (P ω p) E ∧
    (∀ x ∈ E, ∀ i : Fin n, fderiv ℝ (P ω p) x (Pi.single i 1) = ω (fun _ => i) x) ∧
    ∀ x ∈ E, ∀ y ∈ E, P ω p y - P ω p x =
      ∑ i, (y i - x i) * ∫ t in (0:ℝ)..1, ω (fun _ => i) ((1-t) • x + t • y) := by
  have c := fun I => (h.2.1 I).continuousOn
  have b := helper_increments (g := P ω p) h.1 c (fun x hx =>
    eventually_of_mem (h.1.mem_nhds hx) fun _ hy => exercise_10_24_triangle v h a hx hy)
  refine ⟨(remarks_10_35_primitive h.1 c).mpr ⟨_,b⟩,b.1,b.2,?_⟩
  intro x hx y hy
  rw [exercise_10_24_triangle v h a hx hy,helper_segment_integral]
  have u (i : Fin n) : IntervalIntegrable
      (fun t : ℝ => ω (fun _ => i) ((1-t) • x + t • y) * (y i - x i)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ((c _).comp (f := fun t : ℝ => (1-t) • x + t • y) (by fun_prop)
      (fun t ht => v hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))).mul continuousOn_const
  simp only [helper_covector,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Pi.sub_apply,AffineMap.lineMap_apply_module]
  rw [intervalIntegral.integral_finsetSum (fun i _ => u i)]
  exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_mul_const,mul_comm]
noncomputable abbrev SegmentPotential := @exercise_10_24

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
