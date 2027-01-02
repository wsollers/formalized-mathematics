import Kinsey.TopologyOfSurfaces.Chapter11.SimpleCurves
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Green's theorem for a region in the plane bounded by a simple closed curve, possibly
with holes bounded by further simple closed curves. The curves are piecewise smooth. The
boundary consists of the outer curve, run counterclockwise, and the curves around the
holes, run clockwise. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter10.Tiling Complex Metric Set MeasureTheory Filter Topology
open scoped Real Manifold ContDiff
noncomputable section
namespace Green

/-- The points on a curve together with those it encloses. -/
def sheet (γ : ℝ → ℂ) : Set ℂ := inside (trace γ) ∪ trace γ

/-- A region in the plane: what is left of the disc bounded by a simple closed curve after
the insides of finitely many disjoint smaller discs are taken out. -/
structure Region where
  outer : ℝ → ℂ
  holes : ℕ
  hole : Fin holes → ℝ → ℂ
  outer_simple : SimpleCurve outer
  outer_turn : Counterclockwise outer
  hole_simple : ∀ i, SimpleCurve (hole i)
  hole_turn : ∀ i, Counterclockwise (hole i)
  within : ∀ i, sheet (hole i) ⊆ inside (trace outer)
  apart : Pairwise fun i j => Disjoint (sheet (hole i)) (sheet (hole j))

def Region.carrier (R : Region) : Set ℂ := sheet R.outer \ ⋃ i, inside (trace (R.hole i))

/-- The integral of `P dx + Q dy` along a curve. -/
def along (γ : ℝ → ℂ) (P Q : ℂ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im

/-- The integral over the whole boundary, with the region on the left. -/
def Region.around (R : Region) (P Q : ℂ → ℝ) : ℝ :=
  along R.outer P Q + ∑ i, along (back (R.hole i)) P Q

/-- The partial derivatives in the two coordinates. -/
def dx (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z 1
def dy (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z I

lemma along_back (γ : ℝ → ℂ) (P Q : ℂ → ℝ) : along (back γ) P Q = -along γ P Q := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im) 1
  rw [sub_self,sub_zero] at e
  rw [along,along,← e,← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change P (γ (1-t)) * (deriv (back γ) t).re + Q (γ (1-t)) * (deriv (back γ) t).im = -_
  rw [back_deriv,neg_re,neg_im]; ring

variable {γ : ℝ → ℂ}

lemma SimpleCurve.sheet_compact (h : SimpleCurve γ) : IsCompact (sheet γ) := by
  have e : sheet γ = closure (inside (trace γ)) := (inside_closure h.loop).symm
  rw [e]
  exact (inside_bounded h.loop).isCompact_closure

lemma Region.compact (R : Region) : IsCompact R.carrier :=
  R.outer_simple.sheet_compact.diff
    (isOpen_iUnion fun i => inside_open (R.hole_simple i).loop)

lemma Region.outer_sub (R : Region) : trace R.outer ⊆ R.carrier := fun z hz =>
  ⟨.inr hz,fun h => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (R.within i (.inl hi)).1 hz⟩

lemma Region.hole_sub (R : Region) (i : Fin R.holes) : trace (R.hole i) ⊆ R.carrier := fun z hz =>
  ⟨.inl (R.within i (.inr hz)),fun h => by
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases e : i = j
    · subst e; exact hj.1 hz
    · exact disjoint_left.mp (R.apart e) (.inr hz) (.inl hj)⟩

variable {A : ℂ → ℂ}

lemma slant_on (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) (S : Set ℂ) :
    IntegrableOn (fun z => 2 * I * slant A z) S :=
  ((continuous_const.mul (slant_cont hA)).integrable_of_hasCompactSupport
    ((slant_compact hc).mul_left)).integrableOn

/-- One counterclockwise curve. -/
lemma SimpleCurve.green (h : SimpleCurve γ) (turn : Counterclockwise γ) (hA : ContDiff ℝ 1 A)
    (hc : HasCompactSupport A) : contour γ A = ∫ z in inside (trace γ), 2 * I * slant A z := by
  rw [h.contour_eq hA hc,← integral_indicator (inside_open h.loop).measurableSet]
  have off : ∀ᵐ z, z ∉ trace γ := measure_eq_zero_iff_ae_notMem.mp h.trace_null
  refine integral_congr_ae ?_
  filter_upwards [off] with z hz
  by_cases k : z ∈ inside (trace γ)
  · rw [indicator_of_mem k,turn z k,mul_one]
  · rw [indicator_of_notMem k,h.outside_wind (fun q => q.elim k hz),mul_zero]

/-- The region and its holes together fill the inside of the outer curve. -/
lemma Region.green (R : Region) (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    contour R.outer A - ∑ i, contour (R.hole i) A = ∫ z in R.carrier, 2 * I * slant A z := by
  have mh (i) : MeasurableSet (inside (trace (R.hole i))) :=
    (inside_open (R.hole_simple i).loop).measurableSet
  have disj : Pairwise (Function.onFun Disjoint fun i => inside (trace (R.hole i))) :=
    fun i j ne => (R.apart ne).mono subset_union_left subset_union_left
  have sub : (⋃ i, inside (trace (R.hole i))) ⊆ sheet R.outer :=
    iUnion_subset fun i z hz => .inl (R.within i (.inl hz))
  have whole : inside (trace R.outer) =ᵐ[volume] sheet R.outer := by
    have := union_ae_eq_left_of_ae_eq_empty (s := inside (trace R.outer))
      (ae_eq_empty.mpr R.outer_simple.trace_null)
    exact this.symm
  rw [Region.carrier,setIntegral_sdiff (MeasurableSet.iUnion mh) (slant_on hA hc _) sub,
    integral_iUnion_fintype mh disj fun i => slant_on hA hc _,
    R.outer_simple.green R.outer_turn hA hc,setIntegral_congr_set whole]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (R.hole_simple i).green (R.hole_turn i) hA hc)

/-- The real part of `(P - i Q) dz` is `P dx + Q dy`. -/
lemma ClosedCurve.along_eq (h : ClosedCurve γ) (hA : Continuous A) {P Q : ℂ → ℝ}
    (e : ∀ z ∈ trace γ, A z = P z - Q z * I) : along γ P Q = (contour γ A).re := by
  obtain ⟨B,-,speed⟩ := h.bound
  have i : IntervalIntegrable (fun t => A (γ t) * deriv γ t) volume 0 1 := by
    obtain ⟨N,hN⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hA.comp h.cont).continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := N*B) (by simp)
      (((hA.comp h.cont).measurable.mul (measurable_deriv γ)).aestronglyMeasurable) ?_
    filter_upwards [speed,ae_restrict_mem measurableSet_Ioc] with t a b
    rw [norm_mul]
    have n := hN t (Ioc_subset_Icc_self b)
    exact mul_le_mul n a (norm_nonneg _) ((norm_nonneg _).trans n)
  have r := reCLM.intervalIntegral_comp_comm i
  refine Eq.trans ?_ r
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  change _ = (A (γ t) * deriv γ t).re
  rw [e _ ⟨t,ht,rfl⟩]
  simp

/-- A field smooth near a compact set agrees near the set with one of compact support. -/
lemma extend {P Q : ℂ → ℝ} {U K : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (sub : K ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    ∃ A : ℂ → ℂ, ContDiff ℝ 1 A ∧ HasCompactSupport A ∧
      ∀ z ∈ K, A =ᶠ[𝓝 z] fun w => P w - Q w * I := by
  obtain ⟨L,hL,low,high⟩ := exists_compact_between hK hU sub
  obtain ⟨χ,one,zero,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1)
    𝓘(ℝ,ℂ) hK.isClosed low
  have sχ : ContDiff ℝ 1 χ := χ.contMDiff.contDiff
  let A (z : ℂ) : ℂ := (χ z : ℂ) * (P z - Q z * I)
  have off : ∀ z ∉ L, A z = 0 := fun z hz => by simp [A,zero z hz]
  have supp : tsupport A ⊆ L :=
    closure_minimal (fun z hz => by_contra fun k => hz (off z k)) hL.isClosed
  refine ⟨A,contDiff_iff_contDiffAt.mpr fun z => ?_,hL.of_isClosed_subset (isClosed_tsupport _) supp,
    fun z hz => ?_⟩
  · by_cases hz : z ∈ U
    · have p := (hP.contDiffAt (hU.mem_nhds hz))
      have q := (hQ.contDiffAt (hU.mem_nhds hz))
      have c : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := ofRealCLM.contDiff
      exact (c.contDiffAt.comp z sχ.contDiffAt).mul
        ((c.contDiffAt.comp z p).sub ((c.contDiffAt.comp z q).mul contDiffAt_const))
    · have n : A =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun k => hz (high k)] with w hw
          using off w hw
      exact contDiffAt_const.congr_of_eventuallyEq n
  · filter_upwards [eventually_nhdsSet_iff_forall.mp one z hz] with w hw
    simp [A,hw]

lemma slant_curl {P Q : ℂ → ℝ} {z : ℂ} (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q z)
    (e : A =ᶠ[𝓝 z] fun w => P w - Q w * I) : (2 * I * slant A z).re = dx Q z - dy P z := by
  have d : HasFDerivAt (fun w => (P w : ℂ) - Q w * I)
      (ofRealCLM.comp (fderiv ℝ P z) - (ofRealCLM.comp (fderiv ℝ Q z)).smulRight I) z := by
    refine (ofRealCLM.hasFDerivAt.comp z hP.hasFDerivAt).sub ?_
    have q := (ofRealCLM.hasFDerivAt.comp z hQ.hasFDerivAt)
    refine (q.mul_const I).congr_fderiv ?_
    ext; simp [mul_comm]
  rw [slant,e.fderiv_eq,d.fderiv]
  simp [dx,dy]
  ring
end Green

open Green

/-- **Green's theorem** for a region bounded by piecewise smooth curves. -/
-- `∂P/∂y` in place of `∂P/∂x`: added because of Errata Kinsey-008. The condition that the
-- coefficients are continuously differentiable near the region: added because of Errata Kinsey-007.
theorem theorem_11_27_corrected (R : Region) {U : Set ℂ} (hU : IsOpen U) (sub : R.carrier ⊆ U)
    {P Q : ℂ → ℝ} (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    R.around P Q = ∫ z in R.carrier, dx Q z - dy P z := by
  obtain ⟨A,hA,hc,near⟩ := extend R.compact hU sub hP hQ
  have on (z) (hz : z ∈ R.carrier) : A z = P z - Q z * I := (near z hz).self_of_nhds
  have g := congrArg re (R.green hA hc)
  rw [sub_re,re_sum] at g
  have r := reCLM.integral_comp_comm (slant_on hA hc R.carrier)
  change ∫ z in R.carrier, (2 * I * slant A z).re = (∫ z in R.carrier, 2 * I * slant A z).re at r
  rw [← r] at g
  rw [Region.around,R.outer_simple.along_eq hA.continuous fun z hz => on z (R.outer_sub hz)]
  simp_rw [along_back]
  rw [Finset.sum_neg_distrib,← sub_eq_add_neg,Finset.sum_congr rfl fun i _ =>
    (R.hole_simple i).along_eq hA.continuous fun z hz => on z (R.hole_sub i hz),g]
  refine setIntegral_congr_fun R.compact.measurableSet fun z hz => ?_
  have dU {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f U) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds (sub hz))).differentiableAt one_ne_zero
  exact slant_curl (dU hP) (dU hQ) (near z hz)
abbrev GreenTheorem := @theorem_11_27_corrected

end
end Kinsey.TopologyOfSurfaces.Chapter11
