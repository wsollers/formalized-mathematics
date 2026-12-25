import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.MobiusStrip
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ChartChange

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter Function Real
open scoped Topology ContDiff

namespace Mobius

/-- Travel once around the middle circle as t runs from zero to one. -/
def core (t : ℝ) : R 2 := ![π*t,1]

lemma coreContinuous : Continuous core := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [core] <;> fun_prop

lemma corePoint (t : ℝ) : cover (core t) ∈ strip :=
  ⟨π*t,1,by norm_num,rfl⟩

variable (c d : Patch strip 2) {t : ℝ}

def jacobian (t : ℝ) :=
  LinearMap.det (fderiv ℝ (c.back ∘ cover) (core t)).toLinearMap

lemma nearby (hc : cover (core t) ∈ c.W) :
    ∀ᶠ x in 𝓝 (core t), cover x ∈ strip ∩ c.W := by
  have height : core t 1 ∈ Ioo (0:ℝ) 2 := by norm_num [core]
  filter_upwards [((continuous_apply 1).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds height)),smooth.continuous.continuousAt.preimage_mem_nhds
      (c.openW.mem_nhds hc)] with x hx hw
  exact ⟨⟨x 0,x 1,Ioo_subset_Icc_self hx,rfl⟩,hw⟩

/-- The chart inverse agrees on the strip with its smooth local
extension. Near the core the entire parameter neighborhood stays
inside the strip, so the composite is smooth in the ambient plane. -/
lemma backSmooth (hc : cover (core t) ∈ c.W) :
    ContDiffAt ℝ ∞ (c.back ∘ cover) (core t) := by
  have point := (show cover (core t) ∈ strip ∩ c.W from ⟨corePoint t,hc⟩)
  obtain ⟨g,regular,equal⟩ := inverse_extension c (c.onto point)
  rw [c.right point] at regular equal
  have tends := tendsto_nhdsWithin_iff.mpr
    ⟨smooth.continuous.tendsto (core t),nearby c hc⟩
  exact (regular.comp _ smooth.contDiffAt).congr_of_eventuallyEq
    (equal.symm.comp_tendsto tends)

lemma derivative (hc : cover (core t) ∈ c.W) :
    (fderiv ℝ c.φ (c.back (cover (core t)))).comp
      (fderiv ℝ (c.back ∘ cover) (core t)) = fderiv ℝ cover (core t) := by
  have point : cover (core t) ∈ strip ∩ c.W := ⟨corePoint t,hc⟩
  have first := ((backSmooth c hc).differentiableAt (by simp)).hasFDerivAt
  have second := ((c.smooth _ (c.onto point)).differentiableAt (by simp)).hasFDerivAt
  have equal : cover =ᶠ[𝓝 (core t)] c.φ ∘ (c.back ∘ cover) := by
    filter_upwards [nearby c hc] with x hx using (c.right hx).symm
  exact ((second.comp (core t) (f := c.back ∘ cover) first).congr_of_eventuallyEq equal).fderiv.symm

lemma jacobianNonzero (hc : cover (core t) ∈ c.W) : jacobian c t ≠ 0 := by
  let L := fderiv ℝ (c.back ∘ cover) (core t)
  have inj : Injective L := by
    intro x y equal
    apply fullRank (core t)
    rw [← derivative c hc]
    simp only [ContinuousLinearMap.comp_apply]
    exact congrArg _ equal
  have bij := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨inj,bij⟩).isUnit_det'.ne_zero

lemma jacobianContinuous (hc : cover (core t) ∈ c.W) :
    ContinuousAt (jacobian c) t := by
  have diff := (backSmooth c hc).continuousAt_fderiv (by simp)
  exact ContinuousLinearMap.continuous_det.continuousAt.comp (diff.comp coreContinuous.continuousAt)

/-- Divide by the absolute value so only the sign of the determinant
remains. -/
def localSign (t : ℝ) := jacobian c t / |jacobian c t|

/-- At a common point the transition carries the differential of the
first set of coordinates to the second. Cancel the injective derivative
of the second chart and use the orientation to compare signs. -/
lemma agrees (agree : positive c d) (hc : cover (core t) ∈ c.W)
    (hd : cover (core t) ∈ d.W) : localSign c t = localSign d t := by
  let p := cover (core t)
  have first : p ∈ strip ∩ c.W := ⟨corePoint t,hc⟩
  have second : p ∈ strip ∩ d.W := ⟨corePoint t,hd⟩
  have both : c.back p ∈ Overlap c d := ⟨c.onto first,by rw [mem_preimage,c.right first]; exact second⟩
  let T := fderivWithin ℝ (Transition c d) (Overlap c d) (c.back p)
  have pos : 0 < LinearMap.det T.toLinearMap := agree _ both
  have relation : fderiv ℝ c.φ (c.back p) = (fderiv ℝ d.φ (d.back p)).comp T := by
    have chain := AtlasChange.chartDerivative c d both
    have eq : Transition c d (c.back p) = d.back p := congrArg d.back (c.right first)
    rwa [eq] at chain
  have matrix : fderiv ℝ (d.back ∘ cover) (core t) = T.comp (fderiv ℝ (c.back ∘ cover) (core t)) := by
    have chain := (derivative d hd).trans (derivative c hc).symm
    change (fderiv ℝ d.φ (d.back p)).comp _ = (fderiv ℝ c.φ (c.back p)).comp _ at chain
    rw [relation] at chain
    apply ContinuousLinearMap.ext
    intro v
    apply d.rank _ (d.onto second)
    exact DFunLike.congr_fun chain v
  have factor : jacobian d t = LinearMap.det T.toLinearMap * jacobian c t := by
    unfold jacobian
    rw [matrix,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
  unfold localSign
  rw [factor,abs_mul,abs_of_pos pos,mul_div_mul_left _ _ pos.ne']

def reflect (x : R 2) : R 2 := ![x 0+π,2-x 1]

def reflection : R 2 →L[ℝ] R 2 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,-ContinuousLinearMap.proj 1]

lemma reflectDerivative (x : R 2) : HasFDerivAt reflect reflection x := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hasFDerivAt_apply (𝕜 := ℝ) 0 x).add_const π
  exact (hasFDerivAt_apply (𝕜 := ℝ) 1 x).const_sub 2

lemma reflectionDet : LinearMap.det reflection.toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply,reflection]

lemma coreEnds : reflect (core 0) = core 1 := by
  ext i
  fin_cases i <;> norm_num [core,reflect]

lemma identified : cover ∘ reflect = cover := by
  funext x
  exact twist _ _

lemma samePoint : cover (core 1) = cover (core 0) := by
  rw [← coreEnds]
  exact congrFun identified _

/-- Differentiating the end identification in the rectangle changes
the sign in any single chart through the seam. -/
lemma reversed (hc : cover (core 1) ∈ c.W) : localSign c 1 = -localSign c 0 := by
  have diff : HasFDerivAt (c.back ∘ cover) (fderiv ℝ (c.back ∘ cover) (core 1))
      (reflect (core 0)) := by
    rw [coreEnds]
    exact ((backSmooth c hc).differentiableAt (by simp)).hasFDerivAt
  have chain := (diff.comp (core 0) (reflectDerivative _)).fderiv
  rw [Function.comp_assoc,identified] at chain
  have reverse : jacobian c 0 = -jacobian c 1 := by
    unfold jacobian
    rw [chain,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp,reflectionDet,mul_neg_one]
  unfold localSign
  rw [reverse,abs_neg,neg_div,neg_neg]

/-- A proposed orientation gives a continuous nonzero sign at every
point of the middle circle. The local calculation in any one chart
applies throughout an open neighborhood in the parameter. -/
lemma coreSign (a : Orientation strip 2) :
    ∃ u : ℝ → ℝ, Continuous u ∧ (∀ t, u t ≠ 0) ∧ u 1 = -u 0 := by
  choose chart member window using fun t => a.covers _ (corePoint t)
  let u (t) := localSign (chart t) t
  have inChart (d : Patch strip 2) (hd : d ∈ a.atlas) (t : ℝ)
      (point : cover (core t) ∈ d.W) : u t = localSign d t :=
    agrees _ _ (a.compatible _ (member t) _ hd) (window t) point
  refine ⟨u,continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro t
    have ct := jacobianContinuous _ (window t)
    have nz := jacobianNonzero _ (window t)
    have sign : ContinuousAt (localSign (chart t)) t := ct.div ct.abs (abs_ne_zero.mpr nz)
    apply sign.congr
    have path := smooth.continuous.comp coreContinuous
    filter_upwards [path.continuousAt.preimage_mem_nhds
      ((chart t).openW.mem_nhds (window t))] with s hs
    exact (inChart _ (member t) s hs).symm
  · intro t
    have nz := jacobianNonzero _ (window t)
    exact div_ne_zero nz (abs_ne_zero.mpr nz)
  rw [inChart _ (member 1) 1 (window 1),
    inChart _ (member 1) 0 (by rw [← samePoint]; exact window 1)]
  exact reversed _ (window 1)

end Mobius

/-- The Möbius strip on p. 218 is a compact embedded surface with
boundary admitting no orientation. Along the core the reflected
identification would force a continuous nonzero sign to vanish. -/
theorem p218_l40 : EmbeddedWithBoundary Mobius.strip 2 ∧
    (Boundary Mobius.strip 2).Nonempty ∧ IsCompact Mobius.strip ∧ ¬ Orientable Mobius.strip 2 := by
  refine ⟨p218_l40_strip.1,p218_l40_strip.2.1,p218_l40_strip.2.2.1,?_⟩
  rintro ⟨a⟩
  obtain ⟨u,cont,nonzero,seam⟩ := Mobius.coreSign a
  obtain ⟨t,_,zero⟩ := p218_l40_seam u cont.continuousOn seam
  exact nonzero t zero

abbrev MobiusStripIsNonorientable := p218_l40

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
