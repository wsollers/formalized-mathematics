import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Stokes
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {E : Set (R n)}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "I" => Icc (0:ℝ) 1

set_option maxHeartbeats 1000000 in
theorem helper_integral_c1 (o : IsOpen E) (H : (R n) → ℝ → ℝ)
    (h : ∀ x ∈ E, ∀ t ∈ I, ContDiffAt ℝ 1 (uncurry H) (x,t)) :
    ContDiffOn ℝ 1 (fun x => ∫ t in I, H x t) E ∧
    ∀ x ∈ E, ∀ w : R n, fderiv ℝ (fun x => ∫ t in I, H x t) x w =
      ∫ t in I, fderiv ℝ (fun y => H y t) x w := by
  let L := ContinuousLinearMap.inl ℝ (R n) ℝ
  let P (x : R n) (t : ℝ) := (fderiv ℝ (uncurry H) (x,t)).comp L
  have d (x) (hx : x ∈ E) (t) (ht : t ∈ I) : HasFDerivAt (fun y => H y t) (P x t) x := by
    have l : HasFDerivAt (fun y : R n => (y,t)) L x :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact ((h x hx t ht).differentiableAt one_ne_zero).hasFDerivAt.comp x l
  have C : ContinuousOn (uncurry P) (E ×ˢ I) := fun z hz =>
    (((h _ hz.1 _ hz.2).continuousAt_fderiv one_ne_zero).clm_comp
      continuousAt_const).continuousWithinAt
  have p (x) (hx : x ∈ E) : ContinuousOn (P x) I :=
    C.comp (f := fun t => (x,t)) (by fun_prop) (fun t ht => ⟨hx,ht⟩)
  have b (x) (hx : x ∈ E) : IntegrableOn (H x) I := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact fun t ht => ((h x hx t ht).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have q (x) (hx : x ∈ E) :
      HasFDerivAt (fun y => ∫ t in I, H y t) (∫ t in I, P x t) x ∧
      ContinuousAt (fun y => ∫ t in I, P y t) x := by
    obtain ⟨K,k,uk,v⟩ := exists_compact_subset o hx
    have u := mem_interior_iff_mem_nhds.mp uk
    obtain ⟨M,m⟩ := (k.prod isCompact_Icc).bddAbove_image
      (C.norm.mono (prod_mono v Subset.rfl))
    have r : ∀ᵐ t ∂volume.restrict I, ∀ y ∈ K, ‖P y t‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact fun y hy => m ⟨(y,t),⟨hy,ht⟩,rfl⟩
    constructor
    · refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict I) (F := H) (F' := P)
        (bound := fun _ => M) u ?_ (b x hx) ((p x hx).aestronglyMeasurable measurableSet_Icc)
        r (integrable_const _) ?_
      · exact (eventually_mem_set.mpr (o.mem_nhds hx)).mono fun y hy => (b y hy).aestronglyMeasurable
      exact (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => d y (v hy) t ht
    apply continuousAt_of_dominated (bound := fun _ => M)
    · filter_upwards [o.mem_nhds hx] with y hy
      exact (p y hy).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [u] with y hy
      exact r.mono fun _ ht => ht y hy
    · exact integrable_const _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have s : ContinuousAt (fun y : R n => (y,t)) x := continuousAt_id.prodMk continuousAt_const
    exact (((h x hx t ht).continuousAt_fderiv one_ne_zero).comp
      (f := fun y : R n => (y,t)) s).clm_comp continuousAt_const
  constructor
  · rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen o]
    refine ⟨fun x hx => (q x hx).1.differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (show ContinuousOn (fun y => ∫ t in I, P y t) E from
      fun x hx => (q x hx).2.continuousWithinAt).congr fun x hx => (q x hx).1.fderiv
  intro x hx w
  rw [(q x hx).1.fderiv,ContinuousLinearMap.integral_apply ((p x hx).integrableOn_compact isCompact_Icc)]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    congrArg (fun l : (R n) →L[ℝ] ℝ => l w) (d x hx t ht).fderiv.symm
noncomputable abbrev DifferentiateUnitIntegral := @helper_integral_c1

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
