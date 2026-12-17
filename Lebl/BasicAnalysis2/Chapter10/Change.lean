import Lebl.BasicAnalysis2.Chapter10.Jordan
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.Transvection

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Function Filter Bornology
open scoped Topology Classical ENNReal
variable {ι : Type} [Fintype ι] {s t u : Set (X ι)} {f : X ι → ℝ} {g : X ι → X ι}

def p134_l65 (g : X ι → X ι) (x : X ι) := (fderiv ℝ g x).det
abbrev Jac := @p134_l65 -- 134:65-84 Use the determinant of the differential in the given coordinates.

lemma diffOnPart (o : IsOpen u) (k : s ⊆ u) (d : ContDiffOn ℝ 1 g u) :
    ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x :=
  fun _ hx => (((d.contDiffAt (o.mem_nhds (k hx))).differentiableAt
    one_ne_zero).hasFDerivAt).hasFDerivWithinAt

theorem p126_l41 (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (d : ContDiffOn ℝ 1 g u)
    (z : ∀ x ∈ s, Jac g x ≠ 0) : frontier (g '' s) ⊆ g '' frontier s := by
  have closed := (c.image_of_continuousOn (d.continuousOn.mono k)).isClosed
  intro y hy
  obtain ⟨x,hx,rfl⟩ := frontier_subset_iff_isClosed.mpr closed hy
  refine ⟨x,⟨subset_closure hx,fun h => hy.2 ?_⟩,rfl⟩
  have r : LinearMap.range (fderiv ℝ g x : X ι →ₗ[ℝ] X ι) = ⊤ :=
    LinearMap.ker_eq_bot_iff_range_eq_top.mp (by
      by_contra v; exact z x hx (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr v))
  have e := ((d.contDiffAt (o.mem_nhds (k hx))).hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj r
  rw [mem_interior_iff_mem_nhds,← e]
  exact image_mem_map (mem_interior_iff_mem_nhds.mp h)
abbrev ImageFrontier := @p126_l41 -- 126:40-127:15 A nonsingular differential sends interior points to interior points of the image.

theorem proposition_10_5_9 (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (j : Jordan s)
    (d : ContDiffOn ℝ 1 g u) (z : ∀ x ∈ s, Jac g x ≠ 0) :
    IsBounded (g '' s) ∧ Jordan (g '' s) := by
  have b := (c.image_of_continuousOn (d.continuousOn.mono k)).isBounded
  refine ⟨b,fromBoundary b (measure_mono_null (p126_l41 o k c d z) ?_)⟩
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((d.differentiableOn one_ne_zero).mono ((frontier_subset_iff_isClosed.mpr c.isClosed).trans k))
    (nullBoundary j)
abbrev CompactJordanImage := @proposition_10_5_9 -- 126:37-127:15 The compact nonsingular image is Jordan; this implication does not need injectivity.

theorem proposition_10_7_1 (A : X ι →ₗ[ℝ] X ι) (b : IsBounded s) (h : Convex ℝ s) :
    Jordan (A '' s) ∧ Content (A '' s) = |A.det| * Content s := by
  have j := exercise_10_5_2 b h
  have l := exercise_10_5_2
    ((b.isCompact_closure.image A.continuous_of_finiteDimensional).isBounded.subset
      (image_mono subset_closure)) (h.linear_image A)
  refine ⟨l,?_⟩
  rw [contentVolume l,contentVolume j,measureReal_def,measureReal_def,
    Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
abbrev LinearContent := @proposition_10_7_1 -- 134:54-64 Linear images of bounded convex sets, including open or flat boxes, scale by the absolute determinant, even when singular.
abbrev exercise_10_7_1 := @proposition_10_7_1
abbrev ProveLinearContent := @exercise_10_7_1 -- 137:133-134 Convexity and Haar scaling handle singular matrices as well.

def scalesConvex [DecidableEq ι] (A : Matrix ι ι ℝ) :=
  ∀ t : Set (X ι), IsBounded t → Convex ℝ t →
    Jordan (A.toLin' '' t) ∧ Content (A.toLin' '' t) = |A.det| * Content t

theorem p134_l63 [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hdiag : ∀ d : ι → ℝ, scalesConvex (Matrix.diagonal d))
    (hshear : ∀ t : Matrix.TransvectionStruct ι ℝ, scalesConvex t.toMatrix) :
    scalesConvex A := by
  refine Matrix.diagonal_transvection_induction scalesConvex A (fun d _ => hdiag d) hshear ?_
  intro B C hb hc t b c
  obtain ⟨j,e⟩ := hc t b c
  obtain ⟨l,f⟩ := hb _ (boundedJordan j) (c.linear_image C.toLin')
  have w : (B*C).toLin' '' t = B.toLin' '' (C.toLin' '' t) := by
    rw [Matrix.toLin'_mul,image_image]
    rfl
  rw [w]
  exact ⟨l,by rw [f,e,Matrix.det_mul,abs_mul,mul_assoc]⟩
abbrev ElementaryReduction := @p134_l63 -- 134:63-64 Diagonal maps, including singular ones, and shears suffice: the class of bounded convex sets is stable under the intermediate maps.

lemma regularPull (hs : MeasurableSet s) (d : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x)
    (i : InjOn g s) (z : ∀ x ∈ s, Jac g x ≠ 0) (q : Regular (g '' s) f) :
    Regular s (f ∘ g) := by
  let w := fun x => ENNReal.ofReal |Jac g x|
  have meas : AEMeasurable w (volume.restrict s) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume hs d
  have c : ContinuousOn g s := fun x hx => (d x hx).continuousWithinAt
  have m : AEMeasurable g ((volume.restrict s).withDensity w) :=
    (c.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  have eq : Measure.map g ((volume.restrict s).withDensity w) = volume.restrict (g '' s) :=
    map_withDensity_abs_det_fderiv_eq_addHaar volume hs.nullMeasurableSet d i
  have a : ∀ᵐ y ∂Measure.map g ((volume.restrict s).withDensity w),
      y ∈ g '' s → ContinuousWithinAt f (g '' s) y := by
    rw [eq]; exact ae_restrict_of_ae q
  have b := (ae_withDensity_iff' meas).mp (ae_of_ae_map m a)
  apply (ae_restrict_iff' hs).mp
  filter_upwards [b,ae_restrict_mem hs] with x hx u
  have p : w x ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (z x u))
  exact (hx p (mem_image_of_mem g u)).comp x (c x u) (mapsTo_image g s)

lemma pull (j : Jordan s) (hs : MeasurableSet s) (y : Jordan (g '' s))
    (d : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x) (i : InjOn g s)
    (z : ∀ x ∈ s, Jac g x ≠ 0) (r : OnRegion (g '' s) f) : OnRegion s (f ∘ g) := by
  obtain ⟨⟨C,c,h⟩,q⟩ := (regionChar y).mp r
  exact (regionChar j).mpr ⟨⟨C,c,fun x hx => h _ (mem_image_of_mem g hx)⟩,
    regularPull hs d i z q⟩

lemma productLimit {α : Type} {s : Set α} {f g : α → ℝ} (h : Limited s f) (q : Limited s g) :
    Limited s (fun x => f x*g x) := by
  obtain ⟨C,c,r⟩ := h
  obtain ⟨D,d,u⟩ := q
  exact ⟨C*D,mul_nonneg c d,fun x hx => by
    rw [abs_mul]; exact mul_le_mul (r x hx) (u x hx) (abs_nonneg _) c⟩

lemma jacCont (o : IsOpen u) (d : ContDiffOn ℝ 1 g u) : ContinuousOn (Jac g) u :=
  ContinuousLinearMap.continuous_det.comp_continuousOn (d.continuousOn_fderiv_of_isOpen o le_rfl)

lemma substitute (j : Jordan s) (hs : MeasurableSet s) (y : Jordan (g '' s))
    (d : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x) (i : InjOn g s)
    (z : ∀ x ∈ s, Jac g x ≠ 0) (c : ContinuousOn (Jac g) s) (r : OnRegion (g '' s) f)
    (b : Limited s (fun x => f (g x)*|Jac g x|)) :
    OnRegion s (f ∘ g) ∧ OnRegion s (fun x => f (g x)*|Jac g x|) ∧
    RegionInt s (fun x => f (g x)*|Jac g x|) = RegionInt (g '' s) f := by
  have p := pull j hs y d i z r
  have w := (regionChar (f := fun x => f (g x)*|Jac g x|) j).mpr
    ⟨b,((regionChar j).mp p).2.mono fun x k hx => (k hx).mul (c x hx).abs⟩
  refine ⟨p,w,?_⟩
  rw [regionBridge j w,regionBridge y r,integral_image_eq_integral_abs_det_fderiv_smul volume hs d i f]
  simp only [smul_eq_mul,mul_comm,Jac,p134_l65]

theorem theorem_10_7_2 (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (j : Jordan s)
    (d : ContDiffOn ℝ 1 g u) (i : InjOn g u) (z : ∀ x ∈ s, Jac g x ≠ 0)
    (r : OnRegion (g '' s) f) :
    OnRegion s (f ∘ g) ∧ OnRegion s (fun x => f (g x)*|Jac g x|) ∧
    RegionInt s (fun x => f (g x)*|Jac g x|) = RegionInt (g '' s) f := by
  have y := (proposition_10_5_9 o k c j d z).2
  have v := (jacCont o d).mono k
  have p := pull j c.measurableSet y (diffOnPart o k d) (i.mono k) z r
  exact substitute j c.measurableSet y (diffOnPart o k d) (i.mono k) z v r
    (productLimit ((regionChar j).mp p).1 (theorem_10_1_15 c v.abs).2.1)
abbrev ChangeOfVariables := @theorem_10_7_2 -- 134:85-137:130 Both pullbacks are Riemann integrable; nonsingularity is needed only on the compact Jordan set.

theorem exercise_10_7_3 (o : IsOpen u) (d : ContDiffOn ℝ 1 g u) (x : X ι) (c : ℝ) :
    IsOpen {y ∈ u | ‖fderiv ℝ g x - fderiv ℝ g y‖ < c} :=
  (continuousOn_const.sub (d.continuousOn_fderiv_of_isOpen o le_rfl)).norm.isOpen_inter_preimage
    o (isOpen_Iio (a := c))
abbrev DerivativeNeighborhood := @exercise_10_7_3 -- 137:140-151 The derivative variation is a continuous function on the open domain.

theorem exercise_10_7_6_corrected (o : IsOpen s) (j : Jordan s) (y : Jordan (g '' s))
    (d : ContDiffOn ℝ 1 g s) (i : InjOn g s) (z : ∀ x ∈ s, Jac g x ≠ 0)
    (r : OnRegion (g '' s) f) (b : Limited s (fun x => f (g x)*|Jac g x|)) :
    OnRegion s (f ∘ g) ∧ OnRegion s (fun x => f (g x)*|Jac g x|) ∧
    RegionInt s (fun x => f (g x)*|Jac g x|) = RegionInt (g '' s) f :=
  substitute j o.measurableSet y (diffOnPart o Subset.rfl d) i z (jacCont o d) r b
abbrev BoundedOpenSubstitution := @exercise_10_7_6_corrected -- 138:21-37 On an open domain the weighted integrand must still be bounded for proper Riemann integration.

theorem p138_l26 (o : IsOpen s) (j : Jordan s) (y : Jordan (g '' s))
    (d : ContDiffOn ℝ 1 g s) (i : InjOn g s) (z : ∀ x ∈ s, Jac g x ≠ 0)
    (r : OnRegion (g '' s) f) : OnRegion s (f ∘ g) :=
  pull j o.measurableSet y (diffOnPart o Subset.rfl d) i z r
abbrev OpenPullback := @p138_l26 -- 138:21-27 The unweighted integrability conclusion requires no extra bound on the derivative.

end Lebl.BasicAnalysis2.Chapter10
