import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Flux
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Stokes on one graph patch

Appendix C uses oriented graph integrals. For the omitted real coordinate
in Theorem 5.1.1, integrate the corresponding contraction with the volume
form. A change of frame preserving Lebesgue volume followed by a vertical
translation at each base point reduces this calculation to the lower
half-space. The projected area is signed by taking the outward direction
first, as in Appendix C.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Graph
open Complex MeasureTheory Set Filter Metric Function
open scoped ContDiff Real Topology Manifold

abbrev H (n : ℕ) := EuclideanSpace ℝ (Fin (2*n - 1))

structure Chart (n : ℕ) where
  frame : (H n × ℝ) ≃L[ℝ] E n
  volume_eq : MeasurePreserving frame
  height : H n → ℝ
  smooth : ContDiff ℝ 1 height

variable {n : ℕ} (C : Chart n) {U W : Set (E n)} {f : E n → ℂ}

def position (q : H n × ℝ) := C.frame (q.1, q.2 + C.height q.1)
def flatten (x : E n) := ((C.frame.symm x).1, (C.frame.symm x).2 - C.height (C.frame.symm x).1)
def fits (U W : Set (E n)) :=
  ∀ x ∈ W, x ∈ U ↔ (flatten C x).2 < 0

def normalComponent (v : E n) (y : H n) :=
  (C.frame.symm v).2 - fderiv ℝ C.height y (C.frame.symm v).1

def flux (v : E n) (f : E n → ℂ) : ℂ :=
  ∫ y : H n, normalComponent C v y • f (position C (y,0))

lemma position_smooth : ContDiff ℝ 1 (position C) :=
  C.frame.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add (C.smooth.comp contDiff_fst)))

lemma pullback_support (k : HasCompactSupport f) : HasCompactSupport (f ∘ position C) := by
  have c : Continuous (flatten C) := by
    unfold flatten
    have := C.smooth.continuous
    fun_prop
  apply HasCompactSupport.intro (k.image c)
  intro q hq
  by_contra ne
  exact hq ⟨position C q,subset_tsupport f ne,by simp [position,flatten]⟩

-- In the flattened coordinates the positive last direction points out
-- of the lower half-space. The graph's tangent vectors are exactly
-- (u,Dφ(y)u) in the frame. The normal coefficient is the unique scalar
-- left over after subtracting a tangent vector.
lemma outward_component (y : H n) (v : E n) (c : ℝ) :
    normalComponent C v y = c ↔
      ∃ u : H n, v = C.frame (u,fderiv ℝ C.height y u) + c • C.frame (0,1) := by
  constructor
  · rintro rfl
    refine ⟨(C.frame.symm v).1,C.frame.symm.injective ?_⟩
    simp [normalComponent]
  rintro ⟨u,rfl⟩
  simp [normalComponent]

lemma graph_derivative (y u : H n) :
    fderiv ℝ (fun w => position C (w,0)) y u = C.frame (u,fderiv ℝ C.height y u) := by
  have d := C.frame.hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (C.smooth.differentiable one_ne_zero y).hasFDerivAt)
  simp only [position,zero_add]
  change fderiv ℝ (C.frame ∘ (fun w => (id w,C.height w))) y u = _
  rw [d.fderiv]
  rfl

lemma flux_integrable (v : E n) (df : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    Integrable (fun y : H n => normalComponent C v y • f (position C (y,0))) := by
  have c : Continuous (normalComponent C v) :=
    continuous_const.sub ((C.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have cont : Continuous (fun y : H n => normalComponent C v y • f (position C (y,0))) :=
    c.smul ((df.continuous.comp (position_smooth C).continuous).comp
      (continuous_id.prodMk continuous_const))
  apply cont.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((pullback_support C k).image continuous_fst)
  intro y hy
  have outside : (y,0) ∉ tsupport (f ∘ position C) := fun h => hy ⟨(y,0),h,rfl⟩
  have zero := image_eq_zero_of_notMem_tsupport (f := f ∘ position C) outside
  rw [show f (position C (y,0)) = 0 from zero,smul_zero]

lemma tangent (v : E n) (q : H n × ℝ) (df : ContDiff ℝ 1 f) :
    fderiv ℝ f (position C q) v =
      fderiv ℝ (f ∘ position C) q ((C.frame.symm v).1,0) +
      normalComponent C v q.1 • fderiv ℝ (f ∘ position C) q (0,1) := by
  have dp := C.frame.hasFDerivAt.comp q
    ((hasFDerivAt_fst).prodMk ((hasFDerivAt_snd).add
      ((C.smooth.differentiable one_ne_zero q.1).hasFDerivAt.comp q hasFDerivAt_fst)))
  rw [fderiv_comp _ (df.differentiable one_ne_zero _) ((position_smooth C).differentiable one_ne_zero _)]
  change HasFDerivAt (position C) _ q at dp
  rw [dp.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    add_apply,ContinuousLinearEquiv.coe_coe]
  rw [← map_smul,← map_add,← map_smul,← map_add]
  congr 1
  rw [← C.frame.apply_symm_apply v]
  simp [normalComponent]

lemma directional_integrable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    {F : X → ℂ} (d : ContDiff ℝ 1 F) (k : HasCompactSupport F) (u : X) :
    Integrable (fun x => fderiv ℝ F x u) :=
  ((d.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (k.fderiv_apply ℝ u)

-- Each complete tangential slice has compact support.
lemma tangential_zero {F : H n × ℝ → ℂ} (d : ContDiff ℝ 1 F) (k : HasCompactSupport F)
    (u : H n) (t : ℝ) : (∫ y, fderiv ℝ F (y,t) (u,0)) = 0 := by
  let g (y : H n) := F (y,t)
  have dk : HasCompactSupport g := by
    apply HasCompactSupport.intro (k.image continuous_fst)
    intro y hy
    by_contra nz
    exact hy ⟨(y,t),subset_tsupport F nz,rfl⟩
  have dg : ContDiff ℝ 1 g := d.comp (contDiff_id.prodMk contDiff_const)
  have eq (y : H n) : fderiv ℝ F (y,t) (u,0) = fderiv ℝ g y u := by
    have h := (d.differentiable one_ne_zero (y,t)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y))
    exact (congrArg (fun l : H n →L[ℝ] ℂ => l u) h.fderiv).symm
  simp_rw [eq]
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := g) (v := u) (by simp)
    (by simpa using directional_integrable dg dk u)
    (by simpa using dg.continuous.integrable_of_hasCompactSupport dk)
    (fun _ _ => differentiableAt_const 1) (fun x _ => dg.differentiable one_ne_zero x)

-- Integration up to height zero leaves the upper endpoint with sign +.
lemma vertical {F : H n × ℝ → ℂ} (d : ContDiff ℝ 1 F) (k : HasCompactSupport F) (y : H n) :
    (∫ t in Iio (0:ℝ), fderiv ℝ F (y,t) (0,1)) = F (y,0) := by
  let g (t : ℝ) := F (y,t)
  have dk : HasCompactSupport g := by
    apply HasCompactSupport.intro (k.image continuous_snd)
    intro t ht
    by_contra nz
    exact ht ⟨(y,t),subset_tsupport F nz,rfl⟩
  have dg : ContDiff ℝ 1 g := d.comp (contDiff_const.prodMk contDiff_id)
  have eq (t : ℝ) : fderiv ℝ F (y,t) (0,1) = deriv g t := by
    have h := (d.differentiable one_ne_zero (y,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    exact h.deriv.symm
  simp_rw [eq]
  rw [← integral_Iic_eq_integral_Iio, HasCompactSupport.integral_Iic_deriv_eq dg dk]

def lower (n : ℕ) : Set (H n × ℝ) := {q | q.2 < 0}

lemma lower_measurable : MeasurableSet (lower n) :=
  measurableSet_lt measurable_snd measurable_const

lemma tangent_integral {F : H n × ℝ → ℂ} (d : ContDiff ℝ 1 F) (k : HasCompactSupport F)
    (u : H n) : (∫ q in lower n, fderiv ℝ F q (u,0)) = 0 := by
  rw [← integral_indicator lower_measurable,Measure.volume_eq_prod,
    integral_prod_symm _ ((directional_integrable d k _).indicator lower_measurable)]
  have eq (t : ℝ) :
      (∫ y : H n, (lower n).indicator (fun q => fderiv ℝ F q (u,0)) (y,t)) = 0 := by
    by_cases ht : t < 0
    · simpa [indicator,lower,ht] using tangential_zero d k u t
    simp [indicator,lower,ht]
  simp [eq]

lemma compact_weight {F : H n × ℝ → ℂ} (k : HasCompactSupport F)
    (w : H n → ℝ) : HasCompactSupport (fun q => w q.1 • F q) := by
  apply HasCompactSupport.intro (show IsCompact (tsupport F) from k)
  intro q h
  rw [image_eq_zero_of_notMem_tsupport h,smul_zero]

lemma vertical_integral {F : H n × ℝ → ℂ} (d : ContDiff ℝ 1 F) (k : HasCompactSupport F)
    (w : H n → ℝ) (cw : Continuous w) :
    (∫ q in lower n, w q.1 • fderiv ℝ F q (0,1)) = ∫ y, w y • F (y,0) := by
  have c : Continuous (fun q : H n × ℝ => w q.1 • fderiv ℝ F q (0,1)) :=
    (cw.comp continuous_fst).smul ((d.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have j : Integrable (fun q : H n × ℝ => w q.1 • fderiv ℝ F q (0,1)) :=
    c.integrable_of_hasCompactSupport (compact_weight (k.fderiv_apply ℝ (0,1)) w)
  rw [← integral_indicator lower_measurable,Measure.volume_eq_prod,
    integral_prod _ (j.indicator lower_measurable)]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ t, (Iio (0:ℝ)).indicator (fun t => w y • fderiv ℝ F (y,t) (0,1)) t) = _
  rw [integral_indicator measurableSet_Iio,integral_smul,vertical d k]

-- Translation of each vertical slice has unit Jacobian.
lemma chart_integral {g : E n → ℂ} (hg : Integrable g) (cg : Continuous g)
    (kg : HasCompactSupport g) (o : IsOpen U) (fit : fits C U W) (sub : tsupport g ⊆ W) :
    (∫ x in U, g x) = ∫ q in lower n, g (position C q) := by
  have j := C.volume_eq.integrable_comp_of_integrable (hg.indicator o.measurableSet)
  have l : Integrable ((lower n).indicator (g ∘ position C)) := ((cg.comp (position_smooth C).continuous).integrable_of_hasCompactSupport
    (pullback_support C kg)).indicator (lower_measurable (n := n))
  rw [Measure.volume_eq_prod] at j l
  rw [← integral_indicator o.measurableSet, ← C.volume_eq.integral_comp
    C.frame.toHomeomorph.measurableEmbedding, ← integral_indicator lower_measurable,
    Measure.volume_eq_prod,integral_prod (fun x => U.indicator g (C.frame x)) j,
    integral_prod ((lower n).indicator (fun q => g (position C q))) l]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_add_right_eq_self (fun t => U.indicator g (C.frame (y,t))) (C.height y)]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : position C (y,t) ∈ W
  · have e := fit _ h
    simp [flatten,position] at e
    simp [indicator,position,lower,e]
  have zero := image_eq_zero_of_notMem_tsupport (f := g) (fun h' => h (sub h'))
  simp [indicator,show C.frame (y,t+C.height y) = position C (y,t) from rfl,zero]

lemma chart_stokes (o : IsOpen U) (fit : fits C U W) (sub : tsupport f ⊆ W)
    (df : ContDiff ℝ 1 f) (k : HasCompactSupport f) (v : E n) :
    (∫ x in U, fderiv ℝ f x v) = flux C v f := by
  have s : tsupport (fun x => fderiv ℝ f x v) ⊆ W := by
    refine Subset.trans (closure_minimal ?_ (isClosed_tsupport f)) sub
    intro x hx
    by_contra h
    have e := (notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq (𝕜 := ℝ)
    exact hx (by simp [e])
  rw [chart_integral C (directional_integrable df k v)
    ((df.continuous_fderiv one_ne_zero).clm_apply continuous_const) (k.fderiv_apply ℝ v) o fit s]
  have smooth := df.comp (position_smooth C)
  have compact := pullback_support C k
  have cw : Continuous (normalComponent C v) :=
    continuous_const.sub ((C.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have j : Integrable (fun q : H n × ℝ => normalComponent C v q.1 •
      fderiv ℝ (f ∘ position C) q (0,1)) :=
    ((cw.comp continuous_fst).smul ((smooth.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
        (compact_weight (compact.fderiv_apply ℝ (0,1)) _)
  simp_rw [fun q => tangent C v q df]
  rw [integral_add (directional_integrable smooth compact _).integrableOn j.integrableOn,
    tangent_integral smooth compact,zero_add,vertical_integral smooth compact _ cw]
  rfl

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Graph
