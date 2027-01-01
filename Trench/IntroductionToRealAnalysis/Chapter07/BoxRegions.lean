import Trench.IntroductionToRealAnalysis.Chapter02.RealFunctions
import Trench.IntroductionToRealAnalysis.Chapter07.BoxCriterion
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Prod

/-! Jordan regions, integrals over them, and change of variables.

A bounded set has an integrable characteristic function exactly when its boundary is null, and a
function is integrable over such a region exactly when it is bounded and almost everywhere
continuous along it. A continuously differentiable map with invertible differential preserves both
conditions, and the values transform by the Jacobian formula for Lebesgue integrals. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07.Boxes
open MeasureTheory Set Filter Function Bornology
open scoped Topology ENNReal Classical

variable {ι : Type} [Fintype ι] {s t u : Set (X ι)} {f : X ι → ℝ} {g : X ι → X ι} {x a b : X ι}

def Chi (s : Set (X ι)) := s.indicator fun _ => (1:ℝ)
def Jordan (s : Set (X ι)) := ∃ a b, s ⊆ Icc a b ∧ Riemann (Icc a b) (Chi s)
def Content (s : Set (X ι)) := Whole (Chi s)
def OnRegion (s : Set (X ι)) (f : X ι → ℝ) := ∃ a b, s ⊆ Icc a b ∧ Riemann (Icc a b) (s.indicator f)
def RegionInt (s : Set (X ι)) (f : X ι → ℝ) := Whole (s.indicator f)

omit [Fintype ι] in
theorem supportBox (k : s ⊆ Icc a b) (f : X ι → ℝ) : tsupport (s.indicator f) ⊆ Icc a b :=
  closure_minimal (support_indicator_subset.trans k) isClosed_Icc

omit [Fintype ι] in
theorem outside (z : x ∉ closure s) (f : X ι → ℝ) : ContinuousAt (s.indicator f) x :=
  (continuousAt_const (y := (0:ℝ))).congr (by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds z] with y h
    exact (indicator_of_notMem (fun i => h (subset_closure i)) f).symm)

omit [Fintype ι] in
theorem inside (z : x ∈ interior s) : ContinuousAt (s.indicator f) x ↔ ContinuousAt f x :=
  continuousAt_congr (by
    filter_upwards [mem_interior_iff_mem_nhds.mp z] with y h
    exact indicator_of_mem h f)

theorem OnRegion.limited (h : OnRegion s f) : Limited s f := by
  obtain ⟨a,b,k,r⟩ := h
  obtain ⟨M,p,w⟩ := r.2.1
  exact ⟨M,p,fun x i => by simpa [i] using w x (k i)⟩

omit [Fintype ι] in
theorem Limited.extend (h : Limited s f) (t : Set (X ι)) : Limited t (s.indicator f) := by
  obtain ⟨M,p,w⟩ := h
  refine ⟨M,p,fun x _ => ?_⟩
  by_cases i : x ∈ s
  · simpa [i] using w x i
  · simpa [i] using p

theorem globally (h : OnRegion s f) : ∀ᵐ x, ContinuousAt (s.indicator f) x := by
  obtain ⟨a,b,k,r⟩ := h
  filter_upwards [localized r (boxNull a b)] with x i
  by_cases j : x ∈ Icc a b
  · exact i j
  · exact outside (fun l => j (closure_minimal k isClosed_Icc l)) f

theorem regionBox (h : OnRegion s f) (k : s ⊆ Icc a b) :
    Riemann (Icc a b) (s.indicator f) ∧ RegionInt s f = RInt (Icc a b) (s.indicator f) := by
  have r : Riemann (Icc a b) (s.indicator f) :=
    ofRegular isCompact_Icc (h.limited.extend _) ((globally h).mono fun _ i _ => i.continuousWithinAt)
  exact ⟨r,wholeValue r (supportBox k f)⟩

theorem jordanBox (h : Jordan s) (k : s ⊆ Icc a b) :
    Riemann (Icc a b) (Chi s) ∧ Content s = RInt (Icc a b) (Chi s) := regionBox h k

theorem boundedJordan (h : Jordan s) : IsBounded s := by
  obtain ⟨a,b,k,_⟩ := h; exact isCompact_Icc.isBounded.subset k

theorem nullBoundary (h : Jordan s) : volume (frontier s) = 0 := by
  refine measure_mono_null (fun x i => ?_) (globally h)
  intro c
  change ContinuousAt (Chi s) x at c
  by_cases j : x ∈ s
  · refine i.2 (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [c.eventually (lt_mem_nhds (show (1/2:ℝ) < Chi s x by simp [Chi,j]; norm_num))] with y k
    by_contra l
    norm_num [Chi,l] at k
  · refine (mem_closure_iff_frequently.mp i.1) ?_
    filter_upwards [c.eventually (gt_mem_nhds (show Chi s x < (1/2:ℝ) by simp [Chi,j]))] with y k l
    norm_num [Chi,l] at k

theorem fromBoundary (h : IsBounded s) (z : volume (frontier s) = 0) : Jordan s := by
  obtain ⟨a,b,k⟩ := enclose h
  have L : Limited s fun _ => (1:ℝ) := ⟨1,zero_le_one,fun _ _ => by simp⟩
  refine ⟨a,b,k,ofRegular isCompact_Icc (L.extend _) ((avoids z).mono fun x i _ => ContinuousAt.continuousWithinAt ?_)⟩
  by_cases j : x ∈ closure s
  · exact (inside (by_contra fun l => i ⟨j,l⟩)).mpr continuousAt_const
  · exact outside j _

theorem jordanIff (h : IsBounded s) : Jordan s ↔ volume (frontier s) = 0 :=
  ⟨nullBoundary,fromBoundary h⟩

theorem frontierDiff {α : Type*} [TopologicalSpace α] (s t : Set α) :
    frontier (s \ t) ⊆ frontier s ∪ frontier t := by
  have := frontier_inter_subset s tᶜ
  rw [frontier_compl,← sdiff_eq] at this
  exact this.trans (union_subset_union inter_subset_left inter_subset_right)

theorem minusNull (h : Jordan s) (z : volume (frontier t) = 0) : Jordan (s \ t) :=
  fromBoundary ((boundedJordan h).subset sdiff_subset)
    (measure_mono_null (frontierDiff s t) (measure_union_null (nullBoundary h) z))

theorem joinJordan (h : Jordan s) (k : Jordan t) : Jordan (s ∪ t) :=
  fromBoundary ((boundedJordan h).union (boundedJordan k))
    (measure_mono_null ((frontier_union_subset s t).trans
      (union_subset_union inter_subset_left inter_subset_right))
      (measure_union_null (nullBoundary h) (nullBoundary k)))

theorem jordanAlgebra (h : Jordan s) (k : Jordan t) :
    Jordan (closure s) ∧ Jordan (interior s) ∧ Jordan (s ∪ t) ∧ Jordan (s ∩ t) ∧ Jordan (s \ t) :=
  ⟨fromBoundary (boundedJordan h).closure (measure_mono_null frontier_closure_subset (nullBoundary h)),
    fromBoundary ((boundedJordan h).subset interior_subset)
      (measure_mono_null frontier_interior_subset (nullBoundary h)),
    joinJordan h k,
    fromBoundary ((boundedJordan h).subset inter_subset_left)
      (measure_mono_null ((frontier_inter_subset s t).trans
        (union_subset_union inter_subset_left inter_subset_right))
        (measure_union_null (nullBoundary h) (nullBoundary k))),
    minusNull h (nullBoundary k)⟩

theorem Jordan.nullMeasurable (h : Jordan s) : NullMeasurableSet s volume :=
  nullMeasurableSet_of_null_frontier (nullBoundary h)

theorem regionBridge (j : Jordan s) (r : OnRegion s f) : RegionInt s f = ∫ x in s, f x := by
  obtain ⟨a,b,k⟩ := enclose (boundedJordan j)
  obtain ⟨q,e⟩ := regionBox r k
  rw [e,bridge q,setIntegral_eq_integral_of_forall_compl_eq_zero fun x h =>
    indicator_of_notMem (fun i => h (k i)) f,integral_indicator₀ j.nullMeasurable]

theorem contentVolume (h : Jordan s) : Content s = volume.real s := by
  have := regionBridge (f := fun _ => 1) h h
  rw [setIntegral_const,smul_eq_mul,mul_one] at this
  exact this

theorem regionChar (j : Jordan s) : OnRegion s f ↔ Limited s f ∧ Regular s f := by
  constructor
  · exact fun h => ⟨h.limited,(globally h).mono fun x c i => c.continuousWithinAt.congr
      (fun y k => (indicator_of_mem k f).symm) (indicator_of_mem i f).symm⟩
  · rintro ⟨h,r⟩
    obtain ⟨a,b,k⟩ := enclose (boundedJordan j)
    refine ⟨a,b,k,ofRegular isCompact_Icc (h.extend _) ?_⟩
    filter_upwards [r,avoids (nullBoundary j)] with x p q _
    refine ContinuousAt.continuousWithinAt ?_
    by_cases i : x ∈ closure s
    · have l : x ∈ interior s := by_contra fun l => q ⟨i,l⟩
      exact (inside l).mpr ((p (interior_subset l)).continuousAt (mem_interior_iff_mem_nhds.mp l))
    · exact outside i f

theorem regionInBox (j : Jordan s) (k : s ⊆ Icc a b) (r : Riemann (Icc a b) f) :
    OnRegion s f ∧ RegionInt s f = RInt (Icc a b) (fun x => f x*Chi s x) := by
  have e : s.indicator f = fun x => f x*Chi s x := by
    ext x; by_cases h : x ∈ s <;> simp [Chi,h]
  have o : OnRegion s f := ⟨a,b,k,by rw [e]; exact r.mul (jordanBox j k).1⟩
  exact ⟨o,by rw [(regionBox o k).2,e]⟩

theorem continuousRegion (j : Jordan s) (b : Limited s f) (c : ContinuousOn f s) : OnRegion s f :=
  (regionChar j).mpr ⟨b,.of_forall c⟩

theorem convexJordan (b : IsBounded s) (c : Convex ℝ s) : Jordan s :=
  fromBoundary b (c.addHaar_frontier volume)

/-! ### Change of variables -/

def Jac (g : X ι → X ι) (x : X ι) := (fderiv ℝ g x).det

theorem diffOnPart (o : IsOpen u) (k : s ⊆ u) (d : ContDiffOn ℝ 1 g u) :
    ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x := fun _ i =>
  ((d.contDiffAt (o.mem_nhds (k i))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt

theorem jacCont (o : IsOpen u) (d : ContDiffOn ℝ 1 g u) : ContinuousOn (Jac g) u :=
  ContinuousLinearMap.continuous_det.comp_continuousOn (d.continuousOn_fderiv_of_isOpen o le_rfl)

theorem derivativeEquiv (z : Jac g x ≠ 0) :
    ∃ A : X ι ≃L[ℝ] X ι, A.toContinuousLinearMap = fderiv ℝ g x :=
  ⟨(fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero z,by ext; rfl⟩

theorem ballImage {x : X ι} {r M : ℝ} (d : 0 ≤ r) (k : ∀ y ∈ Metric.closedBall x r, DifferentiableAt ℝ g y)
    (b : ∀ y ∈ Metric.closedBall x r, ‖fderiv ℝ g y‖ ≤ M) :
    g '' Metric.closedBall x r ⊆ Metric.closedBall (g x) (M*r) := by
  rintro _ ⟨y,h,rfl⟩
  have i := Metric.mem_closedBall_self (x := x) d
  rw [Metric.mem_closedBall,dist_eq_norm]
  refine ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le k b i h).trans ?_
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left h ((norm_nonneg _).trans (b x i))

theorem imageJordan (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (j : Jordan s)
    (d : ContDiffOn ℝ 1 g u) (z : ∀ x ∈ s, Jac g x ≠ 0) :
    IsBounded (g '' s) ∧ Jordan (g '' s) := by
  have C : IsCompact (g '' s) := c.image_of_continuousOn (d.continuousOn.mono k)
  refine ⟨C.isBounded,fromBoundary C.isBounded (measure_mono_null (t := g '' frontier s) ?_ ?_)⟩
  · rw [C.isClosed.frontier_eq,c.isClosed.frontier_eq]
    rintro _ ⟨⟨x,i,rfl⟩,n⟩
    refine ⟨x,⟨i,fun l => n ?_⟩,rfl⟩
    obtain ⟨A,e⟩ := derivativeEquiv (z x i)
    have S : HasStrictFDerivAt g (A : X ι →L[ℝ] X ι) x := by
      rw [e]; exact (d.contDiffAt (o.mem_nhds (k i))).hasStrictFDerivAt one_ne_zero
    rw [mem_interior_iff_mem_nhds,← S.map_nhds_eq_of_equiv]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp l)
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (nullBoundary j)
    exact (d.differentiableOn one_ne_zero).mono (c.isClosed.frontier_subset.trans k)

theorem linearImage (A : X ι →ₗ[ℝ] X ι) (b : IsBounded s) (h : Convex ℝ s) :
    Jordan (A '' s) ∧ Content (A '' s) = |A.det| * Content s := by
  have J : Jordan (A '' s) := convexJordan
    (A.toContinuousLinearMap.lipschitz.isBounded_image b) (h.linear_image A)
  refine ⟨J,?_⟩
  rw [contentVolume J,contentVolume (convexJordan b h),measureReal_def,measureReal_def,
    Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]

/-- An injective map with nonzero Jacobian pulls null sets back to null sets. -/
theorem pullNull (m : MeasurableSet s) (D : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ g x) s x)
    (i : InjOn g s) (z : ∀ x ∈ s, Jac g x ≠ 0) (n : volume t = 0) : volume (s ∩ g ⁻¹' t) = 0 := by
  let T := toMeasurable volume t
  have N : volume T = 0 := by rw [measure_toMeasurable,n]
  let K := s ∩ g ⁻¹' T
  have M : MeasurableSet K := by
    have c : ContinuousOn g s := fun x h => (D x h).continuousWithinAt
    have := m.subtype_image ((continuousOn_iff_continuous_restrict.mp c).measurable
      (measurableSet_toMeasurable volume t))
    convert this using 1
    ext x; simp [K,T,and_comm]
  have E := lintegral_abs_det_fderiv_eq_addHaar_image volume M
    (fun x h => (D x h.1).mono inter_subset_left) (i.mono inter_subset_left)
  rw [measure_mono_null (image_subset_iff.mpr inter_subset_right) N] at E
  refine measure_mono_null (inter_subset_inter_right s (preimage_mono (subset_toMeasurable volume t))) ?_
  have Q : Measurable fun x => ENNReal.ofReal |(fderiv ℝ g x).det| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ g)))
  rw [lintegral_eq_zero_iff Q,EventuallyEq,ae_restrict_iff' M] at E
  refine measure_mono_null (fun x h => ?_) (ae_iff.mp E)
  refine mem_setOf.mpr fun l => z x h.1 ?_
  exact abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp (l h))

theorem changeVariables (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (j : Jordan s)
    (d : ContDiffOn ℝ 1 g u) (i : InjOn g u) (z : ∀ x ∈ s, Jac g x ≠ 0) (r : OnRegion (g '' s) f) :
    OnRegion s (f ∘ g) ∧ OnRegion s (fun x => f (g x)*|Jac g x|) ∧
    RegionInt s (fun x => f (g x)*|Jac g x|) = RegionInt (g '' s) f := by
  have D := diffOnPart o k d
  have G : ContinuousOn g s := d.continuousOn.mono k
  have J := (imageJordan o k c j d z).2
  obtain ⟨⟨M,p,w⟩,q⟩ := (regionChar J).mp r
  have R : Regular s (f ∘ g) := by
    have n := pullNull c.measurableSet D (i.mono k) z (ae_iff.mp q)
    filter_upwards [avoids n] with x v h
    have := not_not.mp fun l => v ⟨h,l⟩
    exact (this (mem_image_of_mem g h)).comp (G x h) (mapsTo_image g s)
  have A : OnRegion s (f ∘ g) := (regionChar j).mpr
    ⟨⟨M,p,fun _ h => w _ (mem_image_of_mem g h)⟩,R⟩
  have C : ContinuousOn (fun x => |Jac g x|) s := ((jacCont o d).mono k).abs
  obtain ⟨N,v⟩ := c.exists_bound_of_continuousOn C
  have B : OnRegion s fun x => f (g x)*|Jac g x| := by
    refine (regionChar j).mpr ⟨⟨M*max N 0,mul_nonneg p (le_max_right _ _),fun x h => ?_⟩,
      R.mono fun x l h => (l h).mul (C x h)⟩
    rw [abs_mul]
    exact mul_le_mul (w _ (mem_image_of_mem g h)) ((v x h).trans (le_max_left _ _)) (abs_nonneg _) p
  refine ⟨A,B,?_⟩
  rw [regionBridge j B,regionBridge J r,
    integral_image_eq_integral_abs_det_fderiv_smul volume c.measurableSet D (i.mono k)]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

/-! ### Cubes and thin sets -/

abbrev cube (ι : Type) := Icc (0 : X ι) 1

theorem cubeVolume : volume (cube ι) = 1 := by
  rw [cube,Real.volume_Icc_pi]; simp

theorem ratWall (i : ι) : volume {x : X ι | x i ∈ Chapter02.RealFunctions.rationals} = 0 := by
  have h : ∀ᵐ x : X ι, ∀ q : ℚ, x i ≠ q := ae_all_iff.mpr fun q =>
    Measure.ae_eval_ne (α := fun _ : ι => ℝ) (fun _ => volume) i q
  refine measure_mono_null (fun x h => ?_) h
  obtain ⟨q,e⟩ := h
  exact not_forall.mpr ⟨q,not_not.mpr e.symm⟩

abbrev Plane := X (Fin 2)

theorem graphNull (f : ℝ → ℝ) (c : Continuous f) : volume {x : Plane | x 1 = f (x 0)} = 0 := by
  have m : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1} :=
    (isClosed_eq continuous_snd (c.comp continuous_fst)).measurableSet
  have e := (volume_preserving_finTwoArrow ℝ).measure_preimage m.nullMeasurableSet
  have z : volume {p : ℝ × ℝ | p.2 = f p.1} = 0 :=
    (Measure.measure_prod_null m).mpr (.of_forall fun x => by
      change volume {y | y = f x} = 0
      rw [setOf_eq_eq_singleton,Real.volume_singleton])
  exact e.trans z

end Trench.IntroductionToRealAnalysis.Chapter07.Boxes
