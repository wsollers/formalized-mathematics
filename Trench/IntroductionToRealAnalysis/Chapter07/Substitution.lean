import Trench.IntroductionToRealAnalysis.Chapter07.Jordan

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open MeasureTheory hiding Content
open Set Bornology Lebl.BasicAnalysis2.Chapter10
open scoped Classical Topology
variable {ι : Type} [Fintype ι] {s t u : Set (X ι)} {g : X ι → X ι} {f : X ι → ℝ}

def substituted (s : Set (X ι)) (g : X ι → X ι) (f : X ι → ℝ) :=
  OnRegion (g '' s) f ∧ OnRegion s (fun x => f (g x)*|Jac g x|) ∧
    RegionInt (g '' s) f = RegionInt s (fun x => f (g x)*|Jac g x|)

lemma compactRegion (c : IsCompact s) (j : Jordan s) (h : ContinuousOn f s) : OnRegion s f :=
  corollary_7_3_2 j (theorem_10_1_15 c h).2.1 h

theorem theorem_7_3_8 (c : IsCompact s) (j : Jordan s) (h : chart g s)
    (v : ContinuousOn f (g '' s)) : substituted s g f := by
  obtain ⟨b,m⟩ := theorem_7_3_5 c j h
  have r := compactRegion b m v
  obtain ⟨u,o,k,d,i,z⟩ := h
  obtain ⟨_,w,e⟩ := theorem_10_7_2 o k c j d i (fun x hx => z x (k hx)) r
  exact ⟨r,w,e.symm⟩

def definition_7_3_9 [Nonempty ι] (A : Matrix ι ι ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j, |A i j|)

theorem lemma_7_3_11 (a b : X ι) (h : chart g (Icc a b)) :
    OnRegion (Icc a b) (fun x => |Jac g x|) ∧
      Content (g '' Icc a b) ≤ RegionInt (Icc a b) (fun x => |Jac g x|) := by
  have v := theorem_7_3_8 (f := fun _ => 1) isCompact_Icc
    (fromBoundary isCompact_Icc.isBounded (boxNull a b)) h continuousOn_const
  simpa [Content,p123_l28,RegionInt,p125_l03,Chi,p123_l08] using
    And.intro v.2.1 v.2.2.le

def p509_l06 (s : Set (X ι)) (g : X ι → X ι) (f : X ι → ℝ) :=
  RegionInt (g '' s) f - RegionInt s (fun x => f (g x)*|Jac g x|)

theorem lemma_7_3_13 (c : IsCompact s) (j : Jordan s) (h : chart g s)
    (v : ContinuousOn f (g '' s)) (_ : ∀ x ∈ g '' s, 0 ≤ f x) : p509_l06 s g f ≤ 0 :=
  sub_nonpos.mpr (theorem_7_3_8 c j h v).2.2.le

theorem lemma_7_3_14 (c : IsCompact s) (j : Jordan s) (h : chart g s)
    (v : ContinuousOn f (g '' s)) (_ : ∀ x ∈ g '' s, 0 ≤ f x) : 0 ≤ p509_l06 s g f :=
  sub_nonneg.mpr (theorem_7_3_8 c j h v).2.2.ge

lemma smoothBoundaryImage (c : IsCompact s) (j : Jordan s) (k : s ⊆ u)
    (d : ContDiffOn ℝ 1 g u) : volume (g '' frontier s) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((d.differentiableOn one_ne_zero).mono ((frontier_subset_iff_isClosed.mpr c.isClosed).trans k))
    (nullBoundary j)

-- Neither nonsingularity nor injectivity is needed on the seam.
lemma substituteInterior (c : IsCompact s) (j : Jordan s) (o : IsOpen u)
    (k : s ⊆ u) (d : ContDiffOn ℝ 1 g u) (i : InjOn g (interior s))
    (m : Jordan (g '' s)) (v : ContinuousOn f (g '' s)) : substituted s g f := by
  have a := d.continuousOn.mono k
  have r := compactRegion (c.image_of_continuousOn a) m v
  have w := compactRegion c j
    ((v.comp a (mapsTo_image g s)).mul ((jacCont o d).mono k).abs)
  have s₀ := interior_ae_eq_of_null_frontier (nullBoundary j)
  have t₀ : g '' interior s =ᵐ[volume] g '' s := by
    filter_upwards [avoids (smoothBoundaryImage c j k d)] with y hy
    apply propext
    refine ⟨fun h => image_mono interior_subset h,?_⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,Classical.byContradiction fun h => hy ⟨x,⟨subset_closure hx,h⟩,rfl⟩,rfl⟩
  refine ⟨r,w,?_⟩
  change _ = RegionInt s (f ∘ g * fun x => |Jac g x|)
  rw [regionBridge m r,regionBridge j w,← setIntegral_congr_set t₀,← setIntegral_congr_set s₀,
    integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_interior.measurableSet
      (diffOnPart o (interior_subset.trans k) d) i f]
  simp only [smul_eq_mul,mul_comm,Jac,p134_l65,Pi.mul_apply,Function.comp_apply]

theorem theorem_7_3_15 (c : IsCompact s) (j : Jordan s) (o : IsOpen u)
    (_ : IsBounded u) (k : s ⊆ u) (d : ContDiffOn ℝ 1 g u)
    (r : chart g (interior s)) (m : Jordan (g '' s)) (v : ContinuousOn f (g '' s))
    (_ : ∀ a b, a ≤ b → p447_l08 a b → Icc a b ⊆ u → Jordan (g '' Icc a b)) :
    substituted s g f := by
  obtain ⟨_,_,p,_,i,_⟩ := r
  exact substituteInterior c j o k d (i.mono p) m v

theorem exercise_7_3_11 [Nonempty ι] (c : IsCompact s) (j : Jordan s) (k : s ⊆ u)
    (d : ContDiffOn ℝ 1 g u) (i : InjOn g (interior s)) (l : t ⊆ interior s)
    (m : Jordan (g '' s)) (b : Jordan (g '' t)) (v : ContinuousOn f (g '' s)) :
    Small ((g '' t) ∩ (g '' (s \ t))) ∧
    RegionInt (g '' s) f = RegionInt (g '' t) f + RegionInt (g '' (s \ t)) f := by
  have h : g '' t ⊆ g '' s := image_mono (l.trans interior_subset)
  have a : g '' (s \ t) ⊆ g '' s := image_mono sdiff_subset
  have q : (g '' t) ∩ (g '' (s \ t)) ⊆ g '' frontier s := by
    rintro _ ⟨⟨x,hx,rfl⟩,y,⟨hy,n⟩,e⟩
    exact ⟨y,⟨subset_closure hy,fun w => n ((i w (l hx) e).symm ▸ hx)⟩,e⟩
  have z : Small ((g '' t) ∩ (g '' (s \ t))) := by
    have r := (c.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr c.isClosed))
    have y := r.image_of_continuousOn
      (d.continuousOn.mono ((frontier_subset_iff_isClosed.mpr c.isClosed).trans k))
    exact small_iff.mpr ⟨y.isBounded.subset q,
      measure_mono_null (closure_minimal q y.isClosed) (smoothBoundaryImage c j k d)⟩
  have U : g '' t ∪ g '' (s \ t) = g '' s := by
    rw [← image_union,union_sdiff_self,union_eq_right.mpr (l.trans interior_subset)]
  have r := compactRegion (c.image_of_continuousOn (d.continuousOn.mono k)) m v
  have w := exercise_7_1_19 r h ((theorem_7_3_1 (boundedJordan b)).mp b)
  have y := exercise_7_1_19 r (show (g '' s) \ (g '' t) ⊆ g '' s from sdiff_subset)
    ((theorem_7_3_1 ((boundedJordan m).subset sdiff_subset)).mp (exercise_7_3_4_b m b))
  have e : (g '' s) \ (g '' t) = (g '' (s \ t)) \ ((g '' t) ∩ (g '' (s \ t))) := by
    conv_lhs => rw [← U]
    ext; simp <;> tauto
  rw [e] at y
  have q' := exercise_7_1_19 r (inter_subset_left.trans h)
    ((theorem_7_3_1 (z.data.1)).mp (exercise_7_3_2.mp z).1)
  have R := theorem_7_1_30 y q' disjoint_sdiff_left
  rw [sdiff_union_of_subset inter_subset_right] at R
  exact ⟨z,by simpa only [U] using (corollary_7_1_31 w R.1 z).2⟩

abbrev RegularChangeOfVariables := @theorem_7_3_8 -- 506:26-40
abbrev LargestAbsoluteRowSum := @definition_7_3_9 -- 506:41-54
abbrev CubeJacobianMajorant := @lemma_7_3_11 -- 507:69-508:36
abbrev SubstitutionDiscrepancy := @p509_l06 -- 509:6-11
abbrev NonpositiveDiscrepancy := @lemma_7_3_13 -- 509:3-511:25
abbrev NonnegativeDiscrepancy := @lemma_7_3_14 -- 511:26-512:26
abbrev SubstitutionAcrossNullBoundary := @theorem_7_3_15 -- 513:30-515:21
abbrev BoundaryCollisionSplit := @exercise_7_3_11 -- 525:45-58
end Trench.IntroductionToRealAnalysis.Chapter07
