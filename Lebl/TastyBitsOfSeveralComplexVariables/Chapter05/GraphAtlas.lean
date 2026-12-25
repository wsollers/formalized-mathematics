import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.GraphPatch

/-!
# Outward boundary integration and Stokes

For Theorem 5.1.1 a smooth boundary is given locally as a subgraph in
volume-preserving real coordinates. C¹ suffices. A smooth function on
the closure is represented on an open neighborhood V of the closure.

The atlas is constructed by compactness and a smooth partition of unity.
No chart or partition is part of the hypothesis of the theorem. Each
directional integral is a sum of the graph integrals of the corresponding
contraction of the volume form. On a patch entirely inside U, there is
no boundary contribution.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Filter Metric Function
open scoped ContDiff Real Topology Manifold
open Graph

variable {n : ℕ} {U V W : Set (E n)} {x : E n} {f : E n → ℂ}

def GraphBoundary (U : Set (E n)) :=
  ∀ x ∈ frontier U, ∃ e : (H n × ℝ) ≃L[ℝ] E n, MeasurePreserving e ∧
    ∃ φ : H n → ℝ, ContDiffAt ℝ 1 φ (e.symm x).1 ∧
      ∀ᶠ z in 𝓝 x, z ∈ U ↔ (e.symm z).2 < φ (e.symm z).1

namespace Graph

-- Preserve the height near the point while making the shear global.
lemma global_height {φ : H n → ℝ} {y : H n} (d : ContDiffAt ℝ 1 φ y) :
    ∃ ψ, ContDiff ℝ 1 ψ ∧ ψ =ᶠ[𝓝 y] φ := by
  obtain ⟨r,p,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (d.eventually (by simp))
  let b : ContDiffBump y := ⟨r/2,r,half_pos p,half_lt_self p⟩
  refine ⟨fun w => b w * φ w,contDiff_iff_contDiffAt.mpr (fun w => ?_),?_⟩
  · by_cases h : w ∈ tsupport b
    · rw [b.tsupport_eq] at h
      exact b.contDiff.contDiffAt.mul (sub h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with a ha
    simp [ha]
  filter_upwards [closedBall_mem_nhds y b.rIn_pos] with w hw
  simp [b.one_of_mem_closedBall hw]

-- The interior patches are indexed by none.
def valid (U W : Set (E n)) : Option (Chart n) → Prop
  | none => W ⊆ U
  | some C => fits C U W

lemma local_chart (o : IsOpen U) (boundary : GraphBoundary U) (hx : x ∈ closure U)
    (v : IsOpen V) (sub : closure U ⊆ V) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ Bornology.IsBounded W ∧ W ⊆ V ∧
      ∃ C : Option (Chart n), valid U W C := by
  by_cases h : x ∈ U
  · exact ⟨U ∩ V ∩ ball x 1,(o.inter v).inter isOpen_ball,⟨⟨h,sub hx⟩,mem_ball_self one_pos⟩,
      isBounded_ball.subset inter_subset_right,fun _ hw => hw.1.2,none,fun _ hw => hw.1.1⟩
  obtain ⟨e,m,φ,d,region⟩ := boundary x ⟨hx,fun inside => h (interior_subset inside)⟩
  obtain ⟨ψ,c,eq⟩ := global_height d
  let C : Chart n := ⟨e,m,ψ,c⟩
  have a : ∀ᶠ w in 𝓝 x, w ∈ U ↔ (flatten C w).2 < 0 := by
    filter_upwards [region,(continuous_fst.comp e.symm.continuous).continuousAt.eventually eq]
      with w hw ew
    change w ∈ U ↔ (e.symm w).2 - ψ (e.symm w).1 < 0
    rw [sub_neg]
    exact hw.trans (Iff.of_eq (congrArg ((e.symm w).2 < ·) ew.symm))
  obtain ⟨r,p,small⟩ := Metric.mem_nhds_iff.mp (inter_mem a (v.mem_nhds (sub hx)))
  exact ⟨ball x r,isOpen_ball,mem_ball_self p,isBounded_ball,fun _ hw => (small hw).2,
    some C,fun _ hw => (small hw).1⟩

structure Atlas (U V : Set (E n)) where
  Index : Type
  finite : Fintype Index
  patch : Index → Set (E n)
  chart : Index → Option (Chart n)
  weight : Index → E n → ℝ
  opened : ∀ i, IsOpen (patch i)
  bounded : ∀ i, Bornology.IsBounded (patch i)
  inside : ∀ i, patch i ⊆ V
  fits_patch : ∀ i, valid U (patch i) (chart i)
  smooth : ∀ i, ContDiff ℝ 1 (weight i)
  subordinate : ∀ i, tsupport (weight i) ⊆ patch i
  total : ∀ x ∈ closure U, ∑ i, weight i x = 1

attribute [instance] Atlas.finite

lemma atlas_exists (o : IsOpen U) (b : Bornology.IsBounded U) (boundary : GraphBoundary U)
    (v : IsOpen V) (sub : closure U ⊆ V) : Nonempty (Atlas U V) := by
  classical
  choose W openW localW bounded inside C fitsW using fun x : closure U =>
    local_chart o boundary x.property v sub
  obtain ⟨t,cover⟩ := b.isCompact_closure.elim_finite_subcover W openW (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,localW _⟩)
  have cover' : closure U ⊆ ⋃ i : ↥t, W i := by
    intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨hi,w⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,w⟩
  obtain ⟨ρ,s⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E n)
    isClosed_closure (fun i : ↥t => W i) (fun i => openW i) cover'
  refine ⟨⟨↥t,inferInstance,fun i => W i,fun i => C i,fun i => ρ i,
    fun i => openW i,fun i => bounded i,fun i => inside i, fun i => fitsW i,
    fun i => ?_, s,fun x hx => ?_⟩⟩
  · exact (ρ i).contMDiff.contDiff.of_le (by simp)
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx

def contribution (v : E n) (g : E n → ℂ) : Option (Chart n) → ℂ
  | none => 0
  | some C => flux C v g

lemma patch_stokes (o : IsOpen U) {D : Option (Chart n)} (fit : valid U W D)
    (sub : tsupport f ⊆ W) (df : ContDiff ℝ 1 f) (k : HasCompactSupport f) (v : E n) :
    (∫ x in U, fderiv ℝ f x v) = contribution v f D := by
  cases D with
  | some C => exact chart_stokes C o fit sub df k v
  | none =>
    have zero (x) (hx : x ∉ U) : fderiv ℝ f x v = 0 := by
      have outside : x ∉ tsupport f := fun h => hx (fit (sub h))
      rw [(notMem_tsupport_iff_eventuallyEq.mp outside).fderiv_eq]
      simp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero]
    simpa [contribution] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ => (1 : ℂ)) (g := f) (v := v) (by simp)
      (by simpa using directional_integrable df k v)
      (by simpa using df.continuous.integrable_of_hasCompactSupport k)
      (fun _ _ => differentiableAt_const 1) (fun x _ => df.differentiable one_ne_zero x)

def integral (A : Atlas U V) (v : E n) (f : E n → ℂ) : ℂ :=
  ∑ i, contribution v (fun x => A.weight i x • f x) (A.chart i)

lemma stokes (A : Atlas U V) (o : IsOpen U) (df : ∀ x ∈ V, ContDiffAt ℝ 1 f x)
    (v : E n) : (∫ x in U, fderiv ℝ f x v) = integral A v f := by
  let g (i : A.Index) (x : E n) := A.weight i x • f x
  have sub (i) : tsupport (g i) ⊆ A.patch i := by
    apply Subset.trans _ (A.subordinate i)
    exact closure_mono fun x hx e => hx (by simp [g,show A.weight i x = 0 from e])
  have k (i) : HasCompactSupport (g i) :=
    HasCompactSupport.of_support_subset_isCompact (A.bounded i).isCompact_closure
      (fun _ hx => subset_closure (sub i (subset_tsupport _ hx)))
  have smooth (i) : ContDiff ℝ 1 (g i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x ∈ tsupport (g i)
    · exact (A.smooth i).contDiffAt.smul (df x (A.inside i (sub i h)))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)
  have eq (x) (hx : x ∈ U) : fderiv ℝ f x v = ∑ i, fderiv ℝ (g i) x v := by
    have sum : f =ᶠ[𝓝 x] ∑ i, g i := by
      filter_upwards [o.mem_nhds hx] with y hy
      simp only [Finset.sum_apply,g,← Finset.sum_smul,A.total y (subset_closure hy),one_smul]
    rw [sum.fderiv_eq,fderiv_sum (fun i _ => (smooth i).differentiable one_ne_zero x),
      sum_apply]
  rw [setIntegral_congr_fun o.measurableSet eq,integral_finsetSum _
    (fun i _ => (directional_integrable (smooth i) (k i) v).integrableOn)]
  exact Finset.sum_congr rfl fun i _ =>
    patch_stokes o (A.fits_patch i) (sub i) (smooth i) (k i) v

-- Moving inwards from height zero puts the graph in the frontier
-- wherever the weight can be nonzero.
lemma trace (A : Atlas U V) {g : E n → ℂ} (_o : IsOpen U) (v : E n)
    (eq : EqOn f g (frontier U)) : integral A v f = integral A v g := by
  apply Finset.sum_congr rfl
  intro i _
  have fit := A.fits_patch i
  cases e : A.chart i with
  | none => rfl
  | some C =>
    rw [e] at fit
    unfold contribution flux
    apply integral_congr_ae
    filter_upwards with y
    let x := position C (y,0)
    by_cases m : x ∈ A.patch i
    · have onBoundary : x ∈ frontier U := by
        have outside : x ∉ U := fun h => by
          have lt := (fit x m).mp h
          simp [flatten,x,position] at lt
        refine ⟨?_,fun h => outside (interior_subset h)⟩
        have c : Continuous (fun t : ℝ => position C (y,t)) :=
          (position_smooth C).continuous.comp (continuous_const.prodMk continuous_id)
        have lim : Tendsto (fun t : ℝ => position C (y,t)) (𝓝[<] 0) (𝓝 x) :=
          c.continuousWithinAt
        exact mem_closure_of_tendsto lim (by
          filter_upwards [lim.eventually (A.opened i |>.mem_nhds m), self_mem_nhdsWithin]
            with t ht neg
          exact (fit _ ht).mpr (by simpa [flatten,position] using (show t < 0 from neg)))
      rw [eq (show position C (y,0) ∈ frontier U from onBoundary)]
    have zero := image_eq_zero_of_notMem_tsupport (f := A.weight i)
      (fun h => m (A.subordinate i h))
    simp [show A.weight i (position C (y,0)) = 0 from zero]

-- Contract with (∂/∂xᵢ + i∂/∂yᵢ)/2, dual to dζ̄ᵢ.
def barredIntegral (A : Atlas U V) (i : Fin n) (f : E n → ℂ) :=
  (integral A (EuclideanSpace.single i 1) f + I * integral A (EuclideanSpace.single i I) f) / 2

lemma barred_stokes (A : Atlas U V) (o : IsOpen U) (b : Bornology.IsBounded U)
    (s : closure U ⊆ V) (df : ∀ x ∈ V, ContDiffAt ℝ 1 f x) (i : Fin n) :
    (∫ x in U, db i f x) = barredIntegral A i f := by
  have smooth : ContinuousOn (fderiv ℝ f) (closure U) := fun x hx =>
    ((df x (s hx)).continuousAt_fderiv (by simp)).continuousWithinAt
  have j (v : E n) : IntegrableOn (fun x => fderiv ℝ f x v) U :=
    ((smooth.clm_apply continuousOn_const).integrableOn_compact b.isCompact_closure).mono_set
      subset_closure
  unfold barredIntegral db Chapter04.barred
  rw [integral_div,integral_add (j _) ((j _).const_mul I),integral_const_mul,
    stokes A o df,stokes A o df]

lemma barred_trace (A : Atlas U V) {g : E n → ℂ} (o : IsOpen U) (i : Fin n)
    (eq : EqOn f g (frontier U)) : barredIntegral A i f = barredIntegral A i g := by
  unfold barredIntegral
  rw [trace A o _ eq, trace A o _ eq]

end Graph

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
