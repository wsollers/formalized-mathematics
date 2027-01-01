import Laures.ABasicCourseInTopology.Chapter09.BundleOperations
import Laures.ABasicCourseInTopology.Chapter09.TautologicalBundle

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Module Submodule Set Topology InnerProductSpace
open scoped InnerProductSpace Classical Matrix

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {n k : ℕ}

section Isomorphisms
variable {V W U : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [TopologicalSpace (Σ b, V b)] [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)]
  [TopologicalSpace (Σ b, W b)] [∀ b, AddCommGroup (U b)] [∀ b, Module ℝ (U b)]
  [TopologicalSpace (Σ b, U b)]

def BundlesIsomorphic (V W : B → Type*) [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [TopologicalSpace (Σ b, V b)] [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)]
    [TopologicalSpace (Σ b, W b)] : Prop :=
  ∃ e : (b : B) → V b ≃ₗ[ℝ] W b,
    Continuous (fun point : Σ b, V b => (⟨point.1,e point.1 point.2⟩ : Σ b, W b)) ∧
    Continuous (fun point : Σ b, W b => (⟨point.1,(e point.1).symm point.2⟩ : Σ b, V b))

omit [TopologicalSpace B] in
lemma BundlesIsomorphic.refl : BundlesIsomorphic V V :=
  ⟨fun _ => LinearEquiv.refl ℝ _,continuous_id,continuous_id⟩

omit [TopologicalSpace B] in
lemma BundlesIsomorphic.symm (same : BundlesIsomorphic V W) : BundlesIsomorphic W V := by
  obtain ⟨e,forward,backward⟩ := same
  exact ⟨fun b => (e b).symm,backward,forward⟩

omit [TopologicalSpace B] in
lemma BundlesIsomorphic.trans (first : BundlesIsomorphic V W) (second : BundlesIsomorphic W U) :
    BundlesIsomorphic V U := by
  obtain ⟨e,forward,backward⟩ := first
  obtain ⟨d,ahead,behind⟩ := second
  exact ⟨fun b => (e b).trans (d b),ahead.comp forward,backward.comp behind⟩

-- In local frames a fiberwise isomorphism is an invertible matrix, whose inverse is continuous.
lemma inverseContinuous (source : FixedRankVectorBundle V ℝ k) (target : FixedRankVectorBundle W ℝ k)
    (e : (b : B) → V b ≃ₗ[ℝ] W b)
    (forward : Continuous (fun point : Σ b, V b => (⟨point.1,e point.1 point.2⟩ : Σ b, W b))) :
    Continuous (fun point : Σ b, W b => (⟨point.1,(e point.1).symm point.2⟩ : Σ b, V b)) := by
  rw [continuous_iff_continuousAt]
  intro center
  obtain ⟨p,inP⟩ := frameCover source center.1
  obtain ⟨q,inQ⟩ := frameCover target center.1
  let region : Set (Σ b, W b) := Sigma.fst ⁻¹' (p.region ∩ q.region)
  have near : region ∈ 𝓝 center := ((p.isOpen.inter q.isOpen).preimage target.1).mem_nhds ⟨inP,inQ⟩
  refine ContinuousOn.continuousAt ?_ near
  rw [continuousOn_iff_continuous_restrict]
  let below (point : ↥region) : B := point.val.1
  have continuousBelow : Continuous below := target.1.comp continuous_subtype_val
  let moved : FrameField W ℝ k := fun b => (p.frame b).map (e b)
  have columns : Continuous fun point : ↥region => (q.frame (below point)).toMatrix (moved (below point)) := by
    apply continuous_matrix
    intro row column
    have sections : Continuous fun point : ↥region =>
        writeFrame V p.frame (below point,Pi.single column (1:ℝ)) :=
      p.chart.2.comp_continuous (continuousBelow.prodMk continuous_const) fun point => point.property.1
    refine ((continuous_apply row).comp (q.chart.1.comp_continuous (forward.comp sections)
      fun point => point.property.2)).congr fun point => ?_
    have picked : (p.frame (below point)).equivFun.symm (Pi.single column (1:ℝ)) =
        p.frame (below point) column := by simp [Basis.equivFun_symm_apply]
    change (q.frame (below point)).equivFun (e (below point)
      ((p.frame (below point)).equivFun.symm (Pi.single column (1:ℝ)))) row = _
    rw [picked,Basis.equivFun_apply]
    rfl
  have coordinates := (reverseColumns W below q.frame moved columns).matrix_mulVec
    (q.chart.1.comp_continuous continuous_subtype_val fun point : ↥region => point.property.2)
  refine (p.chart.2.comp_continuous (continuousBelow.prodMk coordinates)
    fun point => point.property.1).congr fun point => ?_
  have read : (moved (below point)).toMatrix (q.frame (below point)) *ᵥ
      readFrame W q.frame point.val = (moved (below point)).equivFun point.val.2 :=
    Basis.toMatrix_mulVec_repr _ _ _
  refine (congrArg (fun values => writeFrame V p.frame (below point,values)) read).trans ?_
  change (⟨below point,(p.frame (below point)).equivFun.symm
    ((p.frame (below point)).equivFun ((e (below point)).symm point.val.2))⟩ : Σ b, V b) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma isomorphicOfMap (source : FixedRankVectorBundle V ℝ k) (target : FixedRankVectorBundle W ℝ k)
    (e : (b : B) → V b ≃ₗ[ℝ] W b)
    (forward : Continuous (fun point : Σ b, V b => (⟨point.1,e point.1 point.2⟩ : Σ b, W b))) :
    BundlesIsomorphic V W := ⟨e,forward,inverseContinuous source target e forward⟩

lemma bundleRank (bundle : FixedRankVectorBundle V ℝ k) (b : B) : finrank ℝ (V b) = k := by
  obtain ⟨p,_⟩ := frameCover bundle b
  rw [finrank_eq_card_basis (p.frame b),Fintype.card_fin]
end Isomorphisms

section Pullback
variable (V : B → Type*) (f : A → B)

def Pulled (a : A) := V (f a)

instance [∀ b, AddCommGroup (V b)] (a : A) : AddCommGroup (Pulled V f a) :=
  inferInstanceAs (AddCommGroup (V (f a)))
instance [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] (a : A) : Module ℝ (Pulled V f a) :=
  inferInstanceAs (Module ℝ (V (f a)))

def overPoint (point : Σ a, Pulled V f a) : Σ b, V b := ⟨f point.1,point.2⟩

instance pulledTopology [TopologicalSpace (Σ b, V b)] : TopologicalSpace (Σ a, Pulled V f a) :=
  TopologicalSpace.induced (fun point => (point.1,overPoint V f point)) inferInstance

variable [TopologicalSpace (Σ b, V b)]

omit [TopologicalSpace B] in
lemma continuousPulled : Continuous fun point : Σ a, Pulled V f a => (point.1,overPoint V f point) :=
  continuous_induced_dom

omit [TopologicalSpace B] in
lemma intoPulled {Z : Type*} [TopologicalSpace Z] {g : Z → Σ a, Pulled V f a}
    (base : Continuous fun z => (g z).1) (over : Continuous fun z => overPoint V f (g z)) :
    Continuous g := continuous_induced_rng.mpr (base.prodMk over)

variable [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]

lemma pulledBundle (bundle : FixedRankVectorBundle V ℝ k) (continuousF : Continuous f) :
    FixedRankVectorBundle (Pulled V f) ℝ k := by
  refine ⟨(continuousPulled V f).fst,fun a => ?_⟩
  obtain ⟨p,inside⟩ := frameCover bundle (f a)
  refine ⟨f ⁻¹' p.region,p.isOpen.preimage continuousF,inside,fun a => p.frame (f a),?_,?_⟩
  · exact p.chart.1.comp (continuousPulled V f).snd.continuousOn fun _ member => member
  · rw [continuousOn_iff_continuous_restrict]
    refine intoPulled V f continuous_subtype_val.fst ?_
    exact p.chart.2.comp_continuous ((continuousF.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd) fun pair => pair.property
end Pullback

section Tautological
def PlaneFiber (plane : Planes ℝ n k) : Type := ↥plane.val

instance (plane : Planes ℝ n k) : AddCommGroup (PlaneFiber plane) :=
  inferInstanceAs (AddCommGroup ↥plane.val)
instance (plane : Planes ℝ n k) : Module ℝ (PlaneFiber plane) :=
  inferInstanceAs (Module ℝ ↥plane.val)

def planePoint (point : Σ plane : Planes ℝ n k, PlaneFiber plane) : TautologicalTotal n k :=
  ⟨(point.1,point.2.val),point.2.property⟩

instance planeFiberTopology : TopologicalSpace (Σ plane : Planes ℝ n k, PlaneFiber plane) :=
  TopologicalSpace.induced planePoint inferInstance

def tautologicalTotal : (Σ plane : Planes ℝ n k, PlaneFiber plane) ≃ₜ TautologicalTotal n k where
  toFun := planePoint
  invFun point := ⟨point.val.1,⟨point.val.2,point.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

def planeBasis (reference : Frame ℝ n k) (plane : Planes ℝ n k) : Basis (Fin k) ℝ (PlaneFiber plane) :=
  if inside : plane ∈ patch (frameSpan reference) then
    (frameBasis (planeFrame reference plane)).toBasis.map
      (LinearEquiv.ofEq _ _ (congrArg Subtype.val (planeFrameSpans reference plane inside)))
  else finBasisOfFinrankEq ℝ ↥plane.val plane.property

lemma planeBasisValue (reference : Frame ℝ n k) (plane : Planes ℝ n k)
    (inside : plane ∈ patch (frameSpan reference)) (i : Fin k) :
    (planeBasis reference plane i).val = (planeFrame reference plane).val i := by
  rw [planeBasis,dif_pos inside,Basis.map_apply]
  change ((frameBasis (planeFrame reference plane)).toBasis i : Coord ℝ n) = _
  rw [OrthonormalBasis.coe_toBasis,frameBasis_val]

lemma planeWrite (reference : Frame ℝ n k) (plane : Planes ℝ n k)
    (inside : plane ∈ patch (frameSpan reference)) (values : Fin k → ℝ) :
    ((planeBasis reference plane).equivFun.symm values).val =
      ∑ i, values i • (planeFrame reference plane).val i := by
  rw [Basis.equivFun_symm_apply]
  refine (map_sum plane.val.subtype _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  change values i • (planeBasis reference plane i).val = _
  rw [planeBasisValue reference plane inside]

lemma planeRead (reference : Frame ℝ n k) (plane : Planes ℝ n k)
    (inside : plane ∈ patch (frameSpan reference)) (vector : PlaneFiber plane) (i : Fin k) :
    (planeBasis reference plane).equivFun vector i = ⟪(planeFrame reference plane).val i,vector.val⟫_ℝ := by
  obtain ⟨values,rfl⟩ := (planeBasis reference plane).equivFun.symm.surjective vector
  rw [LinearEquiv.apply_symm_apply,planeWrite reference plane inside]
  exact ((planeFrame reference plane).property.inner_right_fintype _ i).symm

lemma planeBundle : FixedRankVectorBundle (PlaneFiber (n := n) (k := k)) ℝ k := by
  have below : Continuous fun point : Σ plane : Planes ℝ n k, PlaneFiber plane => point.1 :=
    continuous_subtype_val.fst.comp tautologicalTotal.continuous
  have vector : Continuous fun point : Σ plane : Planes ℝ n k, PlaneFiber plane => point.2.val :=
    continuous_subtype_val.snd.comp tautologicalTotal.continuous
  refine ⟨below,fun plane => ?_⟩
  obtain ⟨reference,rfl⟩ := p100_l32 plane
  refine ⟨patch (frameSpan reference),p198_l04_open _,Submodule.orthogonal_disjoint _,
    planeBasis reference,?_,?_⟩
  · refine continuousOn_pi.mpr fun i => ?_
    refine ((((continuous_apply i).comp continuous_subtype_val).comp_continuousOn
      ((continuousPlaneFrame reference).comp below.continuousOn fun _ inside => inside)).inner
        (𝕜 := ℝ) vector.continuousOn).congr fun point inside => ?_
    exact planeRead reference _ inside _ i
  · rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.mpr
    apply Continuous.subtype_mk
    refine continuous_subtype_val.fst.prodMk ?_
    have frames := (continuousPlaneFrame reference).comp_continuous
      (continuous_subtype_val.fst : Continuous fun pair :
        ↥(Prod.fst ⁻¹' patch (frameSpan reference) : Set (Planes ℝ n k × (Fin k → ℝ))) => pair.val.1)
      fun pair => pair.property
    refine (continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val.snd).smul
        ((continuous_apply i).comp (continuous_subtype_val.comp frames))).congr fun pair => ?_
    exact (planeWrite reference _ pair.property _).symm
end Tautological

end Laures.ABasicCourseInTopology.Chapter09
