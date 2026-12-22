import Laures.ABasicCourseInTopology.Chapter05.Homogeneous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology Module Submodule MulAction
open scoped InnerProductSpace

abbrev Coord (K : Type*) [RCLike K] (n : ℕ) := EuclideanSpace K (Fin n)
abbrev Rigid (K : Type*) [RCLike K] (n : ℕ) := Coord K n ≃ₗᵢ[K] Coord K n

abbrev example_5_2_4_frame (K : Type*) [RCLike K] (n k : ℕ) :=
  {v : Fin k → Coord K n // Orthonormal K v}
abbrev Frame := example_5_2_4_frame

variable {K : Type*} [RCLike K] {k n : ℕ}

theorem exercise_5_2_91_stiefel (n k : ℕ) : T2Space (Frame ℂ n k) := by infer_instance
abbrev HausdorffStiefel := exercise_5_2_91_stiefel

theorem compactFrames : CompactSpace (Frame K n k) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed {v : Fin k → Coord K n | Orthonormal K v} := by
    simp_rw [orthonormal_iff_ite, setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  exact (isCompact_univ_pi (s := fun _ : Fin k => Metric.sphere (0 : Coord K n) 1)
    (fun _ => isCompact_sphere _ _)).of_isClosed_subset hc
    (fun v hv i _ => mem_sphere_zero_iff_norm.mpr (hv.1 i))

def asBasis (v : Frame K n n) : OrthonormalBasis (Fin n) K (Coord K n) :=
  OrthonormalBasis.mk v.property (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card v.property.linearIndependent]; simp [Coord])).ge

@[simp] theorem asBasis_apply (v : Frame K n n) (i : Fin n) : asBasis v i = v.val i := by
  simp [asBasis]

abbrev axes (K : Type*) [RCLike K] (n : ℕ) := EuclideanSpace.basisFun (Fin n) K

scoped instance rigidTopology : TopologicalSpace (Rigid K n) :=
  TopologicalSpace.induced (fun g : Rigid K n => fun i => g (axes K n i)) inferInstance

theorem compactRigid : CompactSpace (Rigid K n) := by
  letI := compactFrames (K := K) (k := n) (n := n)
  let F := fun v : Frame K n n => (axes K n).equiv (asBasis v) (Equiv.refl _)
  have hc : Continuous F := by
    apply continuous_induced_rng.mpr
    simp only [Function.comp_def,F,OrthonormalBasis.equiv_apply_basis,Equiv.refl_apply,asBasis_apply]
    exact continuous_subtype_val
  have hs : Function.Surjective F := by
    intro g
    let v : Frame K n n := ⟨_,(axes K n).orthonormal.comp_linearIsometryEquiv g⟩
    refine ⟨v,?_⟩
    apply (axes K n).toBasis.ext_linearIsometryEquiv
    intro i
    exact ((axes K n).equiv_apply_basis (asBasis v) (Equiv.refl _) i).trans (asBasis_apply v i)
  exact hs.compactSpace hc

theorem continuousRigid : Continuous (fun p : Rigid K n × Coord K n => p.1 p.2) := by
  have hb : Continuous (fun g : Rigid K n => fun i => g (axes K n i)) := continuous_induced_dom
  have eq (g : Rigid K n) (x : Coord K n) :
      g x = ∑ i, ⟪axes K n i, x⟫_K • g (axes K n i) := by
    simpa only [map_sum,map_smul] using
      (congrArg g ((axes K n).sum_repr' x)).symm
  rw [show (fun p : Rigid K n × Coord K n => p.1 p.2) =
    (fun p => ∑ i, ⟪axes K n i, p.2⟫_K • p.1 (axes K n i)) from funext fun p => eq p.1 p.2]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_const (y := axes K n i)).inner (𝕜 := K) continuous_snd).smul
      (((continuous_apply i).comp hb).comp continuous_fst)

scoped instance rigidGroup : IsTopologicalGroup (Rigid K n) where
  continuous_mul := continuous_induced_rng.mpr (continuous_pi fun i =>
    continuousRigid.comp (continuous_fst.prodMk (continuousRigid.comp
      (continuous_snd.prodMk (continuous_const (y := axes K n i))))))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro j
    have e (g : Rigid K n) : g.symm (axes K n j) =
        ∑ i, ⟪g (axes K n i),axes K n j⟫_K • axes K n i := by
      have eq (i : Fin n) : ⟪g (axes K n i),axes K n j⟫_K =
          ⟪axes K n i, g.symm (axes K n j)⟫_K := by
        simpa using g.inner_map_map (axes K n i) (g.symm (axes K n j))
      simp_rw [eq]
      exact ((axes K n).sum_repr' _).symm
    change Continuous (fun g : Rigid K n => g.symm (axes K n j))
    simp_rw [e]
    exact continuous_finsetSum _ fun i _ =>
      ((continuousRigid.comp (continuous_id.prodMk (continuous_const (y := axes K n i)))).inner
        (𝕜 := K) (continuous_const (y := axes K n j))).smul (continuous_const (y := axes K n i))

theorem figure_5_1 (x : Coord ℝ 2) :
    (range (fun g : Rigid ℝ 2 => g x)) = Metric.sphere 0 ‖x‖ := by
  ext y
  rw [mem_sphere_zero_iff_norm]
  exact ⟨by rintro ⟨g,rfl⟩; exact g.norm_map _, fun h => ⟨_,Submodule.reflection_sub h.symm⟩⟩
abbrev PlanarOrthogonalOrbits := figure_5_1

theorem example_5_2_4_not_transitive (n : ℕ) :
    ¬ ∀ x y : Coord ℂ (n+1), ∃ g : Rigid ℂ (n+1), g x = y := by
  intro h
  obtain ⟨g,hg⟩ := h 0 (axes ℂ (n+1) 0)
  exact (axes ℂ (n+1)).orthonormal.ne_zero 0 (hg.symm.trans (map_zero g))
abbrev ZeroOrbitObstruction := example_5_2_4_not_transitive

theorem example_5_2_4_completion (v : Frame K n k) (hk : k ≤ n) :
    ∃ b : OrthonormalBasis (Fin n) K (Coord K n), ∀ i, b (Fin.castLE hk i) = v.val i := by
  classical
  let j : Fin k → Fin n := Fin.castLE hk
  have hj : Function.Injective j := Fin.castLE_injective hk
  let w := Function.extend j v.val (fun _ => (0 : Coord K n))
  have hw (i) : w (j i) = v.val i := hj.extend_apply _ _ _
  have ho : Orthonormal K ((range j).restrict w) := by
    let e := Equiv.ofInjective j hj
    have he : (range j).restrict w = v.val ∘ e.symm := by
      funext a
      obtain ⟨i,rfl⟩ := e.surjective a
      rw [Function.comp_apply, e.symm_apply_apply]
      exact hw i
    rw [he]
    exact v.property.comp _ e.symm.injective
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [Coord])
  exact ⟨b, fun i => (hb (j i) (mem_range_self i)).trans (hw i)⟩
abbrev CompleteAFrame := @example_5_2_4_completion

theorem p100_l22 :
    definition_5_1_4_left (fun g : Rigid K n => fun v : Fin k → Coord K n => g ∘ v) :=
  ⟨continuous_pi fun i => continuousRigid.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)),
    fun _ => rfl,fun _ _ _ => rfl⟩
abbrev DiagonalUnitaryAction := @p100_l22

scoped instance frameAction : MulAction (Rigid K n) (Frame K n k) where
  smul g v := ⟨_,v.property.comp_linearIsometryEquiv g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

scoped instance frameContinuous : ContinuousSMul (Rigid K n) (Frame K n k) where
  continuous_smul := ((p100_l22 (K := K) (k := k) (n := n)).1.comp
    (continuous_id.prodMap continuous_subtype_val)).subtype_mk _

theorem example_5_2_4_transitive (hk : k ≤ n) : Transitive (Rigid K n) (Frame K n k) := by
  have hj := Fin.castLE_injective hk
  refine ⟨⟨⟨_,(axes K n).orthonormal.comp _ hj⟩⟩, ⟨fun v w => ?_⟩⟩
  obtain ⟨b,hb⟩ := example_5_2_4_completion v hk
  obtain ⟨c,hc⟩ := example_5_2_4_completion w hk
  refine ⟨b.equiv c (Equiv.refl _),Subtype.ext (funext fun i => ?_)⟩
  change b.equiv c _ (v.val i) = w.val i
  rw [← hb i, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply,hc]
abbrev FrameTransitivity := @example_5_2_4_transitive

theorem p100_l15 (x y : Metric.sphere (0 : Coord K n) 1) :
    ∃ g : Rigid K n, g x.val = y.val := by
  let v : Frame K n 1 := ⟨fun _ => x.val,fun _ => mem_sphere_zero_iff_norm.mp x.property,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩
  let w : Frame K n 1 := ⟨fun _ => y.val,fun _ => mem_sphere_zero_iff_norm.mp y.property,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hn : 1 ≤ n := by
    cases n with
    | zero => exact (ne_zero_of_mem_unit_sphere x (by ext i; exact Fin.elim0 i)).elim
    | succ => omega
  letI := (example_5_2_4_transitive (K := K) hn).2
  obtain ⟨g,hg⟩ := exists_smul_eq (Rigid K n) v w
  exact ⟨g,congrArg (fun u : Frame K n 1 => u.val 0) hg⟩
abbrev UnitSphereTransitivity := @p100_l15

def homogeneousChart {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    [IsPretransitive G X] (x : X) : (G ⧸ stabilizer G x) ≃ₜ X :=
  ((isHomeomorph_iff_continuous_bijective (f := ofQuotientStabilizer G x)).mpr
    ⟨(QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (continuous_id.smul continuous_const), injective_ofQuotientStabilizer G x, fun y => by
        obtain ⟨g,hg⟩ := exists_smul_eq G x y
        exact ⟨QuotientGroup.mk g,hg⟩⟩).homeomorph _

def example_5_2_4_stiefel (hk : k ≤ n) (v : Frame K n k) :
    (Rigid K n ⧸ stabilizer (Rigid K n) v) ≃ₜ Frame K n k := by
  letI := compactRigid (K := K) (n := n)
  letI := (example_5_2_4_transitive (K := K) hk).2
  exact homogeneousChart v
abbrev FrameQuotientChart := @example_5_2_4_stiefel

def oneFrameSphere : Frame K n 1 ≃ₜ Metric.sphere (0 : Coord K n) 1 where
  toFun v := ⟨v.val 0,mem_sphere_zero_iff_norm.mpr (v.property.1 0)⟩
  invFun x := ⟨fun _ => x.val,fun _ => mem_sphere_zero_iff_norm.mp x.property,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩
  left_inv v := Subtype.ext (funext fun i => congrArg v.val (Subsingleton.elim 0 i))
  right_inv _ := rfl
  continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun _ => continuous_subtype_val).subtype_mk _

def example_5_2_4_sphere (v : Frame K (n+1) 1) :
    (Rigid K (n+1) ⧸ stabilizer (Rigid K (n+1)) v) ≃ₜ
      Metric.sphere (0 : Coord K (n+1)) 1 :=
  (example_5_2_4_stiefel (by omega) v).trans oneFrameSphere
abbrev RealAndComplexSphereChart := @example_5_2_4_sphere

end Laures.ABasicCourseInTopology.Chapter05
