import Laures.ABasicCourseInTopology.Chapter05.Frames
import Laures.ABasicCourseInTopology.Chapter02.Projective

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology Module Submodule MulAction
open scoped InnerProductSpace

abbrev example_5_2_4_grassmann (K : Type*) [RCLike K] (n k : ℕ) :=
  {P : Submodule K (Coord K n) // finrank K P = k}
abbrev Planes := example_5_2_4_grassmann

variable {K : Type*} [RCLike K] {n k : ℕ}

def frameSpan (v : Frame K n k) : Planes K n k :=
  ⟨span K (range v.val), by rw [finrank_span_eq_card v.property.linearIndependent, Fintype.card_fin]⟩

theorem p100_l32 : Function.Surjective (frameSpan (K := K) (n := n) (k := k)) := by
  intro P
  let b := (stdOrthonormalBasis K P.val).reindex (finCongr P.property)
  let v : Frame K n k := ⟨_,b.orthonormal.comp_linearIsometry P.val.subtypeₗᵢ⟩
  exact ⟨v,Subtype.ext (Submodule.eq_of_le_of_finrank_eq
    (show (frameSpan v).val ≤ P.val from span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (b i).property))
    ((frameSpan v).property.trans P.property.symm))⟩
abbrev PlanesHaveFrames := @p100_l32

def frameBasis (v : Frame K n k) : OrthonormalBasis (Fin k) K (frameSpan v).val :=
  OrthonormalBasis.mk (orthonormal_span v.property) (by
    change ⊤ ≤ span K (range (fun i => (⟨v.val i,subset_span (mem_range_self i)⟩ :
      span K (range v.val))))
    exact (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card (orthonormal_span v.property).linearIndependent,
        finrank_span_eq_card v.property.linearIndependent])).ge)

@[simp] theorem frameBasis_val (v : Frame K n k) (i : Fin k) :
    (frameBasis v i : Coord K n) = v.val i := by simp [frameBasis]

def projection (P : Planes K n k) (x : Coord K n) := P.val.starProjection x

scoped instance planeTopology : TopologicalSpace (Planes K n k) :=
  TopologicalSpace.induced projection inferInstance

theorem exercise_5_2_91_grassmann : T2Space (Planes K n k) := by
  have he : IsEmbedding (projection (K := K) (n := n) (k := k)) := by
    refine ⟨.induced _,fun P Q h => Subtype.ext ?_⟩
    ext x
    rw [← Submodule.starProjection_eq_self_iff,← Submodule.starProjection_eq_self_iff
      (K := Q.val)]
    exact iff_of_eq (congrArg (· = x) (congrFun h x))
  exact he.t2Space
abbrev HausdorffGrassmann := @exercise_5_2_91_grassmann

theorem p101_l04 : IsQuotientMap (frameSpan (K := K) (n := n) (k := k)) := by
  letI := compactFrames (K := K) (k := k) (n := n)
  letI := exercise_5_2_91_grassmann (K := K) (k := k) (n := n)
  have e (v : Frame K n k) (x : Coord K n) :
      projection (frameSpan v) x = ∑ i, ⟪v.val i,x⟫_K • v.val i := by
    have h := congrArg (frameSpan v).val.subtype
      ((frameBasis v).orthogonalProjectionOnto_apply_eq_sum x)
    simpa [projection,map_sum] using h
  have hc : Continuous (frameSpan (K := K) (n := n) (k := k)) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    simp only [Function.comp_def,e]
    refine continuous_finsetSum _ fun i _ => ?_
    have hi : Continuous (fun v : Frame K n k => v.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (hi.inner (𝕜 := K) (continuous_const (y := x))).smul hi
  exact hc.isClosedMap.isQuotientMap hc p100_l32
abbrev SpanGivesQuotientTopology := @p101_l04

def frameIso (v : Frame K n k) : Coord K k ≃ₗᵢ[K] (frameSpan v).val :=
  (axes K k).equiv (frameBasis v) (Equiv.refl _)

@[simp] theorem frameIso_apply (v : Frame K n k) (i : Fin k) :
    (frameIso v (axes K k i) : Coord K n) = v.val i := by
  rw [frameIso, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, frameBasis_val]

private theorem orthonormalImage (P : Submodule K (Coord K n))
    (e : Coord K k ≃ₗᵢ[K] P) (A : Rigid K k) :
    Orthonormal K (fun i => (e (A (axes K k i)) : Coord K n)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  exact (e.inner_map_map (A (axes K k i)) (A (axes K k j))).trans
    ((A.inner_map_map (axes K k i) (axes K k j)).trans
      (orthonormal_iff_ite.mp (axes K k).orthonormal i j))

def reframe (v : Frame K n k) (A : Rigid K k) : Frame K n k :=
  ⟨_,orthonormalImage (frameSpan v).val (frameIso v) A⟩

private theorem frameIso_formula (v : Frame K n k) (x : Coord K k) :
    (frameIso v x : Coord K n) = ∑ i, ⟪axes K k i,x⟫_K • v.val i := by
  simpa only [map_sum,map_smul,Submodule.subtype_apply,Submodule.coe_sum,Submodule.coe_smul,
    frameIso_apply] using
    (congrArg (frameSpan v).val.subtype (congrArg (frameIso v) ((axes K k).sum_repr' x))).symm

theorem p101_l05 :
    definition_5_1_4_right (reframe (K := K) (n := n) (k := k)) ∧
    ∀ v : Frame K n k, Function.Injective (reframe v) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun p : Frame K n k × Rigid K k =>
      (frameIso p.1 (p.2 (axes K k i)) : Coord K n))
    simp_rw [frameIso_formula]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_const (y := axes K k j)).inner (𝕜 := K) (continuousRigid.comp
        (continuous_snd.prodMk (continuous_const (y := axes K k i))))).smul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))
  · exact fun v => Subtype.ext (funext (frameIso_apply v))
  · intro v A B
    apply Subtype.ext
    funext i
    change (frameIso (reframe v A) (B (axes K k i)) : Coord K n) =
      (frameIso v (A (B (axes K k i))) : Coord K n)
    let x := B (axes K k i)
    have h := congrArg (frameSpan v).val.subtype
      (congrArg (frameIso v) (congrArg A ((axes K k).sum_repr' x)))
    rw [frameIso_formula]
    simpa only [map_sum,map_smul,Submodule.subtype_apply,Submodule.coe_sum,Submodule.coe_smul] using h
  · intro v A B h
    apply (axes K k).toBasis.ext_linearIsometryEquiv
    intro i
    exact (frameIso v).injective (Subtype.ext (congrArg (fun w : Frame K n k => w.val i) h))
abbrev FreeFrameChanges := @p101_l05

scoped instance frameChanges : MulAction (Rigid K k)ᵐᵒᵖ (Frame K n k) where
  smul A v := reframe v A.unop
  one_smul := p101_l05.1.2.1
  mul_smul A B v := (p101_l05.1.2.2 v B.unop A.unop).symm

theorem p101_l07 :
    ∃ e : OrbitSpace (Rigid K k)ᵐᵒᵖ (Frame K n k) ≃ₜ Planes K n k,
      ∀ v, e (project _ v) = frameSpan v := by
  apply orbitHomeo _ p101_l04
  intro v w
  constructor
  · intro he
    let E := LinearIsometryEquiv.ofEq (frameSpan w).val (frameSpan v).val
      (congrArg Subtype.val he.symm)
    let A := (frameIso v).trans (E.symm.trans (frameIso w).symm)
    refine ⟨MulOpposite.op A, Subtype.ext (funext fun i => ?_)⟩
    change (frameIso w (A (axes K k i)) : Coord K n) = v.val i
    simp only [A,E,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.ofEq_symm,LinearIsometryEquiv.coe_ofEq_apply,frameIso_apply]
  · rintro ⟨A,rfl⟩
    apply Subtype.ext
    refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_)
      ((frameSpan (A • w)).property.trans (frameSpan w).property.symm)
    rintro _ ⟨i,rfl⟩
    exact (frameIso w (A.unop (axes K k i))).property
abbrev GrassmannFrameOrbit := @p101_l07

def movePlane (g : Rigid K n) (P : Planes K n k) : Planes K n k :=
  ⟨P.val.map g.toLinearEquiv.toLinearMap,(g.toLinearEquiv.finrank_map_eq _).trans P.property⟩

theorem move_span (g : Rigid K n) (v : Frame K n k) :
    movePlane g (frameSpan v) = frameSpan (g • v) := by
  apply Subtype.ext
  change (span K (range v.val)).map g.toLinearEquiv.toLinearMap = span K (range (g ∘ v.val))
  rw [map_span,range_comp] <;> rfl

scoped instance planeAction : MulAction (Rigid K n) (Planes K n k) where
  smul := movePlane
  one_smul P := by
    obtain ⟨v,rfl⟩ := p100_l32 P
    change movePlane 1 (frameSpan v) = _
    rw [move_span,one_smul]
  mul_smul g h P := by
    obtain ⟨v,rfl⟩ := p100_l32 P
    change movePlane (g*h) (frameSpan v) = movePlane g (movePlane h (frameSpan v))
    simp only [move_span,mul_smul]

def p101_l08 (hk : k ≤ n) (P : Planes K n k) :
    (Rigid K n ⧸ stabilizer (Rigid K n) P) ≃ₜ Planes K n k := by
  letI := compactRigid (K := K) (n := n)
  letI := exercise_5_2_91_grassmann (K := K) (k := k) (n := n)
  letI : IsPretransitive (Rigid K n) (Planes K n k) := by
    obtain ⟨_,ht⟩ := example_5_2_4_transitive (K := K) hk
    constructor
    intro P Q
    obtain ⟨v,rfl⟩ := p100_l32 P
    obtain ⟨w,rfl⟩ := p100_l32 Q
    letI := ht
    obtain ⟨g,rfl⟩ := exists_smul_eq (Rigid K n) v w
    exact ⟨g,move_span g v⟩
  have h : Continuous (fun g : Rigid K n => g • P) := by
    obtain ⟨v,rfl⟩ := p100_l32 P
    change Continuous (fun g => movePlane g (frameSpan v))
    simp_rw [move_span]
    exact p101_l04.continuous.comp (continuous_id.smul continuous_const)
  exact ((isHomeomorph_iff_continuous_bijective (f := ofQuotientStabilizer (Rigid K n) P)).mpr
    ⟨(QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr h,
      injective_ofQuotientStabilizer _ _,fun Q => by
        obtain ⟨g,rfl⟩ := exists_smul_eq (Rigid K n) P Q
        exact ⟨QuotientGroup.mk g,rfl⟩⟩).homeomorph _
abbrev PlaneStabilizerChart := @p101_l08

end Laures.ABasicCourseInTopology.Chapter05
