import Laures.ABasicCourseInTopology.Chapter05.Grassmann
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Module Submodule MulAction
open scoped InnerProductSpace

variable {K : Type*} [RCLike K] {n k : ℕ}

abbrev IsoOn (P : Submodule K (Coord K n)) := P ≃ₗᵢ[K] P

def blocks (P : Submodule K (Coord K n)) (A : IsoOn P) (B : IsoOn Pᗮ) : Rigid K n := by
  let e := WithLp.linearEquiv 2 K (P × Pᗮ)
  let L := e.trans ((A.toLinearEquiv.prodCongr B.toLinearEquiv).trans e.symm)
  let T : WithLp 2 (P × Pᗮ) ≃ₗᵢ[K] WithLp 2 (P × Pᗮ) :=
    { toLinearEquiv := L
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖A x.fst‖ ^ 2 + ‖B x.snd‖ ^ 2 = _
        rw [A.norm_map,B.norm_map] }
  exact P.orthogonalDecomposition.trans (T.trans P.orthogonalDecomposition.symm)

private theorem block_eval {P : Submodule K (Coord K n)} (A : IsoOn P) (B : IsoOn Pᗮ)
    (x : P) (y : Pᗮ) : blocks P A B (x.val + y.val) = (A x).val + (B y).val := by
  change blocks P A B (P.orthogonalDecomposition.symm (WithLp.toLp 2 (x,y))) = _
  unfold blocks
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply] <;> rfl

private theorem block_first {P : Submodule K (Coord K n)} (A : IsoOn P) (B : IsoOn Pᗮ)
    (x : P) : blocks P A B x.val = (A x).val := by simpa using block_eval A B x 0

private theorem block_second {P : Submodule K (Coord K n)} (A : IsoOn P) (B : IsoOn Pᗮ)
    (y : Pᗮ) : blocks P A B y.val = (B y).val := by simpa using block_eval A B 0 y

private theorem sum_ext (P : Submodule K (Coord K n)) {f g : Rigid K n}
    (h : ∀ (x : P) (y : Pᗮ), f (x.val + y.val) = g (x.val + y.val)) : f = g := by
  apply LinearIsometryEquiv.ext
  intro v
  obtain ⟨w,rfl⟩ := P.orthogonalDecomposition.symm.surjective v
  exact h w.fst w.snd

private def restricted (P : Submodule K (Coord K n)) (g : Rigid K n)
    (h : P.map g.toLinearEquiv.toLinearMap = P) : IsoOn P :=
  (g.submoduleMap P).trans (LinearIsometryEquiv.ofEq _ _ h)

private theorem block_range (P : Submodule K (Coord K n)) (g : Rigid K n) :
    P.map g.toLinearEquiv.toLinearMap = P ↔ ∃ A B, blocks P A B = g := by
  constructor
  · intro h
    have ho : Pᗮ.map g.toLinearEquiv.toLinearMap = Pᗮ := by
      rw [map_orthogonal_equiv,h]
    refine ⟨restricted P g h,restricted Pᗮ g ho,sum_ext P fun x y => ?_⟩
    rw [block_eval,map_add] <;> rfl
  · rintro ⟨A,B,rfl⟩
    apply Submodule.eq_of_le_of_finrank_eq _ (LinearEquiv.finrank_map_eq _ _)
    rintro _ ⟨x,hx,rfl⟩
    change blocks P A B x ∈ P
    exact (block_first A B ⟨x,hx⟩).symm ▸ (A ⟨x,hx⟩).property

private def blockHom (P : Submodule K (Coord K n)) : IsoOn P × IsoOn Pᗮ →* Rigid K n where
  toFun w := blocks P w.1 w.2
  map_one' := sum_ext P fun x y => by rw [block_eval] <;> rfl
  map_mul' u v := sum_ext P fun x y => by
    change blocks P _ _ _ = blocks P u.1 u.2 (blocks P v.1 v.2 _)
    rw [block_eval,block_eval,block_eval] <;> rfl

private theorem block_inj (P : Submodule K (Coord K n)) : Function.Injective (blockHom P) := by
  intro u v h
  change blocks P u.1 u.2 = blocks P v.1 v.2 at h
  exact Prod.ext (LinearIsometryEquiv.ext fun x => Subtype.ext
    ((block_first u.1 u.2 x).symm.trans ((congrArg (· x.val) h).trans (block_first v.1 v.2 x))))
    (LinearIsometryEquiv.ext fun y => Subtype.ext
      ((block_second u.1 u.2 y).symm.trans ((congrArg (· y.val) h).trans (block_second v.1 v.2 y))))

def p101_l10 (P : Planes K n k) :
    IsoOn P.val × IsoOn P.valᗮ ≃* stabilizer (Rigid K n) P := by
  let f := (blockHom P.val).codRestrict (stabilizer (Rigid K n) P)
    (fun w => Subtype.ext ((block_range P.val _).mpr ⟨w.1,w.2,rfl⟩))
  refine MulEquiv.ofBijective f ⟨fun _ _ h => block_inj P.val (congrArg Subtype.val h),?_⟩
  intro g
  have hg : g.val • P = P := g.property
  obtain ⟨A,B,e⟩ := (block_range P.val g.val).mp (congrArg Subtype.val hg)
  exact ⟨(A,B),Subtype.ext e⟩
abbrev PlaneStabilizerBlocks := @p101_l10

def p100_l27 (v : Frame K n k) :
    IsoOn (frameSpan v).valᗮ ≃* stabilizer (Rigid K n) v := by
  let P := (frameSpan v).val
  let f : IsoOn Pᗮ →* Rigid K n := (blockHom P).comp
    (MonoidHom.prod 1 (MonoidHom.id _))
  have fix (B : IsoOn Pᗮ) : f B ∈ stabilizer (Rigid K n) v := by
    apply Subtype.ext
    funext i
    exact block_first (P := P) 1 B ⟨v.val i,subset_span (mem_range_self i)⟩
  let F := f.codRestrict (stabilizer (Rigid K n) v) fix
  refine MulEquiv.ofBijective F ⟨fun B C h => congrArg Prod.snd
    (show ((1 : IsoOn P),B) = (1,C) from block_inj P (congrArg Subtype.val h)),?_⟩
  intro g
  have hg : g.val • v = v := g.property
  have hp : movePlane g.val (frameSpan v) = frameSpan v := by rw [move_span,hg]
  obtain ⟨A,B,e⟩ := (block_range P g.val).mp (congrArg Subtype.val hp)
  have ha : A = 1 := by
    apply (frameBasis v).toBasis.ext_linearIsometryEquiv
    intro i
    apply Subtype.ext
    have he := block_first A B (frameBasis v i)
    rw [e,frameBasis_val] at he
    exact he.symm.trans ((congrArg (fun u : Frame K n k => u.val i) hg).trans
      (frameBasis_val v i).symm)
  subst A
  exact ⟨B,Subtype.ext e⟩
abbrev FrameStabilizerComplement := @p100_l27

theorem p100_l16 (v : Frame K n 1) (g : Rigid K n) :
    g ∈ stabilizer (Rigid K n) v ↔ g (v.val 0) = v.val 0 := by
  refine ⟨fun h => congrArg (fun w : Frame K n 1 => w.val 0) (show g • v = v from h),?_⟩
  intro h
  apply Subtype.ext
  funext i
  rw [Subsingleton.elim i 0]
  exact h
abbrev SingleVectorStabilizer := @p100_l16

def p100_l28 (P : Planes K n k) :
    (P.val ≃ₗᵢ[K] Coord K k) × (P.valᗮ ≃ₗᵢ[K] Coord K (n-k)) := by
  have dimensions : k + finrank K P.valᗮ = n := by
    have sum := P.val.finrank_add_finrank_orthogonal
    rw [P.property] at sum
    exact sum.trans (by simp [Coord])
  have complementRank : finrank K P.valᗮ = n - k := by omega
  exact ⟨(stdOrthonormalBasis K P.val).equiv (axes K k) (finCongr P.property),
    (stdOrthonormalBasis K P.valᗮ).equiv (axes K (n-k)) (finCongr complementRank)⟩
abbrev BlockCoordinates := @p100_l28

end Laures.ABasicCourseInTopology.Chapter05
