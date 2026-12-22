import Kinsey.TopologyOfSurfaces.Chapter09.Spiral
import Kinsey.TopologyOfSurfaces.Chapter09.Invariance
import Mathlib.Topology.Homotopy.HomotopyGroup

namespace Kinsey.TopologyOfSurfaces.Chapter09
open unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev p203_l08 (X : Type) [TopologicalSpace X] (j : ℕ) := singular X j
abbrev SingularGroupsInAllDegrees := p203_l08

theorem p203_l10 (X : Type) [TopologicalSpace X] (j : ℕ) (a b : singular X j) :
    a + b = b + a := add_comm _ _
abbrev HomologyClassesCommute := p203_l10

def p203_l14 (x : X) : HomotopyGroup (Fin 1) X x ≃* definition_9_13 x :=
  (HomotopyGroup.pi1MulEquivFundamentalGroup (x := x)).trans (MulEquiv.inv' _)
abbrev FirstCubicalGroupInTraversalOrder := @p203_l14

abbrev p203_l17 (f : C(X,Y)) (j : ℕ) :=
  (homology j).map (TopCat.ofHom f)
abbrev ActionOnSingularGroups := @p203_l17

theorem p201_l20 (e : X ≃ₜ Y) (x : X) :
    Nonempty (definition_9_13 x ≃* definition_9_13 (e x)) := by
  let f := definition_9_16 (e : C(X,Y)) x
  have inj : Function.Injective f := by
    intro a b h
    obtain ⟨p,rfl⟩ := (p201_l08 x).1 a
    obtain ⟨q,rfl⟩ := (p201_l08 x).1 b
    have hp : (p.map e.continuous).Homotopic (q.map e.continuous) :=
      ((p201_l08 (e x)).2 _ _).1 h
    have hq := (hp.map (e.symm : C(Y,X))).pathCast
      (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm
    apply ((p201_l08 x).2 _ _).2
    have cancel (r : Path x x) :
        ((r.map e.continuous).map e.symm.continuous).cast
          (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = r :=
      Path.ext (funext fun t => e.symm_apply_apply (r t))
    rwa [cancel,cancel] at hq
  have onto : Function.Surjective f := by
    intro a
    obtain ⟨p,rfl⟩ := (p201_l08 _).1 a
    let q := (p.map e.symm.continuous).cast
      (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm
    exact ⟨loopClass q,congrArg loopClass (show q.map e.continuous = p from
      Path.ext (funext fun t => e.apply_symm_apply (p t)))⟩
  exact ⟨MulEquiv.ofBijective f ⟨inj,onto⟩⟩
abbrev HomeomorphismPreservesLoopGroup := @p201_l20

private abbrev Turn := Path (1 : Circle) 1

private def together (p q : Turn) : Turn where
  toFun t := p t * q t
  continuous_toFun := p.continuous.mul q.continuous
  source' := by simp
  target' := by simp

private lemma slide (p q : Turn) : (p.trans q).Homotopic (together p q) := by
  obtain ⟨F⟩ := exercise_9_9_right p
  obtain ⟨G⟩ := exercise_9_9_left q
  refine ⟨{
    toFun := fun u => F u * G u
    continuous_toFun := F.toHomotopy.continuous.mul G.toHomotopy.continuous
    map_zero_left := fun s => ?_
    map_one_left := fun s => ?_
    prop' := fun t s hs => ?_ }⟩
  · change F.toHomotopy (0,s) * G.toHomotopy (0,s) = _
    rw [F.toHomotopy.apply_zero,G.toHomotopy.apply_zero]
    change p.trans (.refl _) s * (Path.refl _).trans q s = p.trans q s
    simp only [Path.trans_apply]
    split <;> simp
  · change F.toHomotopy (1,s) * G.toHomotopy (1,s) = p s * q s
    rw [F.toHomotopy.apply_one,G.toHomotopy.apply_one] <;> rfl
  · rcases hs with rfl | h
    · simp
    · rw [Set.mem_singleton_iff] at h
      subst s
      simp

lemma circle_comm (x y : definition_9_13 (1 : Circle)) : x*y = y*x := by
  obtain ⟨p,rfl⟩ := (p201_l08 _).1 x
  obtain ⟨q,rfl⟩ := (p201_l08 _).1 y
  have e : together p q = together q p := Path.ext (funext fun t => mul_comm (p t) (q t))
  rw [(p201_l10 p q).1,(p201_l10 q p).1]
  apply ((p201_l08 _).2 _ _).2
  exact (slide p q).trans (e.symm ▸ (slide q p).symm)

private lemma rim_abelianization :
    ¬ Subsingleton (Abelianization (definition_9_13 (Spiral.rim 1))) := by
  intro h
  letI := h
  letI : CommGroup (definition_9_13 (1 : Circle)) :=
    { theorem_9_14 _ with mul_comm := circle_comm }
  let f : definition_9_13 (Spiral.rim 1) →* definition_9_13 (1 : Circle) :=
    definition_9_16 Spiral.angle (Spiral.rim 1)
  let i := definition_9_16 Spiral.rim 1
  apply circle_nontrivial
  constructor
  intro a b
  calc
    a = f (i a) := (Spiral.split a).symm
    _ = Abelianization.lift f (Abelianization.of (i a)) := rfl
    _ = Abelianization.lift f (Abelianization.of (i b)) :=
      congrArg (Abelianization.lift f) (Subsingleton.elim _ _)
    _ = b := Spiral.split b

/-- A single unbased group, in particular singular H₁, cannot represent
the abelianized loop groups at every point of this connected space. -/
theorem theorem_9_17_counterexample :
    T2Space Spiral.Space ∧ ConnectedSpace Spiral.Space ∧
    ¬ ∀ x : Spiral.Space, Nonempty (Abelianization (definition_9_13 x) ≃*
      Multiplicative (singular Spiral.Space 1)) := by
  refine ⟨inferInstance,Spiral.connected,fun h => ?_⟩
  obtain ⟨f⟩ := h Spiral.start
  obtain ⟨g⟩ := h (Spiral.rim 1)
  letI := Spiral.trivial_start
  letI : Subsingleton (Abelianization (definition_9_13 Spiral.start)) := by
    constructor
    intro a b
    refine QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => ?_
    rw [Subsingleton.elim x y]
  exact rim_abelianization (g.trans f.symm).injective.subsingleton
abbrev FirstHomologyCannotDependOnBasepoint := theorem_9_17_counterexample

theorem p204_l02 [ConnectedSpace X] [LocallyPathConnectedSpace X] (x : X) :
    Subsingleton (definition_9_13 x) ↔ SimplyConnectedSpace X := by
  letI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  constructor
  · intro h
    letI := h
    apply simply_connected_iff_loops_nullhomotopic.mpr
    refine ⟨inferInstance,fun y p => ((p201_l08 y).2 _ _).1 ?_⟩
    exact (theorem_9_15_corrected y x).injective (Subsingleton.elim _ _)
  · intro h
    letI := h
    infer_instance
abbrev TrivialLoopGroupAndSimpleConnectivity := @p204_l02

end
end Kinsey.TopologyOfSurfaces.Chapter09
