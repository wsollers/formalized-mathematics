import Laures.ABasicCourseInTopology.Chapter11.Comparison

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open Chapter03 Chapter06 Chapter07 Chapter09 Set
open scoped unitInterval

private def vertical : C(↥(univ : Set ℝ),SineSpace) :=
  ⟨fun y => ⟨(0,y.val),Or.inl ⟨rfl,trivial⟩⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

private def wave : C(↥(Ioi (0 : ℝ)),SineSpace) :=
  ⟨fun x => ⟨(x.val,Real.sin x.val⁻¹),Or.inr ⟨x.val,x.property,rfl⟩⟩,
    (continuous_subtype_val.prodMk (Real.continuous_sin.comp
      (continuous_subtype_val.inv₀ (fun x : Ioi (0 : ℝ) => ne_of_gt x.property)))).subtype_mk _⟩

private lemma branches (z : SineSpace) : z ∈ range vertical ∨ z ∈ range wave := by
  rcases z.property with axis|⟨x,positive,h⟩
  · have zero : z.val.1 = 0 := axis.1
    exact .inl ⟨⟨z.val.2,trivial⟩,Subtype.ext (Prod.ext zero.symm rfl)⟩
  · exact .inr ⟨⟨x,positive⟩,Subtype.ext h⟩

private lemma alongBranch {S : Set ℝ} (convex : Convex ℝ S) (draw : C(S,SineSpace))
    (u v : S) : Joined (draw u) (draw v) := by
  letI : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.mp (convex.isPathConnected ⟨u.val,u.property⟩)
  exact ⟨(PathConnectedSpace.joined u v).somePath.map draw.continuous⟩

private lemma separateBranches (u : ↥(univ : Set ℝ)) (v : Ioi (0 : ℝ)) :
    ¬ Joined (vertical u) (wave v) := by
  intro cross
  have all (z : SineSpace) : Joined (vertical u) z := by
    rcases branches z with ⟨y,rfl⟩|⟨x,rfl⟩
    · exact alongBranch convex_univ vertical u y
    · exact cross.trans (alongBranch (convex_Ioi _) wave v x)
  exact SineConnectivityProfile.2.1 (fun z w => (all z).symm.trans (all w))

private lemma joinsMark {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}
    (loop : ↥(GenLoop (Fin (n+1)) X x)) (z : Box (n+1)) : Joined x (loop.val z) := by
  let segment : Path (0 : Box (n+1)) z := {
    toFun := fun t i => t * z i
    continuous_toFun := continuous_pi fun i => continuous_id.mul continuous_const
    source' := funext fun i => zero_mul (z i)
    target' := funext fun i => one_mul (z i) }
  have path : Joined (loop.val 0) (loop.val z) := ⟨segment.map loop.val.continuous⟩
  rw [loop.property 0 ⟨0,.inl rfl⟩] at path
  exact path

-- Only the branch containing the mark needs a continuous coordinate.
-- There is no continuous branch selector on the connected sine space.
private lemma branchGroups {S : Set ℝ} (convex : Convex ℝ S) (draw : C(S,SineSpace))
    (coord : C(SineSpace,ℝ)) (inverse : ∀ t, coord (draw t) = t.val) (u : S)
    (stays : ∀ z, Joined (draw u) z → z ∈ range draw) (n : ℕ) :
    Subsingleton (HigherGroup (n+1) (draw u)) := by
  have contracts (loop : ↥(GenLoop (Fin (n+1)) SineSpace (draw u))) :
      GenLoop.Homotopic loop GenLoop.const := by
    choose value reads using fun z => stays (loop.val z) (joinsMark loop z)
    have coordinates (z) : coord (loop.val z) = (value z).val :=
      (congrArg coord (reads z)).symm.trans (inverse _)
    let param : C(Box (n+1),S) := ⟨value,continuous_induced_rng.mpr
      ((coord.continuous.comp loop.val.continuous).congr coordinates)⟩
    let H := ConvexInterpolation convex param (ContinuousMap.const _ u)
    refine ⟨{ toFun := fun pair => draw (H pair)
              continuous_toFun := draw.continuous.comp H.continuous
              map_zero_left := fun z => (congrArg draw (H.apply_zero z)).trans (reads z)
              map_one_left := fun z => congrArg draw (H.apply_one z)
              prop' := ?_ }⟩
    intro s z edge
    have mark : (param z).val = u.val :=
      (coordinates z).symm.trans ((congrArg coord (loop.property z edge)).trans (inverse u))
    have fixed : H (s,z) = u := by
      apply Subtype.ext
      change (1 - s.val) * (param z).val + s.val * u.val = u.val
      rw [mark]
      ring
    exact (congrArg draw fixed).trans (loop.property z edge).symm
  constructor
  intro left right
  obtain ⟨f,rfl⟩ := Quotient.exists_rep left
  obtain ⟨g,rfl⟩ := Quotient.exists_rep right
  exact Quotient.sound ((contracts f).trans (contracts g).symm)

def sineSelection (height : ℝ) (x : Ioi (0 : ℝ)) : C(Bool,SineSpace) :=
  ⟨fun b => if b then wave x else vertical ⟨height,trivial⟩,continuous_of_discreteTopology⟩

theorem p236_l07 (height : ℝ) (x : Ioi (0 : ℝ)) : WeakEquivalence (sineSelection height x) := by
  let y : ↥(univ : Set ℝ) := ⟨height,trivial⟩
  let f := sineSelection height x
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro left right same
    obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective left
    obtain ⟨b,rfl⟩ := ZerothHomotopy.mk_surjective right
    have joined : Joined (f a) (f b) := Quotient.exact same
    cases a <;> cases b
    · rfl
    · exact (separateBranches y x joined).elim
    · exact (separateBranches y x joined.symm).elim
    · rfl
  · intro c
    obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective c
    rcases branches z with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact ⟨ZerothHomotopy.mk false,
        ZerothHomotopy.sound (alongBranch convex_univ vertical y u).somePath⟩
    · exact ⟨ZerothHomotopy.mk true,
        ZerothHomotopy.sound (alongBranch (convex_Ioi _) wave x v).somePath⟩
  · intro b n
    have target : Subsingleton (HigherGroup (n+1) (f b)) := by
      cases b
      · refine branchGroups convex_univ vertical ⟨fun z => z.val.2,continuous_subtype_val.snd⟩
          (fun _ => rfl) y ?_ n
        intro z joined
        rcases branches z with h|⟨v,rfl⟩
        · exact h
        · exact (separateBranches y v joined).elim
      · refine branchGroups (convex_Ioi _) wave ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
          (fun _ => rfl) x ?_ n
        intro z joined
        rcases branches z with ⟨u,rfl⟩|h
        · exact (separateBranches u x joined.symm).elim
        · exact h
    constructor
    · intro left right _
      obtain ⟨a,rfl⟩ := Quotient.exists_rep left
      obtain ⟨c,rfl⟩ := Quotient.exists_rep right
      have equal : a = c := GenLoop.ext _ _ fun z =>
        PathPreservesDiscreteValue (ContinuousMap.id Bool) ((joinsMark a z).symm.trans (joinsMark c z))
      exact congrArg Quotient.mk' equal
    · obtain ⟨unique⟩ := target
      exact fun c => ⟨1,unique _ c⟩
abbrev SineWeakEquivalence := p236_l07

end Laures.ABasicCourseInTopology.Chapter11
