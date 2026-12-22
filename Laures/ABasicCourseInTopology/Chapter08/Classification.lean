import Laures.ABasicCourseInTopology.Chapter08.Realization

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory Set Topology Chapter07
open scoped unitInterval
universe u
variable {B : Type u} [TopologicalSpace B] [LocallyPathConnectedSpace B]
  (system : LocalSystem.{u,u} B) (semilocal : Semilocal B) {a b : B}

def Reads (p : Path a b) :=
  ∀ x : SystemFiber system a, (p180_l15 system semilocal).covering.monodromy (.mk p) (p180_l17 system a x) =
    p180_l17 system b (transportPath system p x)

theorem p180_l22 (p : Path a b) {U : Set B} (openDomain : IsOpen U) (pathConnected : IsPathConnected U)
    (pathIndependent : Flat U) (pathInside : Inside U p) : Reads system semilocal p := by
  intro x
  have startInDomain : a ∈ U := by simpa using pathInside 0
  have endInDomain : b ∈ U := by simpa using pathInside 1
  let chart := p180_l06 system pathConnected startInDomain openDomain pathIndependent
  let liftedPath : Path (Total.mk a x : Total system) (Total.mk b (transportPath system p x)) := {
    toFun t := chart.branch x ⟨p t,pathInside t⟩
    continuous_toFun := (chart.continuousBranch x).comp (p.continuous.subtype_mk pathInside)
    source' := by
      rw [show (⟨p 0,pathInside 0⟩ : U) = ⟨a,startInDomain⟩ from Subtype.ext p.source]
      let joiningPath := pathConnected.joinedIn a startInDomain a startInDomain
      exact congrArg (Total.mk a) ((congrFun
        (transportHomotopic system (pathIndependent joiningPath.somePath (Path.refl a) joiningPath.somePath_mem (fun _ => startInDomain))) x).trans
        (transportConstant system x))
    target' := by
      rw [show (⟨p 1,pathInside 1⟩ : U) = ⟨b,endInDomain⟩ from Subtype.ext p.target]
      let joiningPath := pathConnected.joinedIn a startInDomain b endInDomain
      exact congrArg (Total.mk b) (congrFun (transportHomotopic system (pathIndependent joiningPath.somePath p joiningPath.somePath_mem pathInside)) x) }
  exact (p180_l15 system semilocal).covering.monodromy_eq_of_map_eq (.mk liftedPath) rfl
abbrev LiftInsideChart := @p180_l22

theorem p180_l20 (p : Path a b) : Reads system semilocal p := by
  choose domains containsCenter openDomains connectedDomains pathIndependent using p179_l08.mp semilocal
  obtain ⟨mesh,startsAtZero,monotoneMesh,endsAtOne,subordinate⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun x => (openDomains x).preimage p.continuous)
    (fun s _ => mem_iUnion.mpr ⟨p s,containsCenter _⟩)
  have fullSubpath : Reads system semilocal (p.subpath 0 1) := by
    apply mesh_induction startsAtZero monotoneMesh endsAtOne (fun i j => Reads system semilocal (p.subpath i j)) _ _ _ zero_le_one
    · intro i
      rw [Path.subpath_self]
      exact p180_l22 system semilocal _ (openDomains _) (connectedDomains _) (pathIndependent _) (fun _ => containsCenter _)
    · intro i j k _ _ firstSegment secondSegment x
      have concatenation := Path.Homotopic.Quotient.eq.mpr
        (show ((p.subpath i j).trans (p.subpath j k)).Homotopic (p.subpath i k) from
          ⟨Path.Homotopy.subpathTransSubpath p i j k⟩)
      rw [← concatenation,Path.Homotopic.Quotient.mk_trans,IsCoveringMap.monodromy_trans_apply,
        firstSegment x,secondSegment _,← transportConcatenation,transportHomotopic system (Path.Homotopic.Quotient.eq.mp concatenation)]
    · intro n i j leftBound ordered rightBound
      obtain ⟨x,containsSegment⟩ := subordinate n
      exact p180_l22 system semilocal _ (openDomains x) (connectedDomains x) (pathIndependent x) (fun l =>
        containsSegment ⟨leftBound.trans (Icc.le_convexComb ordered l),
          (Icc.convexComb_le ordered l).trans rightBound⟩)
  rw [Path.subpath_zero_one] at fullSubpath
  have castBack {x y : B} (startEq : x = a) (endEq : y = b) :
      Reads system semilocal (p.cast startEq endEq) → Reads system semilocal p := by
    subst x; subst y; exact id
  exact castBack p.source p.target fullSubpath
abbrev RecoverAllTransports := @p180_l20

def p180_l16 : system ≅ CoveringTransportFunctor (p180_l15 system semilocal).covering :=
  NatIso.ofComponents (fun b => (p180_l17 system b.as).toIso) (by
    rintro ⟨a⟩ ⟨b⟩ ⟨p⟩
    exact ConcreteCategory.hom_ext _ _ fun x => (p180_l20 system semilocal p x).symm)
abbrev RecoveredSystem := @p180_l16

theorem theorem_8_4_6 (semilocal : Semilocal B) : (Monodromy.{u,u} B).IsEquivalence :=
  ⟨remark_8_4_1 B,⟨fun {P Q} => (corollary_8_4_3 B P Q).2⟩,
    ⟨fun system => ⟨p180_l15 system semilocal,⟨(p180_l16 system semilocal).symm⟩⟩⟩⟩
abbrev ClassifyByTransport := @theorem_8_4_6

def p180_l26 (semilocal : Semilocal B) : LocalSystem.{u,u} B ⥤ Cover.{u,u} B :=
  letI := theorem_8_4_6 semilocal
  (Monodromy B).inv
abbrev InverseClassification := @p180_l26

abbrev Actions (G : Type u) [Group G] := SingleObj G ⥤ Type u

abbrev restrictAt (b : B) : LocalSystem.{u,u} B ⥤ Actions (FundamentalGroup B b) :=
  (Functor.whiskeringLeft _ _ _).obj (includePoint b)

omit [LocallyPathConnectedSpace B] in
theorem p181_l10 [PathConnectedSpace B] (b : B) : (restrictAt b).IsEquivalence := by
  letI : (includePoint b).IsEquivalence :=
    ⟨⟨fun {x y} => (p142_l04 b).1 x y |>.1⟩,⟨fun {x y} => ((p142_l04 b).1 x y).2⟩,
      (p142_l04 b).2.mpr PathConnectedSpace.joined⟩
  unfold restrictAt
  infer_instance
abbrev RestrictToOnePoint := @p181_l10

abbrev fiberAt (b : B) := Monodromy B ⋙ restrictAt b
theorem corollary_8_5_1 [ConnectedSpace B] (semilocal : Semilocal B) (b : B) :
    (fiberAt b).IsEquivalence := by
  letI : PathConnectedSpace B := .of_locallyPathConnectedSpace
  letI := p181_l10 b
  letI := theorem_8_4_6 semilocal
  unfold fiberAt
  infer_instance
abbrev ClassifyByFiber := @corollary_8_5_1

theorem p181_l28 [ConnectedSpace B] (P : Cover.{u,u} B) (b : B) :
    ConnectedSpace P.total ↔ Nonempty (Fiber P.p b) ∧
      ∀ x transportedPoint : Fiber P.p b, ∃ g : FundamentalGroup B b, P.covering.monodromy g x = transportedPoint := by
  letI := p177_l30 P.covering
  letI : PathConnectedSpace B := .of_locallyPathConnectedSpace
  rw [← pathConnectedSpace_iff_connectedSpace]
  constructor
  · intro connectedTotal
    obtain ⟨x,projectsToBase⟩ := surjectiveOfPathConnectedBase P.covering b
    exact ⟨⟨⟨x,projectsToBase⟩⟩,fun x transportedPoint => (theorem_8_3_5_orbit P.covering x transportedPoint).mpr
      (PathConnectedSpace.joined _ _)⟩
  rintro ⟨⟨z⟩,transitive⟩
  have joinToChosenPoint (x : P.total) : Joined x z.val := by
    let basePath := (PathConnectedSpace.joined (P.p x) b).somePath
    let transportedPoint := P.covering.monodromy (.mk basePath) ⟨x,rfl⟩
    obtain ⟨liftedPath⟩ := P.covering.liftPathQuotient (.mk basePath) ⟨x,rfl⟩
    exact (show Joined x transportedPoint.val from ⟨liftedPath⟩).trans
      ((theorem_8_3_5_orbit P.covering transportedPoint z).mp (transitive transportedPoint z))
  exact ⟨⟨z.val⟩,fun x transportedPoint => (joinToChosenPoint x).trans (joinToChosenPoint transportedPoint).symm⟩
abbrev ConnectedIffTransitive := @p181_l28

end Laures.ABasicCourseInTopology.Chapter08
