import Laures.ABasicCourseInTopology.Chapter08.Regularity
import Laures.ABasicCourseInTopology.Chapter08.Classification
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.CategoryTheory.Yoneda

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory Topology Chapter06 Chapter07
universe u v
variable {B : Type u} [TopologicalSpace B] {X : Type v} [TopologicalSpace X] {p : X → B}

def definition_8_5_11 (p : X → B) := Covering p ∧ SimplyConnectedSpace X
abbrev Universal := @definition_8_5_11

theorem example_8_5_12_exp : Universal Wrap := ⟨figure_6_6,inferInstance⟩
abbrev UniversalCircle := example_8_5_12_exp

theorem example_8_5_12_projective (n : ℕ) (d : 2 ≤ n) : Universal (Chapter02.sphereLine n) :=
  ⟨(example_8_1_3_projective n).1,theorem_7_2_8 n d⟩
abbrev UniversalProjective := example_8_5_12_projective

theorem remark_8_5_10 (coveringMap : Covering p) [PathConnectedSpace B] :
    SimplyConnectedSpace X ↔ ∀ b, Nonempty (Fiber p b) ∧
      ∀ x y : Fiber p b, ∃! g : FundamentalGroup B b, coveringMap.monodromy g x = y := by
  constructor
  · intro criterion b
    obtain ⟨z,overBase⟩ := surjectiveOfPathConnectedBase coveringMap b
    refine ⟨⟨⟨z,overBase⟩⟩,fun x y => ?_⟩
    obtain ⟨g,transportsToTarget⟩ := (theorem_8_3_5_orbit coveringMap x y).mpr (PathConnectedSpace.joined _ _)
    refine ⟨g,transportsToTarget,fun k otherTransport => ?_⟩
    letI := coveringMap.fundamentalGroupMulAction b
    have differenceInImage : g⁻¹ * k ∈ imageAt coveringMap x := by
      rw [theorem_8_3_5_stabilizer,MulAction.mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
      exact otherTransport.trans transportsToTarget.symm
    obtain ⟨l,imageEquation⟩ := differenceInImage
    rw [Subsingleton.elim l 1,map_one] at imageEquation
    exact (inv_mul_eq_one.mp imageEquation.symm).symm
  intro criterion
  obtain ⟨x⟩ := (criterion (Classical.arbitrary B)).1
  apply p142_l20.mpr
  refine ⟨?_,x.val,⟨fun g k => theorem_8_3_5_injective coveringMap x.val ?_⟩⟩
  · intro u v
    let a := (PathConnectedSpace.joined (p u) (p v)).somePath
    let y := coveringMap.monodromy (.mk a) ⟨u,rfl⟩
    obtain ⟨l⟩ := coveringMap.liftPathQuotient (.mk a) ⟨u,rfl⟩
    exact (show Joined u y.val from ⟨l⟩).trans
      ((theorem_8_3_5_orbit coveringMap y ⟨v,rfl⟩).mp ((criterion _).2 y ⟨v,rfl⟩).exists)
  · exact ((criterion (p x.val)).2 ⟨x.val,rfl⟩ ⟨x.val,rfl⟩).unique
      (coveringMap.monodromy_map g) (coveringMap.monodromy_map k)
abbrev SimplyConnectedIffSimplyTransitive := @remark_8_5_10

def p184_l36 (b : B) : LocalSystem.{u,u} B :=
  coyoneda.obj (Opposite.op (FundamentalGroupoid.mk b))
abbrev PathsFromPoint := @p184_l36

variable [LocallyPathConnectedSpace B]

theorem p184_l34 [ConnectedSpace B] (semilocal : Semilocal B) (b : B) :
    Universal (p180_l15 (p184_l36 b) semilocal).p := by
  letI : PathConnectedSpace B := .of_locallyPathConnectedSpace
  let pathSystem := p184_l36 b
  let pathCover := p180_l15 pathSystem semilocal
  refine ⟨pathCover.covering,(remark_8_5_10 pathCover.covering).mpr fun c => ?_⟩
  let identifyFiber := p180_l17 pathSystem c
  refine ⟨⟨identifyFiber ⟦(PathConnectedSpace.joined b c).somePath⟧⟩,fun x y => ?_⟩
  obtain ⟨u,rfl⟩ := identifyFiber.surjective x
  obtain ⟨v,rfl⟩ := identifyFiber.surjective y
  change FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c at u v
  have transportFormula (g : FundamentalGroup B c) : pathCover.covering.monodromy g (identifyFiber u) = identifyFiber (u ≫ g) :=
    (ConcreteCategory.congr_hom ((p180_l16 pathSystem semilocal).hom.naturality
      (X := ⟨c⟩) (Y := ⟨c⟩) g) u).symm
  let connectingLoop := FundamentalGroup.fromArrow (inv u ≫ v)
  refine ⟨connectingLoop,?_,fun g transportEquation => ?_⟩
  · refine (transportFormula connectingLoop).trans ?_
    change identifyFiber (u ≫ inv u ≫ v) = identifyFiber v
    simp
  have sameEndpoint := (transportFormula g).symm.trans transportEquation
  apply (cancel_epi u).mp
  exact (identifyFiber.injective sameEndpoint).trans (by simp [connectingLoop,FundamentalGroup.fromArrow])
abbrev UniversalFromPaths := @p184_l34

theorem example_8_5_4_simply [SimplyConnectedSpace B] [ConnectedSpace X]
    (coveringMap : Covering p) : IsHomeomorph p := by
  letI := p177_l30 coveringMap
  letI : PathConnectedSpace X := .of_locallyPathConnectedSpace
  exact exercise_8_2_136 coveringMap
abbrev OnlyTrivialConnectedCover := @example_8_5_4_simply

lemma semilocalUpstairs (coveringMap : Covering p) (semilocal : Semilocal B) : Semilocal X := by
  letI := p177_l30 coveringMap
  intro x
  obtain ⟨U,containsImage,openDomain,_,contractLoop⟩ := semilocal (p x)
  obtain ⟨V,⟨openPatch,containsPoint,joinedPatch⟩,projectsInside⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.mp
      ((openDomain.preimage coveringMap.continuous).mem_nhds containsImage)
  refine ⟨V,containsPoint,openPatch,joinedPatch,fun {y} loop inside => ?_⟩
  apply Path.Homotopic.Quotient.eq.mp
  apply coveringMap.injective_path_homotopic_map y y
  exact Path.Homotopic.Quotient.eq.mpr
    (contractLoop (loop.map coveringMap.continuous) (fun t => projectsInside (inside t)))

theorem p184_l40_connected (coveringMap : Covering p) (semilocal : Semilocal B) :
    SimplyConnectedSpace X ↔ ConnectedSpace X ∧
      ∀ (Y : Type v) [TopologicalSpace Y] [ConnectedSpace Y] (q : Y → X),
        Covering q → IsHomeomorph q := by
  letI := p177_l30 coveringMap
  constructor
  · intro simplyConnected
    exact ⟨inferInstance,fun _ _ _ _ cover => example_8_5_4_simply cover⟩
  rintro ⟨connected,allTrivial⟩
  let basepoint := Classical.arbitrary X
  let upstairs := semilocalUpstairs coveringMap semilocal
  let universal := p180_l15 (p184_l36 basepoint) upstairs
  letI : SimplyConnectedSpace universal.total := (p184_l34 upstairs basepoint).2
  have trivial := allTrivial universal.total universal.p universal.covering
  exact (trivial.homeomorph _).symm.toHomotopyEquiv.simplyConnectedSpace
abbrev SimplyConnectedByConnectedCovers := @p184_l40_connected

-- Trivial means isomorphic to a product with a discrete fibre, as in the definition of a covering.
def GloballyTrivial {Y : Type*} [TopologicalSpace Y] (q : Y → X) : Prop :=
  ∃ (F : Type v) (_ : TopologicalSpace F) (_ : DiscreteTopology F) (e : X × F ≃ₜ Y),
    ∀ z, q (e z) = z.1

omit [LocallyPathConnectedSpace B] in
lemma clopenInclusionCovers {s : Set X} (clopen : IsClopen s) : Covering (Subtype.val : s → X) := by
  let sheets : Sheets (Subtype.val : s → X) s Unit := {
    branch := fun _ u => u
    continuousBranch := fun _ => continuous_id
    openBranch := fun _ => IsOpenMap.id
    over := fun _ _ => rfl
    unique := fun _ _ overBase => ⟨(),Subtype.ext overBase.symm,fun _ _ => rfl⟩ }
  intro x
  by_cases inside : x ∈ s
  · exact sheets.even clopen.isOpen continuous_subtype_val inside
  · exact (IsEvenlyCovered.of_preimage_eq_empty (I := Empty) (clopen.compl.isOpen.mem_nhds inside)
      (Set.eq_empty_of_forall_notMem fun z outside => outside z.property)).to_isEvenlyCovered_preimage

omit [LocallyPathConnectedSpace B] in
lemma trivialOverSimplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {Y : Type v} [TopologicalSpace Y] {q : Y → X} (cover : Covering q) : GloballyTrivial q := by
  let base := Classical.arbitrary X
  have lifts (x : X) (y : Y) (over : q y = x) :=
    cover.existsUnique_continuousMap_lifts (ContinuousMap.id X) x y over
  choose branch marked unique using fun y : Fiber q base => lifts base y.val y.property
  letI : DiscreteTopology (Fiber q base) := (cover base).1
  let total : X × Fiber q base → Y := fun z => branch z.2 z.1
  have continuousTotal : Continuous total :=
    continuous_prod_of_discrete_right.mpr fun y => (branch y).continuous
  have over (z) : q (total z) = z.1 := congrFun (marked z.2).2 z.1
  have localHomeo : IsLocalHomeomorph total := IsLocalHomeomorph.of_comp
    ((show q ∘ total = Prod.fst from funext over) ▸
      (example_8_1_3_product X (Fiber q base)).isLocalHomeomorph) cover.isLocalHomeomorph continuousTotal
  have bijective : Function.Bijective total := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ same
      obtain rfl : x = x' := (over (x,y)).symm.trans ((congrArg q same).trans (over (x',y')))
      have branches := (lifts x (branch y x) (over (x,y))).unique ⟨rfl,(marked y).2⟩ ⟨same.symm,(marked y').2⟩
      have marks := (marked y).1.symm.trans ((congrArg (fun f => f base) branches).trans (marked y').1)
      exact Prod.ext rfl (Subtype.ext marks)
    · intro z
      obtain ⟨through,⟨atPoint,section'⟩,_⟩ := lifts (q z) z rfl
      let y : Fiber q base := ⟨through base,congrFun section' base⟩
      have same := unique y through ⟨rfl,section'⟩
      exact ⟨(q z,y),(congrArg (fun f => f (q z)) same).symm.trans atPoint⟩
  exact ⟨Fiber q base,inferInstance,inferInstance,
    (Equiv.ofBijective total bijective).toHomeomorphOfContinuousOpen continuousTotal localHomeo.isOpenMap,over⟩

theorem p184_l40 [Nonempty X] (coveringMap : Covering p) (semilocal : Semilocal B) :
    SimplyConnectedSpace X ↔
      ∀ (Y : Type v) [TopologicalSpace Y] (q : Y → X), Covering q → GloballyTrivial q := by
  letI := p177_l30 coveringMap
  constructor
  · exact fun simplyConnected _ _ _ cover => trivialOverSimplyConnected cover
  intro allTrivial
  apply (p184_l40_connected coveringMap semilocal).mpr
  constructor
  · refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr fun s clopen => ?_, toNonempty := inferInstance }
    rcases s.eq_empty_or_nonempty with empty | ⟨x,inside⟩
    · exact Or.inl empty
    obtain ⟨F,_,_,e,over⟩ := allTrivial s Subtype.val (clopenInclusionCovers clopen)
    refine Or.inr (Set.eq_univ_of_forall fun z => ?_)
    have member := (e (z,(e.symm ⟨x,inside⟩).2)).property
    rw [over] at member
    exact member
  · intro Y _ _ q cover
    obtain ⟨F,_,_,e,over⟩ := allTrivial Y q cover
    let y := Classical.arbitrary Y
    let x := Classical.arbitrary X
    letI : Subsingleton F := ⟨fun f g => by
      have same := PreconnectedSpace.constant inferInstance
        (continuous_snd.comp e.symm.continuous) (x := e (x,f)) (y := e (x,g))
      simpa using same⟩
    letI : Unique F := uniqueOfSubsingleton (e.symm y).2
    have projection : q = (Homeomorph.prodUnique X F) ∘ e.symm := funext fun z => by
      simpa using over (e.symm z)
    exact projection ▸ (e.symm.trans (Homeomorph.prodUnique X F)).isHomeomorph
abbrev SimplyConnectedWithoutNontrivialCovers := @p184_l40

variable {P Q R : Cover.{u,u} B}

def theorem_8_5_13 (P Q : Cover.{u,u} B) (simplyConnectedTotal : SimplyConnectedSpace P.total) {b : B}
    (x : Fiber P.p b) : (P ⟶ Q) ≃ Fiber Q.p b := by
  letI := p177_l30 P.covering
  let evaluate (f : OverMap P Q) : Fiber Q.p b := ⟨f.val x.val,(f.property _).trans x.property⟩
  refine Equiv.ofBijective evaluate ⟨fun f g atMark => ?_,fun y => ?_⟩
  · exact Subtype.ext (theorem_8_2_1 Q.covering f.val g.val
      (funext fun z => (f.property z).trans (g.property z).symm) x.val (congrArg Subtype.val atMark))
  · obtain ⟨f,⟨atMark,overBase⟩,_⟩ := Q.covering.existsUnique_continuousMap_lifts ⟨P.p,P.covering.continuous⟩
      x.val y.val (y.property.trans x.property.symm)
    exact ⟨⟨f,congrFun overBase⟩,Subtype.ext atMark⟩
abbrev PointedEvaluation := @theorem_8_5_13

theorem p186_l10 (simplyConnectedTotal : SimplyConnectedSpace P.total) {b : B} (x : Fiber P.p b)
    (f : P ⟶ Q) (g : Q ⟶ R) :
    theorem_8_5_13 P R simplyConnectedTotal x (f ≫ g) =
      onFiber (P := Q) (Q := R) g.val g.property b (theorem_8_5_13 P Q simplyConnectedTotal x f) := Subtype.ext rfl
abbrev EvaluationNatural := @p186_l10

theorem p185_l32 [ConnectedSpace B] (P Q : Cover.{u,u} B)
    (simplyConnectedSource : SimplyConnectedSpace P.total) (simplyConnectedTarget : SimplyConnectedSpace Q.total) : Nonempty (P ≅ Q) := by
  letI : PathConnectedSpace B := .of_locallyPathConnectedSpace
  let b := Classical.arbitrary B
  obtain ⟨x⟩ := ((remark_8_5_10 P.covering).mp simplyConnectedSource b).1
  obtain ⟨y⟩ := ((remark_8_5_10 Q.covering).mp simplyConnectedTarget b).1
  let f := (theorem_8_5_13 P Q simplyConnectedSource x).symm y
  let g := (theorem_8_5_13 Q P simplyConnectedTarget y).symm x
  have forwardAtMark : f.val x.val = y.val := congrArg Subtype.val ((theorem_8_5_13 P Q simplyConnectedSource x).apply_symm_apply y)
  have backwardAtMark : g.val y.val = x.val := congrArg Subtype.val ((theorem_8_5_13 Q P simplyConnectedTarget y).apply_symm_apply x)
  exact ⟨⟨f,g,(theorem_8_5_13 P P simplyConnectedSource x).injective
    (Subtype.ext ((congrArg g.val forwardAtMark).trans backwardAtMark)),(theorem_8_5_13 Q Q simplyConnectedTarget y).injective
    (Subtype.ext ((congrArg f.val backwardAtMark).trans forwardAtMark))⟩⟩
abbrev UniversalCoversIsomorphic := @p185_l32

theorem p185_l34 [ConnectedSpace B] (universal : Universal p) : Regular p := by
  letI := universal.2
  letI := p177_l30 universal.1
  refine ⟨universal.1,inferInstance,fun b x y => deckFromEqualImages universal.1 ?_⟩
  ext g
  have imageTrivial (z : Fiber p b) : g ∈ imageAt universal.1 z ↔ g = 1 := by
    constructor
    · rintro ⟨a,rfl⟩; rw [Subsingleton.elim a 1,map_one]
    · rintro rfl; exact Subgroup.one_mem _
  exact (imageTrivial x).trans (imageTrivial y).symm
abbrev UniversalIsRegular := @p185_l34

theorem deckQuotient [ConnectedSpace B] (universal : Universal p) : IsQuotientCoveringMap p (Deck p) := by
  letI := universal.2
  letI : PathConnectedSpace B := .of_locallyPathConnectedSpace
  refine (isQuotientCoveringMap_iff_isCoveringMap_and p (Deck p)).mpr
    ⟨universal.1,surjectiveOfPathConnectedBase universal.1,inferInstance,theorem_8_5_6_free universal.1,fun {x y} => ?_⟩
  exact ⟨fun e => (p185_l34 universal).2.2 (p y) ⟨y,rfl⟩ ⟨x,e⟩,by
    rintro ⟨g,rfl⟩; exact g.property y⟩

def p187_l09 [ConnectedSpace B] (universal : Universal p) {b : B} (x : Fiber p b) :
    FundamentalGroup B b ≃* Deck p :=
  letI := universal.2
  ((deckQuotient universal).fundamentalGroupEquiv x).trans (MulEquiv.inv' _).symm
abbrev BasedDeckEquivalence := @p187_l09

theorem p187_l22 [ConnectedSpace B] (universal : Universal p) {b : B} (x : Fiber p b)
    (γ : FundamentalGroup B b) :
    ((p187_l09 universal x γ)⁻¹ : Deck p).val x.val = (universal.1.monodromy γ x).val := by
  letI := universal.2
  change (((deckQuotient universal).fundamentalGroupToMulOpposite x γ).unop⁻¹)⁻¹ • x.val = _
  rw [inv_inv]
  exact (deckQuotient universal).unop_fundamentalGroupToMulOpposite_smul
abbrev InverseDeckEndpoint := @p187_l22

end Laures.ABasicCourseInTopology.Chapter08
