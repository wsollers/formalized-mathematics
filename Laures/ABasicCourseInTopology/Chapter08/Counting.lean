import Laures.ABasicCourseInTopology.Chapter08.Pointed
import Laures.ABasicCourseInTopology.Chapter08.Universal
import Laures.ABasicCourseInTopology.Chapter08.Operations
import Laures.ABasicCourseInTopology.Chapter07.SurfaceWords
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory Chapter02 Chapter06 Chapter07 Set
open scoped Topology
universe u
variable {G : Type u} [Group G] {H K : Subgroup G}

abbrev cosetPoint (H : Subgroup G) : G ⧸ H := QuotientGroup.mk 1

lemma cosetMapFormula (f : cosets H ⟶ cosets K) (g : G) :
    let image : G ⧸ K := f.app (SingleObj.star G) (cosetPoint H)
    f.app (SingleObj.star G) (QuotientGroup.mk g) = g • image := by
  let cosetMap (q : G ⧸ H) : G ⧸ K := f.app (SingleObj.star G) q
  have naturality := ConcreteCategory.congr_hom
    (f.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g) (cosetPoint H)
  change cosetMap (QuotientGroup.mk (g*1)) = g • cosetMap (cosetPoint H) at naturality
  rw [mul_one] at naturality
  exact naturality

private lemma cosetAction [K.Normal] (g : G) (point : G ⧸ K) :
    g • point = QuotientGroup.mk' K g * point := by
  obtain ⟨representative,rfl⟩ := QuotientGroup.mk_surjective point
  rfl

theorem cosetMapInclusion [K.Normal] (f : cosets H ⟶ cosets K) : H ≤ K := by
  intro g member
  have same : (QuotientGroup.mk g : G ⧸ H) = cosetPoint H :=
    (QuotientGroup.eq.mpr (by simpa using member)).symm
  let image : G ⧸ K := f.app (SingleObj.star G) (cosetPoint H)
  have fixed : g • image = image :=
    (cosetMapFormula f g).symm.trans (congrArg (f.app (SingleObj.star G)) same)
  rw [cosetAction] at fixed
  have trivialImage : QuotientGroup.mk' K g = 1 :=
    mul_right_cancel (fixed.trans (one_mul image).symm)
  exact (QuotientGroup.eq_one_iff (N := K) g).mp trivialImage

def cosetMaps [K.Normal] (inclusion : H ≤ K) : (cosets H ⟶ cosets K) ≃ G ⧸ K where
  toFun f := f.app (SingleObj.star G) (cosetPoint H)
  invFun point := SingleObj.natTrans (F := cosets H) (G := cosets K)
    (↾fun q : G ⧸ H => Subgroup.quotientMapOfLE inclusion q * point) (by
      intro g
      refine ConcreteCategory.hom_ext _ _ fun q => ?_
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk' K (g*a) * point = g • (QuotientGroup.mk' K a * point)
      rw [map_mul,mul_assoc,cosetAction])
  left_inv f := by
    refine NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun q => ?_)
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    let image : G ⧸ K := f.app (SingleObj.star G) (cosetPoint H)
    exact (cosetAction g image).symm.trans (cosetMapFormula f g).symm
  right_inv point := one_mul point

theorem p182_l23 [K.Normal] :
    (Nonempty (cosets H ⟶ cosets K) ↔ H ≤ K) ∧
    (∀ inclusion : H ≤ K, Nat.card (cosets H ⟶ cosets K) = K.index) :=
  ⟨⟨fun ⟨f⟩ => cosetMapInclusion f,
    fun inclusion => ⟨(cosetMaps inclusion).symm (cosetPoint K)⟩⟩,
    fun inclusion => Nat.card_congr (cosetMaps inclusion)⟩
abbrev NormalTargetMapCount := @p182_l23

theorem example_8_5_4_involution (orderTwo : Nat.card G = 2) :
    (∀ L : Subgroup G, L = ⊥ ∨ L = ⊤) ∧
    Nat.card (cosets (⊥ : Subgroup G) ⟶ cosets (⊥ : Subgroup G)) = 2 ∧
    Nat.card (cosets (⊥ : Subgroup G) ⟶ cosets (⊤ : Subgroup G)) = 1 ∧
    IsEmpty (cosets (⊤ : Subgroup G) ⟶ cosets (⊥ : Subgroup G)) ∧
    Nat.card (cosets (⊤ : Subgroup G) ⟶ cosets (⊤ : Subgroup G)) = 1 := by
  letI : Fact (Nat.card G).Prime := ⟨orderTwo.symm ▸ Nat.prime_two⟩
  letI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨fun subgroup => subgroup.eq_bot_or_eq_top_of_prime_card,
    (p182_l23.2 le_rfl).trans (by simp [orderTwo]),
    (p182_l23.2 bot_le).trans (by simp),
    ⟨fun f => top_ne_bot (le_antisymm (cosetMapInclusion f) bot_le)⟩,
    (p182_l23.2 le_rfl).trans (by simp)⟩
abbrev OrderTwoOrbitCategory := @example_8_5_4_involution

variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}

theorem universalImpliesSemilocal [LocallyPathConnectedSpace B] (universal : Universal p)
    (surjective : Function.Surjective p) : Semilocal B := by
  letI := universal.2
  intro b
  obtain ⟨x,projects⟩ := surjective b
  let localHomeomorphism := universal.1.isLocalHomeomorph
  let branch := localHomeomorphism.localInverseAt x
  obtain ⟨U,⟨openSet,contains,pathConnected⟩,inside⟩ :=
    (isOpen_isPathConnected_basis b).mem_iff.mp
      (branch.open_source.mem_nhds (projects ▸ localHomeomorphism.apply_self_mem_localInverseAt_source))
  refine ⟨U,contains,openSet,pathConnected,fun {y} loop loopInside => ?_⟩
  let lifted : Path (branch y) (branch y) := {
    toFun := branch ∘ loop
    continuous_toFun := branch.continuousOn.comp_continuous loop.continuous
      (fun t => inside (loopInside t))
    source' := congrArg branch loop.source
    target' := congrArg branch loop.target }
  have projectsAtPoint : p (branch y) = y :=
    localHomeomorphism.apply_localInverseAt_of_mem (inside (by simpa using loopInside 0))
  have contraction := (SimplyConnectedSpace.paths_homotopic lifted (Path.refl _)).map
    (⟨p,universal.1.continuous⟩ : C(X,B))
  have projectsLoop : ((lifted.map universal.1.continuous).cast
      projectsAtPoint.symm projectsAtPoint.symm) = loop := by
    ext t
    exact localHomeomorphism.apply_localInverseAt_of_mem (inside (loopInside t))
  have projectsConstant : (((Path.refl (branch y)).map universal.1.continuous).cast
      projectsAtPoint.symm projectsAtPoint.symm) = Path.refl y := by
    ext; exact projectsAtPoint
  rw [← projectsLoop,← projectsConstant]
  exact contraction.pathCast _ _

theorem sphereLocalPaths (n : ℕ) : LocallyPathConnectedSpace ↥(UnitSphere n) := by
  rw [show UnitSphere n = Metric.sphere (0 : Rn (n+1)) 1 by
    ext; simp [UnitSphere,p032_l11,Metric.mem_sphere]]
  apply p118_l17 (n := n)
  intro point
  obtain ⟨north,south,different⟩ := poles n
  obtain ⟨pole,distinct⟩ : ∃ pole : Round n, point ≠ pole := by
    by_cases atNorth : point = north
    · exact ⟨south,atNorth.symm ▸ different⟩
    exact ⟨north,atNorth⟩
  exact ⟨omitted pole,isClosed_singleton.isOpen_compl.mem_nhds distinct,univ,isOpen_univ,
    ⟨(sphereChart pole).trans (Homeomorph.Set.univ _).symm⟩⟩

theorem projectiveLocalPaths (n : ℕ) : LocallyPathConnectedSpace (RealProjective n) := by
  letI := sphereLocalPaths n
  exact (example_2_4_12 n).2.locallyPathConnectedSpace

theorem projectivePaths (n : ℕ) (dimension : 2 ≤ n) : PathConnectedSpace (RealProjective n) := by
  letI := theorem_7_2_8 n dimension
  exact (example_2_4_12 n).2.surjective.pathConnectedSpace (example_2_4_12 n).2.continuous

def example_8_5_4_projective (n : ℕ) (dimension : 2 ≤ n) (point : RealProjective n) :
    FundamentalGroup (RealProjective n) point ≃* Parity := by
  letI := projectivePaths n dimension
  let universal := example_8_5_12_projective n dimension
  have transport := (remark_8_5_10 universal.1).mp universal.2 point
  let baseLift := Classical.choice transport.1
  have uniqueTransport := transport.2 baseLift
  let orbit := fun g : FundamentalGroup (RealProjective n) point => universal.1.monodromy g baseLift
  have bijective : Function.Bijective orbit :=
    ⟨fun g k equal => (uniqueTransport (orbit k)).unique equal rfl,
      fun y => (uniqueTransport y).exists⟩
  have orderTwo := (Nat.card_congr (Equiv.ofBijective orbit bijective)).trans
    ((example_8_1_3_projective n).2 point)
  have paritySize : Nat.card Parity = 2 := by rw [Nat.card_eq_fintype_card]; decide
  exact mulEquivOfPrimeCardEq orderTwo paritySize
abbrev ProjectiveLoopGroup := example_8_5_4_projective

abbrev PlanePair := RealProjective 2 × RealProjective 2
abbrev KleinFour := Parity × Parity

theorem planePairLocalPaths : LocallyPathConnectedSpace PlanePair := by
  letI := projectiveLocalPaths 2
  apply p118_l12.mpr
  rintro ⟨x,y⟩ W neighborhood
  obtain ⟨U,leftNeighborhood,V,rightNeighborhood,rectangle⟩ := mem_nhds_prod_iff.mp neighborhood
  obtain ⟨A,aroundX,joinedLeft,insideLeft⟩ := p118_l12.mp (projectiveLocalPaths 2) x U leftNeighborhood
  obtain ⟨D,aroundY,joinedRight,insideRight⟩ := p118_l12.mp (projectiveLocalPaths 2) y V rightNeighborhood
  exact ⟨A ×ˢ D,mem_nhds_prod_iff.mpr ⟨A,aroundX,D,aroundY,Subset.rfl⟩,joinedLeft.prod joinedRight,
    fun _ member => rectangle ⟨insideLeft member.1,insideRight member.2⟩⟩

def planePairLoops (point : PlanePair) : FundamentalGroup PlanePair point ≃* KleinFour :=
  (p155_l11 point.1 point.2).trans ((example_8_5_4_projective 2 le_rfl point.1).prodCongr
    (example_8_5_4_projective 2 le_rfl point.2))

theorem planePairSemilocal : Semilocal PlanePair := by
  letI := planePairLocalPaths
  letI := theorem_7_2_8 2 le_rfl
  let spherePair := ↥(UnitSphere 2) × ↥(UnitSphere 2)
  let projection := Prod.map (sphereLine 2) (sphereLine 2)
  have contractLoops : SimplyConnectedSpace spherePair := by
    apply p142_l20.mpr
    let point := Classical.arbitrary spherePair
    exact ⟨PathConnectedSpace.joined,point,⟨fun g k =>
      (p155_l11 point.1 point.2).injective (Subsingleton.elim _ _)⟩⟩
  exact universalImpliesSemilocal (p := projection)
    ⟨remark_8_1_7_prod (example_8_1_3_projective 2).1 (example_8_1_3_projective 2).1,
      contractLoops⟩ ((example_2_4_12 2).2.surjective.prodMap (example_2_4_12 2).2.surjective)

-- Membership of the three nonidentity elements determines a subgroup.
def subgroupCode (L : Subgroup KleinFour) : Bool × Bool × Bool := by
  classical
  let odd : Parity := Multiplicative.ofAdd 1
  exact (decide ((odd,1) ∈ L),decide ((1,odd) ∈ L),decide ((odd,odd) ∈ L))

theorem fiveSubgroups : Nat.card (Subgroup KleinFour) = 5 := by
  classical
  let odd : Parity := Multiplicative.ofAdd 1
  let first : KleinFour := (odd,1)
  let second : KleinFour := (1,odd)
  let diagonal : KleinFour := (odd,odd)
  let codes := {t : Bool × Bool × Bool //
    (t.1 → t.2.1 → t.2.2) ∧ (t.1 → t.2.2 → t.2.1) ∧ (t.2.1 → t.2.2 → t.1)}
  let encode (L : Subgroup KleinFour) : codes := ⟨subgroupCode L,by
    simp only [subgroupCode,decide_eq_true_eq]
    have closedUnderProduct {a b result : KleinFour} (product : a * b = result)
        (left : a ∈ L) (right : b ∈ L) : result ∈ L := by
      rw [← product]
      exact L.mul_mem left right
    exact ⟨closedUnderProduct (show first * second = diagonal by decide),
      closedUnderProduct (show first * diagonal = second by decide),
      closedUnderProduct (show second * diagonal = first by decide)⟩⟩
  have injective : Function.Injective encode := by
    intro L M equal
    have same : subgroupCode L = subgroupCode M := congrArg Subtype.val equal
    simp [subgroupCode] at same
    ext g
    have casesOfPoint : ∀ x : KleinFour, x = 1 ∨ x = first ∨ x = second ∨ x = diagonal := by decide
    rcases casesOfPoint g with rfl|rfl|rfl|rfl
    · simp
    · exact same.1
    · exact same.2.1
    · exact same.2.2
  have surjective : Function.Surjective encode := by
    rintro ⟨⟨a,b,c⟩,closed⟩
    cases a <;> cases b <;> cases c <;> simp at closed
    · exact ⟨⊥,Subtype.ext (by simp [encode,subgroupCode,Prod.ext_iff] <;> decide)⟩
    · exact ⟨(MonoidHom.fst Parity Parity / MonoidHom.snd Parity Parity).ker,
        Subtype.ext (by simp [encode,subgroupCode,Prod.ext_iff,MonoidHom.mem_ker] <;> decide)⟩
    · exact ⟨(MonoidHom.fst Parity Parity).ker,
        Subtype.ext (by simp [encode,subgroupCode,Prod.ext_iff,MonoidHom.mem_ker] <;> decide)⟩
    · exact ⟨(MonoidHom.snd Parity Parity).ker,
        Subtype.ext (by simp [encode,subgroupCode,Prod.ext_iff,MonoidHom.mem_ker] <;> decide)⟩
    · exact ⟨⊤,Subtype.ext (by simp [encode,subgroupCode])⟩
  rw [Nat.card_congr (Equiv.ofBijective encode ⟨injective,surjective⟩),Nat.card_eq_fintype_card]
  decide

theorem exercise_8_4_143_classes (point : PlanePair) :
    ∃ classification : ConnectedCovers PlanePair ≌ OrbitCategory (FundamentalGroup PlanePair point),
      Nat.card (Subgroup (FundamentalGroup PlanePair point)) = 5 ∧
      ∀ H K : OrbitCategory (FundamentalGroup PlanePair point), Nonempty (H ≅ K) ↔ H = K := by
  letI := planePairLocalPaths
  letI := projectivePaths 2 le_rfl
  let loops := planePairLoops point
  letI : CommGroup (FundamentalGroup PlanePair point) :=
    MonoidHom.commGroupOfInjective loops.toMonoidHom loops.injective
  refine ⟨corollary_8_5_3 planePairSemilocal point,
    (Nat.card_congr loops.mapSubgroup.toEquiv).trans fiveSubgroups,fun H K => ?_⟩
  constructor
  · rintro ⟨iso⟩
    let source : Subgroup (FundamentalGroup PlanePair point) := H
    let target : Subgroup (FundamentalGroup PlanePair point) := K
    have forward : source ≤ target := cosetMapInclusion iso.hom.hom
    have backward : target ≤ source := cosetMapInclusion iso.inv.hom
    change source = target
    exact le_antisymm forward backward
  rintro rfl; exact ⟨Iso.refl _⟩
abbrev FivePlanePairCovers := exercise_8_4_143_classes

theorem exercise_8_4_143_maps (point : PlanePair)
    (H K : Subgroup (FundamentalGroup PlanePair point)) :
    (Nonempty (cosets H ⟶ cosets K) ↔ H ≤ K) ∧
    (H ≤ K → Nat.card (cosets H ⟶ cosets K) * Nat.card K = 4) := by
  let loops := planePairLoops point
  letI : CommGroup (FundamentalGroup PlanePair point) :=
    MonoidHom.commGroupOfInjective loops.toMonoidHom loops.injective
  refine ⟨p182_l23.1,fun inclusion => ?_⟩
  have groupSize : Nat.card KleinFour = 4 := by rw [Nat.card_eq_fintype_card]; decide
  exact (congrArg (· * Nat.card K) (p182_l23.2 inclusion)).trans
    (K.index_mul_card.trans ((Nat.card_congr loops.toEquiv).trans groupSize))
abbrev PlanePairMorphismCount := exercise_8_4_143_maps

end Laures.ABasicCourseInTopology.Chapter08
