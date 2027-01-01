import Kinsey.TopologyOfSurfaces.Chapter09.Associator
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Connected.LocallyPathConnected

namespace Kinsey.TopologyOfSurfaces.Chapter09
open MulOpposite Path.Homotopic.Quotient
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

abbrev definition_9_12 (x : X) := Path x x
abbrev BasedLoop := @definition_9_12

/-- Categorical endomorphism multiplication runs the right factor
first. The opposite group uses traversal order instead. -/
abbrev definition_9_13 (x : X) := (FundamentalGroup X x)ᵐᵒᵖ
abbrev LoopGroup := @definition_9_13

def loopClass (p : BasedLoop x) : definition_9_13 x := op (FundamentalGroup.fromPath (mk p))

theorem p201_l08 (x : X) : Function.Surjective (loopClass (x := x)) ∧
    ∀ p q : BasedLoop x, loopClass p = loopClass q ↔ p.Homotopic q := by
  constructor
  · intro a
    obtain ⟨p,hp⟩ := mk_surjective a.unop.toPath
    exact ⟨p,unop_injective hp⟩
  · intro p q
    exact ⟨fun h => Path.Homotopic.Quotient.exact (congrArg unop h),
      fun h => unop_injective (Path.Homotopic.Quotient.eq.mpr h)⟩
abbrev ClassesArePreciselyHomotopyClasses := @p201_l08

theorem p201_l10 (p q : BasedLoop x) :
    loopClass p * loopClass q = loopClass (p.trans q) ∧
      loopClass p.symm = (loopClass p)⁻¹ ∧ loopClass (Path.refl x) = 1 :=
  ⟨rfl,rfl,rfl⟩
abbrev TraverseLeftLoopFirst := @p201_l10

theorem exercise_9_11 (a b c : definition_9_13 x) :
    a*b*c = a*(b*c) ∧ 1*a = a ∧ a*1 = a ∧ a*a⁻¹ = 1 ∧ a⁻¹*a = 1 := by
  obtain ⟨onto,sound⟩ := p201_l08 x
  obtain ⟨p,rfl⟩ := onto a
  obtain ⟨q,rfl⟩ := onto b
  obtain ⟨r,rfl⟩ := onto c
  exact ⟨(sound _ _).2 (theorem_9_11 p q r).symm,(sound _ _).2 (exercise_9_9_left p),
    (sound _ _).2 (exercise_9_9_right p),(sound _ _).2 (exercise_9_10_out p),
    (sound _ _).2 (exercise_9_10_back p)⟩
abbrev LoopGroupLawsFromPaths := @exercise_9_11

abbrev theorem_9_14 (x : X) : Group (definition_9_13 x) := inferInstance
abbrev FundamentalGroupStructure := @theorem_9_14

theorem p201_l14 (x : X) : ∃! e : definition_9_13 x, ∀ a, e*a = a ∧ a*e = a :=
  ⟨1,fun a => ⟨one_mul a,mul_one a⟩,fun e h => (mul_one e).symm.trans (h 1).1⟩
abbrev UniqueBasedIdentity := @p201_l14

def theorem_9_15_joined (c : Path x y) : definition_9_13 x ≃* definition_9_13 y :=
  MulEquiv.op (FundamentalGroup.fundamentalGroupMulEquivOfPath c)
abbrev ChangeBaseAlongPath := @theorem_9_15_joined

theorem figure_9_14 (c : Path x y) (p : BasedLoop x) :
    theorem_9_15_joined c (loopClass p) = loopClass (c.symm.trans (p.trans c)) :=
  rfl
abbrev ConjugationByConnector := @figure_9_14

theorem p201_l30 (c : Path x y) {p q : BasedLoop x} (h : p.Homotopic q) :
    (c.symm.trans (p.trans c)).Homotopic (c.symm.trans (q.trans c)) :=
  (Path.Homotopic.refl _).hcomp (h.hcomp (.refl _))
abbrev ConjugationWellDefined := @p201_l30

theorem p202_l03 (c : Path x y) (a b : definition_9_13 x) :
    theorem_9_15_joined c (a*b) = theorem_9_15_joined c a * theorem_9_15_joined c b :=
  map_mul _ _ _
abbrev ConjugationPreservesProduct := @p202_l03

theorem p202_l10 (c : Path x y) (p : BasedLoop y) :
    (theorem_9_15_joined c).symm (loopClass p) = loopClass (c.trans (p.trans c.symm)) :=
  rfl
abbrev ReturnAlongReversedConnector := @p202_l10

def theorem_9_15_corrected
    [PathConnectedSpace X] -- added because of Errata Kinsey-001
    (x y : X) :
    definition_9_13 x ≃* definition_9_13 y :=
  theorem_9_15_joined (PathConnectedSpace.somePath x y)
abbrev PathConnectedBasepointIndependence := @theorem_9_15_corrected

def p201_l23 [PreconnectedSpace X] [LocallyPathConnectedSpace X] (x y : X) :
    definition_9_13 x ≃* definition_9_13 y := by
  letI : ConnectedSpace X := { toNonempty := ⟨x⟩ }
  letI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  exact theorem_9_15_corrected x y
abbrev LocallyPathConnectedCase := @p201_l23

abbrev definition_9_16 (f : C(X,Y)) (x : X) : definition_9_13 x →* definition_9_13 (f x) :=
  MonoidHom.op (FundamentalGroup.map f x)
abbrev InducedLoopHomomorphism := @definition_9_16

theorem p202_l16 (f : C(X,Y)) (p : BasedLoop x) :
    definition_9_16 f x (loopClass p) = loopClass (p.map f.continuous) ∧
    Continuous (f ∘ p) ∧ f (p 0) = f x ∧ f (p 1) = f x :=
  ⟨rfl,f.continuous.comp p.continuous,congrArg f p.source,congrArg f p.target⟩
abbrev LoopRepresentativesMapPointwise := @p202_l16

theorem exercise_9_12 (f : C(X,Y)) {p q : BasedLoop x} (h : p.Homotopic q) :
    (p.map f.continuous).Homotopic (q.map f.continuous) := h.map f
abbrev HomotopicLoopsHaveHomotopicImages := @exercise_9_12

theorem exercise_9_13 (f : C(X,Y)) (x : X) :
    definition_9_16 f x 1 = 1 ∧ ∀ a b,
      definition_9_16 f x (a*b) = definition_9_16 f x a * definition_9_16 f x b :=
  ⟨map_one _,map_mul _⟩
abbrev InducedMapIsMultiplicative := @exercise_9_13

abbrev p203_l30 (G : Type) [Group G] := Abelianization G
abbrev ImposeCommutativity := p203_l30

theorem p203_l31 {G A : Type} [Group G] [CommGroup A] (f : G →* A) :
    ∃! g : Abelianization G →* A, ∀ x, g (Abelianization.of x) = f x :=
  ⟨Abelianization.lift f,Abelianization.lift_apply_of f,
    fun g h => MonoidHom.ext fun _ => Abelianization.lift_unique f g h⟩
abbrev UniversalCommutativeQuotient := @p203_l31

def p203_l34 {y : Y} (e : definition_9_13 x ≃* definition_9_13 y) :
    Abelianization (definition_9_13 x) ≃* Abelianization (definition_9_13 y) :=
  e.abelianizationCongr
abbrev TransportAbelianization := @p203_l34

end
end Kinsey.TopologyOfSurfaces.Chapter09
