import Laures.ABasicCourseInTopology.Chapter08.Lifting
import Laures.ABasicCourseInTopology.Chapter07.Torus
import Laures.ABasicCourseInTopology.Chapter07.Spheres
import Laures.ABasicCourseInTopology.Chapter02.Projective

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Topology Chapter02 Chapter06 Chapter07
open scoped unitInterval

structure Flip (X : Type*) [TopologicalSpace X] where
  f : X → X
  continuousFlip : Continuous f
  twice : Function.Involutive f
  free : ∀ x, f x ≠ x

namespace Flip
variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] (involution : Flip X)

def homeo : X ≃ₜ X :=
  ⟨⟨involution.f,involution.f,involution.twice,involution.twice⟩,involution.continuousFlip,involution.continuousFlip⟩

def rel : Setoid X where
  r x y := x = y ∨ x = involution.f y
  iseqv := {
    refl := fun _ => .inl rfl
    symm := by rintro x y (rfl|rfl); exact .inl rfl; exact .inr (involution.twice _).symm
    trans := by
      rintro x y z (rfl|rfl) secondRelation
      · exact secondRelation
      rcases secondRelation with rfl|rfl
      · exact .inr rfl
      · exact .inl (involution.twice _) }

abbrev base := Quotient involution.rel
abbrev π : X → involution.base := Quotient.mk involution.rel

theorem same (x y) : involution.π x = involution.π y ↔ x = y ∨ x = involution.f y := Quotient.eq

variable {p : X → B} (quotientMap : IsQuotientMap p) (fiberCriterion : ∀ x y, p x = p y ↔ x = y ∨ x = involution.f y)
include quotientMap fiberCriterion

theorem openProjection : IsOpenMap p := by
  intro U openSet
  apply quotientMap.isCoinducing.isOpen_preimage.mp
  have saturationFormula : p ⁻¹' (p '' U) = U ∪ involution.f ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,inOpen,sameProjection⟩
      rcases (fiberCriterion y x).mp sameProjection with rfl|rfl
      · exact Or.inl inOpen
      · exact Or.inr inOpen
    · rintro (pointInOpen|flipInOpen)
      · exact ⟨x,pointInOpen,rfl⟩
      · exact ⟨involution.f x,flipInOpen,(fiberCriterion _ _).mpr (.inr rfl)⟩
  rw [saturationFormula]; exact openSet.union (openSet.preimage involution.continuousFlip)

theorem slice {U : Set X} (openSlice : IsOpen U) (avoidsTranslate : ∀ x ∈ U, involution.f x ∉ U) :
    Nonempty (Sheets p (p '' U) Bool) := by
  have restrictedEmbedding : IsOpenEmbedding (U.restrict p) := by
    refine .of_continuous_injective_isOpenMap (quotientMap.continuous.comp continuous_subtype_val)
      (fun x y sameProjection => ?_) ((involution.openProjection quotientMap fiberCriterion).comp openSlice.isOpenMap_subtype_val)
    rcases (fiberCriterion _ _).mp sameProjection with equal|flipped
    · exact Subtype.ext equal
    exact (avoidsTranslate _ y.property (flipped ▸ x.property)).elim
  have rangeFormula : range (U.restrict p) = p '' U := by
    ext y
    exact ⟨fun ⟨x,projects⟩ => ⟨x,x.property,projects⟩,
      fun ⟨x,inSlice,projects⟩ => ⟨⟨x,inSlice⟩,projects⟩⟩
  let sliceChart := restrictedEmbedding.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr rangeFormula)
  let localSection : ↥(p '' U) → X := Subtype.val ∘ sliceChart.symm
  have projects (u) : p (localSection u) = u.val := congrArg Subtype.val (sliceChart.apply_symm_apply u)
  have continuousSection : Continuous localSection := continuous_subtype_val.comp sliceChart.symm.continuous
  have openSection : IsOpenMap localSection := openSlice.isOpenMap_subtype_val.comp sliceChart.symm.isOpenMap
  let branches : Bool → ↥(p '' U) → X := fun i => if i then involution.f ∘ localSection else localSection
  refine ⟨⟨branches,?_,?_,?_,?_⟩⟩
  · rintro (_|_); exact continuousSection; exact involution.continuousFlip.comp continuousSection
  · rintro (_|_); exact openSection; exact involution.homeo.isOpenMap.comp openSection
  · rintro (_|_) u
    · exact projects u
    · exact ((fiberCriterion _ _).mpr (Or.inr rfl)).trans (projects u)
  · intro x u overBase
    rcases (fiberCriterion x (localSection u)).mp (overBase.trans (projects u).symm) with rfl|rfl
    · refine ⟨false,rfl,?_⟩
      rintro (_|_) samePoint; exact rfl; exact (involution.free _ samePoint).elim
    · refine ⟨true,rfl,?_⟩
      rintro (_|_) samePoint; exact (involution.free _ samePoint.symm).elim; exact rfl

theorem double [T2Space X] : Covering p ∧ ∀ b, Nat.card (Fiber p b) = 2 := by
  constructor
  · intro b
    obtain ⟨x,rfl⟩ := quotientMap.surjective b
    obtain ⟨U,V,openLeft,openRight,leftMem,rightMem,disjointOpens⟩ := t2_separation (involution.free x).symm
    have openSlice := openLeft.inter (openRight.preimage involution.continuousFlip)
    obtain ⟨sheets⟩ := involution.slice quotientMap fiberCriterion openSlice
      (fun y pointInSlice flipInSlice => disjoint_left.mp disjointOpens flipInSlice.1 pointInSlice.2)
    exact sheets.even (involution.openProjection quotientMap fiberCriterion _ openSlice) quotientMap.continuous (mem_image_of_mem p ⟨leftMem,rightMem⟩)
  intro b
  obtain ⟨x,rfl⟩ := quotientMap.surjective b
  let labelFiber : Bool → Fiber p (p x) := fun i => if i then
    ⟨involution.f x,(fiberCriterion _ _).mpr (Or.inr rfl)⟩ else ⟨x,rfl⟩
  have labelBijection : Function.Bijective labelFiber := by
    constructor
    · rintro (_|_) (_|_) equalPoints <;> first | rfl |
        exact (involution.free x (congrArg Subtype.val equalPoints)).elim |
        exact (involution.free x (congrArg Subtype.val equalPoints.symm)).elim
    · rintro ⟨y,overBase⟩
      rcases (fiberCriterion y x).mp overBase with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective labelFiber labelBijection)]; simp

omit quotientMap fiberCriterion in
theorem quotient [T2Space X] : Covering involution.π ∧ ∀ b, Nat.card (Fiber involution.π b) = 2 :=
  involution.double isQuotientMap_quotient_mk' involution.same
end Flip

def antipode (n : ℕ) : Flip ↥(UnitSphere n) where
  f x := ⟨-x.val,by change ‖-x.val‖ = 1; rw [norm_neg]; exact x.property⟩
  continuousFlip := continuous_subtype_val.neg.subtype_mk _
  twice x := Subtype.ext (neg_neg _)
  free x e := by
    have fixedVector : -x.val = x.val := congrArg Subtype.val e
    have doubleZero : (2:ℝ) • x.val = 0 := by rw [two_smul]; simpa [fixedVector] using neg_add_cancel x.val
    have nonzeroVector : x.val ≠ 0 := norm_ne_zero_iff.mp ((show ‖x.val‖ = 1 from x.property).trans_ne one_ne_zero)
    exact smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) nonzeroVector doubleZero

theorem lineRel (n : ℕ) (x y : UnitSphere n) :
    sphereLine n x = sphereLine n y ↔ x = y ∨ x = (antipode n).f y := by
  rw [sphereLine,sphereLine,Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a,scalarRelation⟩
    have unitScalar : |a| = 1 := by
      simpa [norm_smul,Real.norm_eq_abs,show ‖y.val‖ = 1 from y.property,
        show ‖x.val‖ = 1 from x.property] using congrArg norm scalarRelation
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp unitScalar with rfl|rfl
    · exact Or.inl (Subtype.ext (by simpa using scalarRelation.symm))
    exact Or.inr (Subtype.ext (show x.val = -y.val by simpa using scalarRelation.symm))
  · rintro (rfl|rfl)
    · exact ⟨1,one_smul _ _⟩
    · exact ⟨-1,neg_one_smul _ _⟩

theorem example_8_1_3_projective (n : ℕ) :
    Covering (sphereLine n) ∧ ∀ b, Nat.card (Fiber (sphereLine n) b) = 2 :=
  (antipode n).double (example_2_4_12 n).2 (lineRel n)
abbrev AntipodalDouble := example_8_1_3_projective

theorem p163_l38 (n : ℕ) (U : Set (UnitSphere n)) (openPatch : IsOpen U)
    (avoidsAntipodes : ∀ x ∈ U, (antipode n).f x ∉ U) :
    sphereLine n ⁻¹' (sphereLine n '' U) = U ∪ (antipode n).f '' U ∧
    Nonempty (Sheets (sphereLine n) (sphereLine n '' U) Bool) := by
  refine ⟨?_,(antipode n).slice (example_2_4_12 n).2 (lineRel n) openPatch avoidsAntipodes⟩
  ext x
  constructor
  · rintro ⟨y,inPatch,sameLine⟩
    exact ((lineRel n x y).mp sameLine.symm).elim (fun k => .inl (k.symm ▸ inPatch))
      (fun k => .inr ⟨y,inPatch,k.symm⟩)
  · rintro (pointInPatch|⟨y,inPatch,rfl⟩)
    · exact ⟨x,pointInPatch,rfl⟩
    · exact ⟨y,inPatch,((lineRel n _ y).mpr (Or.inr rfl)).symm⟩
abbrev TwoAntipodalCharts := p163_l38

def glide : Flip Torus where
  f z := (-z.1,z.2⁻¹)
  continuousFlip := continuous_fst.neg.prodMk continuous_snd.inv
  twice _ := Prod.ext (neg_neg _) (inv_inv _)
  free z e := Circle.neg_ne_self _ (congrArg Prod.fst e)

abbrev Klein := glide.base
abbrev fold : Torus → Klein := glide.π
theorem figure_8_3 : Covering fold ∧ ∀ b, Nat.card (Fiber fold b) = 2 := glide.quotient
abbrev TorusCoversKlein := figure_8_3

def stripFlip : Flip (Circle × I) where
  f z := (-z.1,unitInterval.symm z.2)
  continuousFlip := continuous_fst.neg.prodMk (unitInterval.continuous_symm.comp continuous_snd)
  twice _ := Prod.ext (neg_neg _) (unitInterval.symm_symm _)
  free z e := Circle.neg_ne_self _ (congrArg Prod.fst e)

theorem exercise_8_1_130 :
    Covering stripFlip.π ∧ ∀ b, Nat.card (Fiber stripFlip.π b) = 2 := stripFlip.quotient
abbrev HalfTurnStripQuotient := exercise_8_1_130

def rising : C(I,Torus) := ⟨fun t => (Wrap (t.val/2),Wrap t.val),by fun_prop⟩
def falling : C(I,Torus) := ⟨glide.f ∘ rising,glide.continuousFlip.comp rising.continuous⟩

theorem exercise_8_2_135 (g : C(I,Torus)) :
    fold ∘ g = fold ∘ rising ↔ g = rising ∨ g = falling := by
  have reflectedLift : fold ∘ falling = fold ∘ rising := funext fun t => (glide.same _ _).mpr (.inr rfl)
  constructor
  · intro projectsToDiagonal
    rcases (glide.same _ _).mp (congrFun projectsToDiagonal 0) with initialValue|initialValue
    · exact .inl (theorem_8_2_1 figure_8_3.1 _ _ projectsToDiagonal 0 initialValue)
    · exact .inr (theorem_8_2_1 figure_8_3.1 _ _ (projectsToDiagonal.trans reflectedLift.symm) 0 initialValue)
  rintro (rfl|rfl); exact rfl; exact reflectedLift
abbrev TwoDiagonalLifts := exercise_8_2_135

theorem exercise_8_2_135_edges :
    rising 0 = (1,1) ∧ rising 1 = (-1,1) ∧ falling 0 = (-1,1) ∧ falling 1 = (1,1) := by
  have halfTurn : Wrap (1/2) = -1 := by
    rw [wrap_exp,show 2 * Real.pi * (1/2) = Real.pi by ring]
    apply Circle.coe_injective
    simp [Circle.coe_exp,Complex.exp_pi_mul_I]
  have fullTurn : Wrap 1 = 1 := by rw [wrap_exp,mul_one,Circle.exp_two_pi]
  rw [one_div] at halfTurn
  simp [falling,rising,glide,halfTurn,fullTurn]
abbrev CrosswiseEndpoints := exercise_8_2_135_edges

end Laures.ABasicCourseInTopology.Chapter08
