import Laures.ABasicCourseInTopology.Chapter04.WeakHausdorff

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem productDescent [LocalGeneration X] [LocalGeneration Y] [LocalGeneration Z]
    {p : X → Y} (hp : IsQuotientMap p) (g : KProd Y Z → Prop)
    (h : Continuous (fun z : KProd X Z => g (pairK (p (firstK z)) (secondK z)))) :
    Continuous g := by
  let b (y : Y) (z : Z) := ULift.up.{u} (g (pairK y z))
  have hb (y : Y) : Continuous (b y) := by
    obtain ⟨x,rfl⟩ := hp.surjective y
    exact continuous_uliftUp.comp (h.comp (pairContinuous (continuous_const (y := x)) continuous_id))
  let c (y : Y) := repack (⟨b y,hb y⟩ : C(Z,ULift.{u} Prop))
  have hc : Continuous c := hp.continuous_iff.mpr
    ((p090_l09 (c ∘ p)).mpr (continuous_uliftUp.comp h))
  exact continuous_uliftDown.comp ((p090_l09 c).mp hc)

theorem p092_l18 [LocalGeneration X] {p : X → Y} (hp : IsQuotientMap p) :
    IsQuotientMap (fun z : KProd X X => pairK (p (firstK z)) (p (secondK z))) := by
  letI : LocalGeneration Y := hp.isGeneratedBy
  apply quotientFromTruth (pairContinuous (hp.continuous.comp firstContinuous)
    (hp.continuous.comp secondContinuous))
  · intro z
    obtain ⟨a,ha⟩ := hp.surjective (firstK z)
    obtain ⟨b,hb⟩ := hp.surjective (secondK z)
    exact ⟨pairK a b, congrArg₂ pairK ha hb⟩
  intro g hg
  apply productDescent hp
  have hc := productDescent (Z := X) hp
    (fun z => g (pairK (p (secondK z)) (firstK z))) (hg.comp swapContinuous)
  exact hc.comp swapContinuous
abbrev GeneratedSquareIdentification := @p092_l18

def relationClosed (r : Setoid X) :=
  IsClosed {p : KProd X X | r.r (firstK p) (secondK p)}

def p092_l14 (X : Type u) [TopologicalSpace X] : Setoid X where
  r x y := ∀ r : Setoid X, relationClosed r → r.r x y
  iseqv := ⟨fun x r _ => r.refl x,
    fun h r hr => r.symm (h r hr), fun h k r hr => r.trans (h r hr) (k r hr)⟩
abbrev LeastClosedRelation := p092_l14

abbrev Reflected (X : Type u) [TopologicalSpace X] := Quotient (p092_l14 X)
def reflectPoint : X → Reflected X := Quotient.mk (p092_l14 X)
theorem projectionQuotient : IsQuotientMap (reflectPoint (X := X)) :=
  isQuotientMap_quotient_mk'

theorem p092_l16 (x y : X) :
    reflectPoint x = reflectPoint y ↔ ∀ r : Setoid X, relationClosed r → r.r x y :=
  show Quotient.mk (p092_l14 X) x = Quotient.mk (p092_l14 X) y ↔ (p092_l14 X).r x y from
    Quotient.eq
abbrev ReflectionKernel := @p092_l16

theorem p092_l19 [LocalGeneration X] : WeakDiagonal (Reflected X) := by
  refine ⟨projectionQuotient.isGeneratedBy, ?_⟩
  apply (p092_l18 projectionQuotient).isCoinducing.isClosed_preimage.mp
  change IsClosed {z : KProd X X | reflectPoint (firstK z) = reflectPoint (secondK z)}
  simp only [p092_l16, setOf_forall]
  exact isClosed_iInter fun r => isClosed_iInter fun hr => hr
abbrev ReflectionIsWeak := @p092_l19

theorem p092_l20 (f : C(X,Y)) (r : Setoid Y) (hr : relationClosed r) :
    relationClosed (Setoid.comap f r) :=
  hr.preimage (pairContinuous (f.continuous.comp firstContinuous)
    (f.continuous.comp secondContinuous))
abbrev PullClosedRelation := @p092_l20

private def descendWeak (hy : WeakDiagonal Y) (f : C(X,Y)) : C(Reflected X,Y) := by
  have hk (x y : X) (h : (p092_l14 X).r x y) : f x = f y :=
    h (Setoid.ker f) (closedAgreement hy (f.continuous.comp firstContinuous)
      (f.continuous.comp secondContinuous))
  exact ⟨Quotient.lift f hk, projectionQuotient.continuous_iff.mpr f.continuous⟩

def theorem_4_5_13_hom (hy : WeakDiagonal Y) : C(Reflected X,Y) ≃ C(X,Y) where
  toFun f := f.comp ⟨reflectPoint,projectionQuotient.continuous⟩
  invFun := descendWeak hy
  left_inv f := by
    ext y
    obtain ⟨x,rfl⟩ := projectionQuotient.surjective y
    rfl
  right_inv f := rfl
abbrev ReflectionUniversalProperty := @theorem_4_5_13_hom

def reflectArrow [LocalGeneration Y] (f : C(X,Y)) : C(Reflected X,Reflected Y) :=
  descendWeak p092_l19 ((⟨reflectPoint,projectionQuotient.continuous⟩ : C(Y,Reflected Y)).comp f)

theorem theorem_4_5_13_functor [LocalGeneration X] [LocalGeneration Y] [LocalGeneration Z]
    (f : C(X,Y)) (g : C(Y,Z)) :
    reflectArrow (ContinuousMap.id X) = ContinuousMap.id (Reflected X) ∧
    reflectArrow (g.comp f) = (reflectArrow g).comp (reflectArrow f) ∧
    (∀ x, reflectArrow f (reflectPoint x) = reflectPoint (f x)) := by
  refine ⟨?_,?_,fun x => rfl⟩ <;> ext x <;>
    obtain ⟨a,rfl⟩ := projectionQuotient.surjective x <;> rfl
abbrev ReflectionFunctorLaws := @theorem_4_5_13_functor

theorem p092_l25 (hx : WeakDiagonal X) : IsHomeomorph (reflectPoint (X := X)) := by
  apply isHomeomorph_iff_isQuotientMap_injective.mpr
  exact ⟨projectionQuotient, fun x y h => (p092_l16 x y).mp h (Setoid.ker id) hx.2⟩
abbrev FixedByReflection := @p092_l25

theorem theorem_4_5_13_quotient (hx : WeakDiagonal X) (q : C(X,Y)) (hq : IsQuotientMap q) :
    letI : LocalGeneration Y := @theorem_4_5_5_a X Y _ _ hx.1 q hq
    WeakDiagonal (Reflected Y) ∧ IsHomeomorph (reflectPoint (X := X)) ∧
      IsQuotientMap ((reflectArrow q) ∘ reflectPoint) := by
  letI := hx.1
  letI : LocalGeneration Y := hq.isGeneratedBy
  exact ⟨p092_l19,p092_l25 hx,projectionQuotient.comp hq⟩
abbrev ReflectedIdentification := @theorem_4_5_13_quotient

end Laures.ABasicCourseInTopology.Chapter04
