import Laures.ABasicCourseInTopology.Chapter08.Operations

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Chapter02
variable {X Y B D : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace D]

abbrev definition_8_1_8_external_sum (p : X → B) (q : Y → D) := Sum.map p q
abbrev ExternalSum := @definition_8_1_8_external_sum
abbrev definition_8_1_8_external_product (p : X → B) (q : Y → D) := Prod.map p q
abbrev ExternalProduct := @definition_8_1_8_external_product

def definition_8_1_8_product (p : C(X,B)) (q : C(Y,B)) :=
  BaseChange (⟨Prod.map p q,p.continuous.prodMap q.continuous⟩ : C(X × Y,B × B))
    (⟨fun b => (b,b),continuous_id.prodMk continuous_id⟩ : C(B,B × B))
abbrev InternalProduct := @definition_8_1_8_product

theorem p165_l18 {p : C(X,B)} {q : C(Y,B)} (coveringMap : Covering p) (secondCovering : Covering q) :
    Covering (InternalProduct p q) :=
  remark_8_1_4 (p := ⟨_,coveringMap.continuous.prodMap secondCovering.continuous⟩) (remark_8_1_7_prod coveringMap secondCovering) _
abbrev DiagonalProductCovering := @p165_l18

def p165_l20 (p : C(X,B)) (q : C(Y,B)) (b : B) :
    Fiber (InternalProduct p q) b ≃ Fiber p b × Fiber q b where
  toFun z :=
    (⟨z.val.val.2.1,(congrArg Prod.fst z.val.property).symm.trans z.property⟩,
     ⟨z.val.val.2.2,(congrArg Prod.snd z.val.property).symm.trans z.property⟩)
  invFun z := ⟨⟨(b,z.1.val,z.2.val),Prod.ext z.1.property.symm z.2.property.symm⟩,rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
  right_inv _ := rfl
abbrev ProductOfFibers := @p165_l20

abbrev definition_8_1_8_sum (p : X → B) (q : Y → B) :=
  Transfer (ExternalSum p q) (Sum.elim id id)
abbrev InternalSum := @definition_8_1_8_sum

def p165_l25 (p : X → B) (q : Y → B) (b : B) :
    Fiber (InternalSum p q) b ≃ Fiber p b ⊕ Fiber q b where
  toFun
    | ⟨.inl x,overBase⟩ => .inl ⟨x,overBase⟩
    | ⟨.inr y,overBase⟩ => .inr ⟨y,overBase⟩
  invFun
    | .inl x => ⟨.inl x.val,x.property⟩
    | .inr y => ⟨.inr y.val,y.property⟩
  left_inv := by rintro ⟨x|y,_⟩ <;> rfl
  right_inv := by rintro (x|y) <;> rfl
abbrev SumOfFibers := @p165_l25

theorem p165_l24 {p : X → B} {q : Y → B} (coveringMap : Covering p) (secondCovering : Covering q) :
    Covering (InternalSum p q) := by
  let sumAsProduct : B ⊕ B ≃ₜ B × Bool := {
    toFun := Sum.elim (fun b => (b,false)) (fun b => (b,true))
    invFun := fun z => if z.2 then .inr z.1 else .inl z.1
    left_inv := by rintro (x|x) <;> rfl
    right_inv := by rintro ⟨x,_|_⟩ <;> rfl
    continuous_toFun := (continuous_id.prodMk continuous_const).sumElim
      (continuous_id.prodMk continuous_const)
    continuous_invFun := continuous_prod_of_discrete_right.mpr (by
      rintro (_|_); exact continuous_inl; exact continuous_inr) }
  have codiagonalCover : Covering (Sum.elim id id : B ⊕ B → B) := by
    rw [show (Sum.elim id id : B ⊕ B → B) = Prod.fst ∘ sumAsProduct by
      funext z; cases z <;> rfl]
    exact (example_8_1_3_product B Bool).comp_homeomorph sumAsProduct
  refine theorem_8_1_5 (remark_8_1_7_sum coveringMap secondCovering) codiagonalCover fun b => ?_
  let tag : Fiber (Sum.elim id id : B ⊕ B → B) b → Bool := fun z => (sumAsProduct z.val).2
  exact Finite.of_injective tag (by
    rintro ⟨x|x,firstOverBase⟩ ⟨y|y,secondOverBase⟩ sameTag <;> try cases sameTag
    all_goals
      change x = b at firstOverBase
      change y = b at secondOverBase
      subst x; subst y; rfl)
abbrev CodiagonalSumCovering := @p165_l24

end Laures.ABasicCourseInTopology.Chapter08
