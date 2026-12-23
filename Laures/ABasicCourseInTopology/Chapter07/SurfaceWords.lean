import Laures.ABasicCourseInTopology.Chapter07.Torus
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open scoped unitInterval

abbrev Pairs (g : ℕ) := Fin g × Bool
def handles (g : ℕ) : FreeGroup (Pairs g) :=
  (List.ofFn fun i : Fin g =>
    BoundaryWord (FreeGroup.of (i,false)) (FreeGroup.of (i,true))).prod
def squares (k : ℕ) : FreeGroup (Fin k) :=
  (List.ofFn fun i : Fin k => FreeGroup.of i ^ 2).prod

abbrev p157_l11 (g : ℕ) := PresentedGroup {handles g}
abbrev HandleGroup := p157_l11
abbrev p157_l35 (k : ℕ) := PresentedGroup {squares k}
abbrev CrosscapGroup := p157_l35

theorem p157_l18 {G : Type*} [CommGroup G] (g : ℕ) (f : FreeGroup (Pairs g) →* G) :
    f (handles g) = 1 := by
  rw [handles,map_list_prod,List.map_ofFn,Fin.prod_ofFn]
  apply Finset.prod_eq_one
  intro i _
  change f (BoundaryWord (FreeGroup.of (i,false)) (FreeGroup.of (i,true))) = 1
  rw [BoundaryWord,p155_l25,map_mul,map_mul,map_mul,map_inv,map_inv]
  rw [mul_right_comm,mul_inv_cancel_right,mul_inv_cancel]
abbrev CommutatorRelationVanishes := @p157_l18

private def forgetRelation (g : ℕ) :
    Abelianization (HandleGroup g) ≃* Abelianization (FreeGroup (Pairs g)) := by
  let π := PresentedGroup.mk {handles g}
  let f : HandleGroup g →* Abelianization (FreeGroup (Pairs g)) :=
    QuotientGroup.lift _ Abelianization.of (Subgroup.normalClosure_le_normal (by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact p157_l18 g _))
  let r := Abelianization.lift f
  let s := Abelianization.map π
  have l : s.comp r = MonoidHom.id _ := by
    apply Abelianization.hom_ext
    apply PresentedGroup.ext
    intro i
    change Abelianization.map π (Abelianization.of (FreeGroup.of i)) = Abelianization.of (π _)
    rw [Abelianization.map_of]
  have h : r.comp s = MonoidHom.id _ := by
    apply Abelianization.hom_ext
    exact MonoidHom.ext fun _ => rfl
  exact { toFun := r, invFun := s, map_mul' := r.map_mul,
          left_inv := DFunLike.congr_fun l, right_inv := DFunLike.congr_fun h }

def p157_l20 (g : ℕ) :
    Abelianization (HandleGroup g) ≃* Multiplicative (Pairs g →₀ ℤ) :=
  (forgetRelation g).trans
    (AddEquiv.toMultiplicativeRight (FreeAbelianGroup.equivFinsupp (Pairs g)))
abbrev HandleAbelianization := p157_l20

abbrev p157_l22 := @MulEquiv.abelianizationCongr
abbrev IsomorphicAbelianizations := @p157_l22

theorem p157_l24 {g h : ℕ} (e : HandleGroup g ≃* HandleGroup h) : g = h := by
  let k := (forgetRelation g).symm.trans (e.abelianizationCongr.trans (forgetRelation h))
  let f : FreeAbelianGroup (Pairs g) ≃+ FreeAbelianGroup (Pairs h) := MulEquiv.toAdditive k
  have c := Fintype.card_congr (Equiv.ofFreeAbelianGroupEquiv f)
  simp [Pairs] at c
  omega
abbrev RecoverHandleCount := @p157_l24

abbrev Parity := Multiplicative (ZMod 2)
theorem p158_l25 {k : ℕ} (f : FreeGroup (Fin k) →* Parity) : f (squares k) = 1 := by
  rw [squares,map_list_prod,List.map_ofFn,Fin.prod_ofFn]
  apply Finset.prod_eq_one
  intro i _
  simp only [Function.comp_apply,map_pow]
  generalize f (FreeGroup.of i) = t
  revert t
  decide
abbrev ParityRespectsSquares := @p158_l25

def p158_l23 (k : ℕ) : (CrosscapGroup k →* Parity) ≃ (Fin k → Parity) where
  toFun f i := f (PresentedGroup.of i)
  invFun g := PresentedGroup.toGroup (f := g) (by
    intro r h
    rw [Set.mem_singleton_iff.mp h]
    exact p158_l25 _)
  left_inv f := PresentedGroup.ext fun _ => PresentedGroup.toGroup.of _
  right_inv g := funext fun _ => PresentedGroup.toGroup.of _
abbrev CrosscapCharacters := p158_l23

def p157_l32 : CrosscapGroup 1 ≃* Parity := by
  let t : CrosscapGroup 1 := PresentedGroup.of 0
  have gen (x : CrosscapGroup 1) : x ∈ Subgroup.zpowers t :=
    PresentedGroup.generated_by _ _ (fun i => by
      rw [Subsingleton.elim i 0]; exact Subgroup.mem_zpowers _) x
  have sq : t^2 = 1 := by
    let quotient := PresentedGroup.mk {squares 1}
    calc
      t^2 = quotient (FreeGroup.of 0 ^ 2) := (map_pow quotient _ _).symm
      _ = quotient (squares 1) := congrArg quotient (by simp [squares,List.ofFn_succ])
      _ = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
  have ne : t ≠ 1 := by
    let v : Fin 1 → Parity := fun _ => Multiplicative.ofAdd 1
    let f := (p158_l23 1).symm v
    have e : f t = Multiplicative.ofAdd 1 := congrFun ((p158_l23 1).apply_symm_apply v) 0
    intro h
    rw [h,map_one] at e
    exact zero_ne_one (congrArg Multiplicative.toAdd e)
  have h : Nat.card (CrosscapGroup 1) = 2 :=
    (orderOf_eq_card_of_forall_mem_zpowers gen).symm.trans (orderOf_eq_prime sq ne)
  exact (zmodMulEquivOfGenerator gen h).symm
abbrev OneSquarePresentation := p157_l32

def p158_l23_abelian (k : ℕ) :
    (Abelianization (CrosscapGroup k) →* Parity) ≃ (Abelianization (FreeGroup (Fin k)) →* Parity) :=
  Abelianization.lift.symm.trans ((p158_l23 k).trans (FreeGroup.lift.trans Abelianization.lift))
abbrev ParityThroughAbelianization := p158_l23_abelian

def allCrosscaps (k : ℕ) : Abelianization (CrosscapGroup k) :=
  ∏ i : Fin k, Abelianization.of (PresentedGroup.of i : CrosscapGroup k)

theorem p158_l20 {k : ℕ} (hk : 0 < k) :
    allCrosscaps k ≠ 1 ∧ allCrosscaps k ^ 2 = 1 := by
  let j : Fin k := ⟨0,hk⟩
  let χ : Fin k → Parity := fun i => if i = j then Multiplicative.ofAdd 1 else 1
  let f := (p158_l23 k).symm χ
  have eval (i : Fin k) : f (PresentedGroup.of i) = χ i :=
    congrFun ((p158_l23 k).apply_symm_apply χ) i
  constructor
  · intro e
    have h := congrArg (Abelianization.lift f) e
    rw [allCrosscaps,map_prod,map_one] at h
    simp only [Abelianization.lift_apply_of,eval] at h
    simpa [χ] using h
  let π := PresentedGroup.mk {squares k}
  have r : (Abelianization.of.comp π) (squares k) = 1 := by
    rw [MonoidHom.comp_apply,show π (squares k) = 1 from
      PresentedGroup.one_of_mem (Set.mem_singleton _),map_one]
  change (Abelianization.of.comp π) (List.ofFn fun i : Fin k => FreeGroup.of i ^ 2).prod = 1 at r
  rw [map_list_prod,List.map_ofFn,Fin.prod_ofFn] at r
  rw [allCrosscaps,← Finset.prod_pow]
  simp only [Function.comp_apply,MonoidHom.comp_apply,map_pow] at r
  exact r
abbrev CrosscapTwoTorsion := @p158_l20

theorem p158_l21 {A : Type*} (x : A →₀ ℤ) (h : x + x = 0) : x = 0 := by
  ext i
  have e := DFunLike.congr_fun h i
  simp only [Finsupp.add_apply,Finsupp.zero_apply] at e ⊢
  omega
abbrev NoIntegralTwoTorsion := @p158_l21

theorem p158_l19 {k g : ℕ} (hk : 0 < k) : IsEmpty (CrosscapGroup k ≃* HandleGroup g) := by
  constructor
  intro f
  let e := f.abelianizationCongr.trans (p157_l20 g)
  have h := congrArg e (p158_l20 hk).2
  rw [pow_two,map_mul,map_one] at h
  apply (p158_l20 hk).1
  apply e.injective
  rw [map_one]
  exact Multiplicative.toAdd.injective (p158_l21 _ (congrArg Multiplicative.toAdd h))
abbrev DifferentOrientabilityGroups := @p158_l19

theorem p158_l31 {k l : ℕ} (e : CrosscapGroup k ≃* CrosscapGroup l) : k = l := by
  let t : (Fin k → Parity) ≃ (Fin l → Parity) :=
    (p158_l23 k).symm.trans (e.monoidHomCongrLeftEquiv.trans (p158_l23 l))
  have h := Fintype.card_congr t
  have h₂ : Fintype.card Parity = 2 := by decide
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,h₂] at h
  exact pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide) h
abbrev RecoverCrosscapCount := @p158_l31

inductive KleinSeam : I × I → I × I → Prop
  | parallel (s : I) : KleinSeam (s,0) (s,1)
  | reversed (s : I) : KleinSeam (0,s) (1,unitInterval.symm s)

abbrev figure_7_17 := Quot KleinSeam
abbrev KleinBottle := figure_7_17

def kleinWord : FreeGroup Bool :=
  FreeGroup.of false * FreeGroup.of true * (FreeGroup.of false)⁻¹ * FreeGroup.of true
abbrev KleinGroup := PresentedGroup {kleinWord}

theorem figure_7_15 {G : Type*} [Group G] (x y : G) :
    x * (y*x) * x⁻¹ * (y*x) = 1 ↔ x^2 * y^2 = 1 := by
  rw [show x * (y*x) * x⁻¹ * (y*x) = x⁻¹ * (x^2 * y^2) * x by
        simp only [pow_two,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left],
    mul_eq_one_iff_eq_inv,inv_mul_eq_iff_eq_mul,mul_inv_cancel]
abbrev KleinChangeOfLetters := @figure_7_15

def p160_l31 : KleinGroup ≃* CrosscapGroup 2 := by
  let x : CrosscapGroup 2 := PresentedGroup.of 0
  let y : CrosscapGroup 2 := PresentedGroup.of 1
  let a : KleinGroup := PresentedGroup.of false
  let b : KleinGroup := PresentedGroup.of true
  have hc : x^2 * y^2 = 1 := by
    let quotient := PresentedGroup.mk {squares 2}
    calc
      x^2 * y^2 = quotient (FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2) := by
        rw [map_mul,map_pow,map_pow] <;> rfl
      _ = quotient (squares 2) := congrArg quotient (by simp [squares,List.ofFn_succ])
      _ = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hk : a*b*a⁻¹*b = 1 := by
    have relation := PresentedGroup.one_of_mem (Set.mem_singleton kleinWord)
    change PresentedGroup.mk {kleinWord}
      (FreeGroup.of false * FreeGroup.of true * (FreeGroup.of false)⁻¹ * FreeGroup.of true) = 1 at relation
    rw [map_mul,map_mul,map_mul,map_inv] at relation
    exact relation
  let f : KleinGroup →* CrosscapGroup 2 := PresentedGroup.toGroup
    (f := fun t => if t then y*x else x) (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      simpa [kleinWord] using (figure_7_15 x y).mpr hc)
  let g : CrosscapGroup 2 →* KleinGroup := PresentedGroup.toGroup
    (f := fun i => if i = 0 then a else b*a⁻¹) (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      have e := (figure_7_15 a (b*a⁻¹)).mp (by simpa using hk)
      simpa [squares,List.ofFn_succ] using e)
  have l : g.comp f = MonoidHom.id _ := PresentedGroup.ext fun i => by
    cases i <;> simp [f,g,x,y,a,b]
  have r : f.comp g = MonoidHom.id _ := PresentedGroup.ext fun i => by
    fin_cases i <;> simp [f,g,x,y,a,b]
  exact { toFun := f, invFun := g, map_mul' := f.map_mul,
          left_inv := DFunLike.congr_fun l, right_inv := DFunLike.congr_fun r }
abbrev KleinCrosscapPresentation := p160_l31

end Laures.ABasicCourseInTopology.Chapter07
