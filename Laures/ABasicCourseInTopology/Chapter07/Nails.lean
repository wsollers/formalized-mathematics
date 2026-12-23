import Laures.ABasicCourseInTopology.Chapter07.Torus
import Laures.ABasicCourseInTopology.Chapter07.Spheres
import Mathlib.Analysis.Complex.Convex

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 Set ContinuousMap NormedSpace

namespace Nails
abbrev Wall := {z : ℂ // z ≠ -1 ∧ z ≠ 1}
abbrev L : Set Wall := {z | z.val.re < 1}
abbrev R : Set Wall := {z | -1 < z.val.re}
def origin : ↥(L ∩ R) := ⟨⟨0,by norm_num⟩,by change (0:ℂ).re < 1; norm_num,
  by change -1 < (0:ℂ).re; norm_num⟩

def fillLeft : C(Wall,{z : ℂ // z ≠ 1}) :=
  ⟨fun z => ⟨z.val,z.property.2⟩,continuous_subtype_val.subtype_mk _⟩
def fillRight : C(Wall,{z : ℂ // z ≠ -1}) :=
  ⟨fun z => ⟨z.val,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩

lemma leftBound (z : ℂ) (h : z.re < 1) : z ≠ 1 := by rintro rfl; simp at h
lemma rightBound (z : ℂ) (h : -1 < z.re) : z ≠ -1 := by rintro rfl; simp at h
lemma leftConvex : Convex ℝ {z : ℂ | z.re < 1} := convex_halfSpace_re_lt 1
lemma rightConvex : Convex ℝ {z : ℂ | -1 < z.re} := convex_halfSpace_re_gt (-1)

lemma overlap : ContractibleSpace ↥(L ∩ R) := by
  let S := {z : ℂ | z.re < 1} ∩ {z : ℂ | -1 < z.re}
  haveI : ContractibleSpace ↥S :=
    (leftConvex.inter rightConvex).contractibleSpace ⟨0,by norm_num [S]⟩
  let e : ↥(L ∩ R) ≃ₜ ↥S := {
    toFun z := ⟨z.val.val,z.property⟩
    invFun z := ⟨⟨z.val,rightBound _ z.property.2,leftBound _ z.property.1⟩,z.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact e.contractibleSpace

private lemma retractLetter {X : Type} [TopologicalSpace X] (x : X)
    (s : C(Circle,X)) (r : C(X,Circle)) (hs : s 1 = x) (h : ∀ z, r (s z) = z) :
    ∃ a : FundamentalGroup X x, a ≠ 1 := by
  subst x
  let F := FundamentalGroup.map s 1
  let G := FundamentalGroup.mapOfEq r (h 1)
  have left : Function.LeftInverse G F := by
    intro u
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
    rw [show G = FundamentalGroup.mapOfEq r (h 1) from rfl,FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => h (p t)))
  let e := exercise_7_1_111 1
  refine ⟨F (e (Multiplicative.ofAdd 1)),fun eq => ?_⟩
  have zero : F (e (Multiplicative.ofAdd 0)) = 1 := by
    change F (e 1) = 1
    rw [map_one,map_one]
  have k := e.injective (left.injective (eq.trans zero.symm))
  exact one_ne_zero (Multiplicative.ofAdd.injective k)

lemma leftLetter : ∃ a : FundamentalGroup ↥L (inc inter_subset_left origin), a ≠ 1 := by
  let s : C(Circle,↥L) := ⟨fun z => by
    have h : (z.val-1).re < 1 := by
      rw [Complex.sub_re,Complex.one_re]
      linarith [Complex.re_le_norm z.val,z.norm_coe]
    exact ⟨⟨z.val-1,by intro e; apply z.coe_ne_zero; linear_combination e,leftBound _ h⟩,h⟩,
    by
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      change Continuous (fun z : Circle => z.val - 1)
      fun_prop⟩
  let r : C(↥L,Circle) := planeRetract.toFun.comp
    ⟨fun y => ⟨y.val.val-(-1),sub_ne_zero.mpr y.val.property.1⟩,by fun_prop⟩
  apply retractLetter _ s r (Subtype.ext (Subtype.ext (sub_self _)))
  intro z
  apply Circle.coe_injective
  change NormedSpace.normalize (z.val-1-(-1)) = z.val
  rw [sub_neg_eq_add,sub_add_cancel,normalize_eq_self_of_norm_eq_one z.norm_coe]

lemma rightLetter : ∃ b : FundamentalGroup ↥R (inc inter_subset_right origin), b ≠ 1 := by
  let s : C(Circle,↥R) := ⟨fun z => by
    have h : -1 < ((1:ℂ)-z.val).re := by
      rw [Complex.sub_re,Complex.one_re]
      linarith [Complex.re_le_norm z.val,z.norm_coe]
    exact ⟨⟨1-z.val,rightBound _ h,by intro e; apply z.coe_ne_zero; linear_combination -e⟩,h⟩,
    by
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      change Continuous (fun z : Circle => 1 - z.val)
      fun_prop⟩
  let r : C(↥R,Circle) := planeRetract.toFun.comp
    ⟨fun y => ⟨1-y.val.val,sub_ne_zero.mpr y.val.property.2.symm⟩,by fun_prop⟩
  apply retractLetter _ s r (Subtype.ext (Subtype.ext (sub_self _)))
  intro z
  apply Circle.coe_injective
  change NormedSpace.normalize (1-(1-z.val)) = z.val
  rw [sub_sub_cancel,normalize_eq_self_of_norm_eq_one z.norm_coe]

lemma killed {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    [ContractibleSpace T] (p : C(X,T)) (q : C(T,Y)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (q.comp p) x a = 1 := by
  obtain ⟨u,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  change FundamentalGroup.map q (p x) (FundamentalGroup.map p x ⟦u⟧) = 1
  rw [Subsingleton.elim (FundamentalGroup.map p x ⟦u⟧) 1,map_one]

lemma releaseLeft (a : FundamentalGroup ↥L (inc inter_subset_left origin)) :
    FundamentalGroup.map fillLeft origin.val
      (FundamentalGroup.map (into L) (inc inter_subset_left origin) a) = 1 := by
  letI : ContractibleSpace {z : ℂ // z.re < 1} := leftConvex.contractibleSpace ⟨0,by simp⟩
  let p : C(↥L,{z : ℂ // z.re < 1}) := ⟨fun z => ⟨z.val.val,z.property⟩,by fun_prop⟩
  let q : C({z : ℂ // z.re < 1},{z : ℂ // z ≠ 1}) :=
    ⟨fun z => ⟨z.val,leftBound _ z.property⟩,by fun_prop⟩
  obtain ⟨u,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  exact killed p q _ ⟦u⟧

lemma releaseRight (a : FundamentalGroup ↥R (inc inter_subset_right origin)) :
    FundamentalGroup.map fillRight origin.val
      (FundamentalGroup.map (into R) (inc inter_subset_right origin) a) = 1 := by
  letI : ContractibleSpace {z : ℂ // -1 < z.re} := rightConvex.contractibleSpace ⟨0,by norm_num⟩
  let p : C(↥R,{z : ℂ // -1 < z.re}) := ⟨fun z => ⟨z.val.val,z.property⟩,by fun_prop⟩
  let q : C({z : ℂ // -1 < z.re},{z : ℂ // z ≠ -1}) :=
    ⟨fun z => ⟨z.val,rightBound _ z.property⟩,by fun_prop⟩
  obtain ⟨u,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  exact killed p q _ ⟦u⟧
end Nails

open Nails in
theorem exercise_7_3_121_geometry :
    ∃ w : FundamentalGroup Wall origin.val, w ≠ 1 ∧
      FundamentalGroup.map fillLeft origin.val w = 1 ∧
      FundamentalGroup.map fillRight origin.val w = 1 := by
  have o : TwoOpen L R := by
    have c := Complex.continuous_re.comp (continuous_subtype_val (p := fun z : ℂ => z ≠ -1 ∧ z ≠ 1))
    exact ⟨isOpen_lt c continuous_const,isOpen_lt continuous_const c,
      eq_univ_of_forall fun z => by
        change z.val.re < 1 ∨ -1 < z.val.re
        exact or_iff_not_imp_left.mpr fun h => by linarith⟩
  letI := overlap
  let P := corollary_7_2_7 o origin PathConnectedSpace.joined
  let i : FundamentalGroup ↥L (inc inter_subset_left origin) →* FundamentalGroup Wall origin.val :=
    FundamentalGroup.map (into L) (inc inter_subset_left origin)
  let j : FundamentalGroup ↥R (inc inter_subset_right origin) →* FundamentalGroup Wall origin.val :=
    FundamentalGroup.map (into R) (inc inter_subset_right origin)
  obtain ⟨a,ha⟩ := leftLetter
  obtain ⟨b,hb⟩ := rightLetter
  obtain ⟨d,⟨l,r⟩,_⟩ := P.desc
    (Monoid.Coprod.inl : _ →* Monoid.Coprod (FundamentalGroup ↥L (inc inter_subset_left origin))
      (FundamentalGroup ↥R (inc inter_subset_right origin))) Monoid.Coprod.inr
    (by apply MonoidHom.ext; intro u; rw [Subsingleton.elim u 1,map_one,map_one])
  let detect : FundamentalGroup Wall origin.val →*
      Monoid.Coprod (FundamentalGroup ↥L (inc inter_subset_left origin))
        (FundamentalGroup ↥R (inc inter_subset_right origin)) := d
  have leftImage : detect (i a) = Monoid.Coprod.inl a := DFunLike.congr_fun l a
  have rightImage : detect (j b) = Monoid.Coprod.inr b := DFunLike.congr_fun r b
  refine ⟨BoundaryWord (i a) (j b),fun h => ?_,?_,?_⟩
  · have c : i a * j b = j b * i a := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)
    apply (alternating a b ha hb).1
    simpa only [map_mul,leftImage,rightImage] using congrArg detect c
  · have released : FundamentalGroup.map fillLeft origin.val (i a) = 1 := releaseLeft a
    simp only [BoundaryWord,p155_l25,map_mul,map_inv,released,inv_one,one_mul,mul_one,mul_inv_cancel]
  · have released : FundamentalGroup.map fillRight origin.val (j b) = 1 := releaseRight b
    simp only [BoundaryWord,p155_l25,map_mul,map_inv,released,inv_one,one_mul,mul_one,mul_inv_cancel]
abbrev TwoNailLoop := exercise_7_3_121_geometry

end Laures.ABasicCourseInTopology.Chapter07
