import Laures.ABasicCourseInTopology.Chapter07.Wedge
import Laures.ABasicCourseInTopology.Chapter06.FixedPoints
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Group.Int.TypeTags

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Set
open scoped unitInterval

abbrev Torus := Circle × Circle
abbrev Z := Multiplicative ℤ

theorem p153_l11 {X : Type*} [TopologicalSpace X] (f : C(Circle,X)) (z : Circle) :
    (FundamentalGroup.map f z).range =
      Subgroup.zpowers (G := FundamentalGroup X (f z)) ⟦(turnAt z).map f.continuous⟧ := by
  let F := FundamentalGroup.map f z
  have h (n : ℤ) : F (exercise_7_1_111 z (Multiplicative.ofAdd n)) =
      (F ⟦turnAt z⟧) ^ n := by
    rw [← exercise_7_1_111_generator,← map_zpow,← map_zpow]
    rw [← Int.ofAdd_mul,one_mul]
  ext a
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨n,rfl⟩ := (exercise_7_1_111 z).surjective b
    exact ⟨n.toAdd,(h n.toAdd).symm⟩
  rintro ⟨n,rfl⟩
  exact ⟨_,h n⟩
abbrev AttachingLoopImage := @p153_l11

def p155_l11 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x,y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun p := (Path.Homotopic.projLeft p,Path.Homotopic.projRight p)
  invFun a := Path.Homotopic.prod a.1 a.2
  left_inv p := Path.Homotopic.prod_projLeft_projRight p
  right_inv p := Prod.ext (Path.Homotopic.projLeft_prod _ _) (Path.Homotopic.projRight_prod _ _)
  map_mul' a b := Prod.ext ((FundamentalGroup.map ⟨Prod.fst,continuous_fst⟩ (x,y)).map_mul a b)
    ((FundamentalGroup.map ⟨Prod.snd,continuous_snd⟩ (x,y)).map_mul a b)
abbrev ProductVertexGroups := @p155_l11

def p154_l36 (z : Torus) : FundamentalGroup Torus z ≃* Z × Z :=
  (p155_l11 z.1 z.2).trans
    ((exercise_7_1_111 z.1).symm.prodCongr (exercise_7_1_111 z.2).symm)
abbrev TorusCoordinates := p154_l36

def wind (m : ℤ) : Path (1 : Circle) 1 :=
  ⟨(PowerMap m).comp around,by simp [PowerMap,example_6_4_3,around,p041_l30.1],
    by simp [PowerMap,example_6_4_3,around,p041_l30.2]⟩

theorem p155_l12 (m n : ℤ) :
    p154_l36 1 ⟦(wind m).prod (wind n)⟧ = (Multiplicative.ofAdd m,Multiplicative.ofAdd n) := by
  have h (i : ℤ) : (exercise_7_1_111 1).symm ⟦wind i⟧ = Multiplicative.ofAdd i := by
    change Multiplicative.ofAdd (Degree (closeLoop (wind i))) = _
    rw [close_unique _ (PowerMap i) (fun _ => rfl),example_6_4_3_degree]
  exact Prod.ext (h m) (h n)
abbrev TorusPowerLoop := p155_l12

theorem p155_l18 :
    {z : Torus | z.1 = 1 ∨ z.2 = 1}ᶜ =
      ({1}ᶜ : Set Circle) ×ˢ ({1}ᶜ : Set Circle) := by ext x; simp
abbrev ComplementOfAxes := p155_l18

def p155_l20 :
    ↥({z : Torus | z.1 = 1 ∨ z.2 = 1}ᶜ : Set Torus) ≃ₜ ↥(Ioo (0:ℝ) 1) × ↥(Ioo (0:ℝ) 1) := by
  let e : ↥({1}ᶜ : Set Circle) ≃ₜ ↥(Ioo (0:ℝ) 1) :=
    (Homeomorph.setCongr (show ({1}ᶜ : Set Circle) = {z | z ≠ Wrap 0} by rw [wrap_zero]; rfl)).trans
      ((p125_l38 0).symm.trans (Homeomorph.setCongr (by simp)))
  exact ((Homeomorph.setCongr p155_l18).trans (Homeomorph.Set.prod _ _)).trans (e.prodCongr e)
abbrev OpenSquareOffAxes := p155_l20

theorem figure_7_11 :
    ∃ e : SquareTorus ≃ₜ Torus, ∀ t : I,
      e (Quot.mk _ (t,0)) = (turn t,1) ∧ e (Quot.mk _ (1,t)) = (1,turn t) ∧
      e (Quot.mk _ (unitInterval.symm t,1)) = (turn (unitInterval.symm t),1) ∧
      e (Quot.mk _ (0,unitInterval.symm t)) = (1,turn (unitInterval.symm t)) := by
  obtain ⟨e,h⟩ := figure_2_7
  exact ⟨e,fun t => by simp only [h,p041_l30.1,p041_l30.2,and_self]⟩
abbrev OrientedSquareEdges := figure_7_11

def p154_l29 (G : Type*) [Group G] : (TwoLetters →* G) ≃ G × G :=
  Monoid.Coprod.liftEquiv.symm.trans ((zpowersHom G).symm.prodCongr (zpowersHom G).symm)
abbrev ImagesOfFreePair := p154_l29

def A : TwoLetters := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ))
def B : TwoLetters := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))

theorem p154_l31 : A * B ≠ B * A :=
  (alternating (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (1 : ℤ))
    (by simp) (by simp)).1
abbrev FreeLettersDoNotCommute := p154_l31

def p155_l25 {G : Type*} [Group G] (a b : G) := a*b*a⁻¹*b⁻¹
abbrev BoundaryWord {G : Type*} [Group G] (a b : G) := p155_l25 a b

theorem exercise_7_3_121 :
    ∃ w : TwoLetters, w ≠ 1 ∧ ∀ (G : Type) [Group G] (f : TwoLetters →* G),
      f A = 1 ∨ f B = 1 → f w = 1 := by
  refine ⟨BoundaryWord A B,fun h => p154_l31 ?_,?_⟩
  · exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)
  intro G _ f h
  rcases h with h|h <;> simp [BoundaryWord,p155_l25,h]
abbrev TwoNailWord := exercise_7_3_121

def torusWord := BoundaryWord (FreeGroup.of false) (FreeGroup.of true)
abbrev SquareGroup := PresentedGroup {torusWord}

def p155_l31 : SquareGroup ≃* Z × Z := by
  let x : SquareGroup := PresentedGroup.of false
  let y : SquareGroup := PresentedGroup.of true
  have c : Commute x y := by
    have h := PresentedGroup.one_of_mem (rels := {torusWord}) (Set.mem_singleton torusWord)
    simp only [torusWord,BoundaryWord,p155_l25,map_mul,map_inv] at h
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)
  let r : Z × Z →* SquareGroup := {
    toFun p := x ^ p.1.toAdd * y ^ p.2.toAdd
    map_one' := by simp
    map_mul' := by
      rintro ⟨m,n⟩ ⟨i,j⟩
      simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,zpow_add]
      rw [mul_assoc,← mul_assoc (x^i.toAdd),(c.zpow_zpow i.toAdd n.toAdd).eq]
      simp only [mul_assoc] }
  let g : Bool → Z × Z := fun b => if b then (1,Multiplicative.ofAdd 1) else (Multiplicative.ofAdd 1,1)
  let f : SquareGroup →* Z × Z := PresentedGroup.toGroup (f := g) (by
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    simp only [torusWord,BoundaryWord,p155_l25,map_mul,map_inv,mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul]
    exact mul_comm _ _)
  have l : r.comp f = MonoidHom.id _ := PresentedGroup.ext fun b => by
    cases b <;> simp [r,f,g,x,y]
  have h : Function.RightInverse r f := by
    rintro ⟨m,n⟩
    change f (x ^ m.toAdd * y ^ n.toAdd) = _
    rw [map_mul,map_zpow,map_zpow]
    apply Prod.ext <;> apply Multiplicative.toAdd.injective <;>
      simp [x,y,f,g,Int.toAdd_zpow]
  exact { toFun := f, invFun := r, map_mul' := f.map_mul, left_inv := DFunLike.congr_fun l, right_inv := h }
abbrev SingleCommutatorQuotient := p155_l31

def p155_l27 : FundamentalGroup Torus 1 ≃* SquareGroup := (p154_l36 1).trans p155_l31.symm
abbrev TorusPresentation := p155_l27

theorem p158_l33 (p q : Torus) : ∃ e : Torus ≃ₜ Torus, e p = q :=
  ⟨Homeomorph.mulLeft (q / p),div_mul_cancel _ _⟩
abbrev TorusHomogeneous := p158_l33

theorem p158_l34_counterexample :
    ¬ ∃ f : Torus →* Torus, ∀ p, f p = ((-1,1) : Torus) * p := by
  rintro ⟨f,h⟩
  have e := h 1
  rw [map_one,mul_one] at e
  exact Circle.neg_ne_self 1 (congrArg Prod.fst e.symm)
abbrev TranslationNotHomomorphism := p158_l34_counterexample

-- The map is a homeomorphism, not a homomorphism, because of Errata Laures-019.
theorem p158_l34_corrected (q : Torus) :
    ∃ e : Torus ≃ₜ Torus, e 1 = q ∧ ∀ p, e p = q * p :=
  ⟨Homeomorph.mulLeft q,mul_one q,fun _ => rfl⟩
abbrev TorusTranslationHomeomorphism := p158_l34_corrected

def matrixMap (a b c d : ℤ) : C(Torus,Torus) :=
  ⟨fun z => (z.1^a * z.2^b,z.1^c * z.2^d),by fun_prop⟩

lemma matrix_comp (a b c d p q r s : ℤ) (x : Torus) :
    matrixMap a b c d (matrixMap p q r s x) =
    matrixMap (p*a+r*b) (q*a+s*b) (p*c+r*d) (q*c+s*d) x := by
  apply Prod.ext <;> simp only [matrixMap,ContinuousMap.coe_mk,mul_zpow,zpow_add,← zpow_mul] <;> ac_rfl

def p159_l05 (a b c d : ℤ) (h : a*d - b*c = 1 ∨ a*d - b*c = -1) : Torus ≃ₜ Torus := by
  let k := a*d - b*c
  have e : k * (a*d - b*c) = 1 := by unfold k; rcases h with h|h <;> rw [h] <;> norm_num
  exact {
    toFun := matrixMap a b c d
    invFun := matrixMap (k*d) (-k*b) (-k*c) (k*a)
    left_inv := fun x => by
      rw [matrix_comp,show a*(k*d)+c*(-k*b)=1 by linear_combination e,
        show b*(k*d)+d*(-k*b)=0 by ring,show a*(-k*c)+c*(k*a)=0 by ring,
        show b*(-k*c)+d*(k*a)=1 by linear_combination e]
      simp [matrixMap]
    right_inv := fun x => by
      rw [matrix_comp,show k*d*a+ -k*c*b=1 by linear_combination e,
        show -k*b*a+k*a*b=0 by ring,show k*d*c+ -k*c*d=0 by ring,
        show -k*b*c+k*a*d=1 by linear_combination e]
      simp [matrixMap]
    continuous_toFun := (matrixMap _ _ _ _).continuous
    continuous_invFun := (matrixMap _ _ _ _).continuous }
abbrev UnimodularTorusMap := p159_l05

theorem p159_l07 (a b c d m n : ℤ) :
    let f := matrixMap a b c d
    p154_l36 (f 1) (FundamentalGroup.map f 1 ⟦(wind m).prod (wind n)⟧) =
      (Multiplicative.ofAdd (a*m+b*n),Multiplicative.ofAdd (c*m+d*n)) := by
  let p := ((wind m).prod (wind n)).map (matrixMap a b c d).continuous
  have l : closeLoop (p.map continuous_fst) = PowerMap (a*m+b*n) := by
    apply close_unique
    intro t
    change turn t ^ (a*m+b*n) = (turn t ^ m)^a * (turn t ^ n)^b
    rw [zpow_add,← zpow_mul,← zpow_mul,mul_comm m,mul_comm n]
  have r : closeLoop (p.map continuous_snd) = PowerMap (c*m+d*n) := by
    apply close_unique
    intro t
    change turn t ^ (c*m+d*n) = (turn t ^ m)^c * (turn t ^ n)^d
    rw [zpow_add,← zpow_mul,← zpow_mul,mul_comm m,mul_comm n]
  exact Prod.ext (congrArg Multiplicative.ofAdd ((congrArg Degree l).trans (example_6_4_3_degree _)))
    (congrArg Multiplicative.ofAdd ((congrArg Degree r).trans (example_6_4_3_degree _)))
abbrev MatrixOnWindingPairs := p159_l07

def cylinderGroup {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Circle × ℝ) (x : X) :
    FundamentalGroup X x ≃* Z :=
  let f := e.toHomotopyEquiv.trans
    (((HomotopyEquiv.refl Circle).prodCongr (ContractibleSpace.hequiv_unit ℝ).some).trans
      (Homeomorph.prodUnique Circle Unit).toHomotopyEquiv)
  (corollary_7_1_17 f x).trans (exercise_7_1_111 _).symm

theorem exercise_7_3_125_cover {X : Type*} [TopologicalSpace X] {U V : Set X}
    (o : TwoOpen U V) (e : ↥(U ∩ V) ≃ₜ Circle × ℝ) (x : ↥(U ∩ V)) :
    Nonempty (FundamentalGroup ↥(U ∩ V) x ≃* Z) ∧
      GroupPushout (FundamentalGroup.map (inc inter_subset_left) x)
        (FundamentalGroup.map (inc inter_subset_right) x)
        (FundamentalGroup.map (into U) (inc inter_subset_left x))
        (FundamentalGroup.map (into V) (inc inter_subset_right x)) := by
  letI := e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact ⟨⟨cylinderGroup e x⟩,corollary_7_2_7 o x PathConnectedSpace.joined⟩
abbrev CylinderAmalgamation := @exercise_7_3_125_cover

abbrev p159_l15 {F : Type*} [TopologicalSpace F] (S : Finset F) :=
  {f : C(↥S,F) // Function.Injective f}
abbrev Configurations := @p159_l15

abbrev p159_l17 {F : Type*} [TopologicalSpace F] (S : Finset F) :=
  FundamentalGroup (p159_l15 S) ⟨⟨Subtype.val,continuous_subtype_val⟩,Subtype.val_injective⟩
abbrev PureBraids := @p159_l17

def exercise_7_3_126_space (a b c d : ℤ) (_ : a*d-b*c = 1 ∨ a*d-b*c = -1) :=
  Chapter02.definition_2_4_14 (fun z : Torus => (boundaryIn z.1,z.2))
    (fun z : Torus => ((matrixMap a b c d z).1,boundaryIn (matrixMap a b c d z).2))
abbrev SolidTorusGluing := exercise_7_3_126_space

end Laures.ABasicCourseInTopology.Chapter07
