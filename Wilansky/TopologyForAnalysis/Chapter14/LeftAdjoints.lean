import Wilansky.TopologyForAnalysis.Chapter14.CompactArrows
import Wilansky.TopologyForAnalysis.Chapter14.HausdorffArrows
import Wilansky.TopologyForAnalysis.Chapter14.PlankEdges

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open CategoryTheory Set Filter Topology Chapter06 Chapter08
universe u

def discreteArrows (S : Type u) (X : HausdorffCategory.{u}) :
    (discreteHaus S ⟶ X) ≃ (S ⟶ ForgetHausdorffStructure.obj X) where
  toFun f := TypeCat.ofHom f.hom
  invFun f := ObjectProperty.homMk (TopCat.ofHom (X := TopCat.discrete.obj S) (Y := X.obj)
    ⟨f,continuous_of_discreteTopology⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def discreteFunctor : Type u ⥤ HausdorffCategory.{u} :=
  Adjunction.leftAdjointOfEquiv (G := ForgetHausdorffStructure) discreteArrows
    (fun _ _ _ _ _ => rfl)
def problem_14_3_108 : discreteFunctor.{u} ⊣ ForgetHausdorffStructure :=
  Adjunction.adjunctionOfEquivLeft discreteArrows (fun _ _ _ _ _ => rfl)
abbrev DiscreteAdjunction := problem_14_3_108 -- 334:40-44 | Every underlying function from a discrete space is continuous. | CategoryTheory.Adjunction.adjunctionOfEquivLeft

theorem problem_14_3_117 : ¬ ∃ G, Nonempty (G ⊣ discreteFunctor.{0}) := by
  rintro ⟨G,⟨adj⟩⟩
  let projections (n : ℕ) : asHaus (ℕ → Bool) ⟶ discreteFunctor.obj Bool :=
    ObjectProperty.homMk (TopCat.ofHom (X := ℕ → Bool) (Y := TopCat.discrete.obj Bool)
      ⟨fun x => x n,(show Continuous (id : Bool → TopCat.discrete.obj Bool) from
        continuous_of_discreteTopology).comp (continuous_apply n)⟩)
  obtain ⟨b,hits,_⟩ := problem_14_3_116 adj (problem_14_3_112_sets (fun _ : ℕ => Bool))
    (asHaus (ℕ → Bool)) projections
  have same (x : ℕ → Bool) : b.hom x = x := by
    funext n
    exact congrArg (fun f : asHaus (ℕ → Bool) ⟶ discreteFunctor.obj Bool => f.hom x) (hits n)
  apply problem_6_4_101_a (I := ℕ) (A := fun _ => Bool)
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have opened : IsOpen ({x} : Set (TopCat.discrete.obj (ℕ → Bool))) := isOpen_discrete _
  have equal : b.hom ⁻¹' {x} = ({x} : Set (ℕ → Bool)) := by
    ext y
    change b.hom y = x ↔ y = x
    exact ⟨fun h => (same y).symm.trans h,fun h => (same y).trans h⟩
  rw [← equal]
  exact opened.preimage b.hom.hom.continuous
abbrev DiscreteHasNoLeftAdjoint := problem_14_3_117 -- 335:33-34 | Preserving the countable Boolean product would isolate every point of the Cantor cube.

abbrev asTych (X : Type u) [TopologicalSpace X] [T35Space X] : TychonoffObjects :=
  ⟨TopCat.of X,inferInstanceAs (T35Space X)⟩
def firstNat : asTych (ℕ × ℕ) ⟶ asTych ℕ :=
  ObjectProperty.homMk (TopCat.ofHom ⟨Prod.fst,continuous_fst⟩)
def secondNat : asTych (ℕ × ℕ) ⟶ asTych ℕ :=
  ObjectProperty.homMk (TopCat.ofHom ⟨Prod.snd,continuous_snd⟩)

theorem problem_14_3_118 : ¬ ∃ G, Nonempty (G ⊣ BetaFunctor.{0}) := by
  rintro ⟨G,⟨adj⟩⟩
  let K := CompHaus.of (Beta ℕ × Beta ℕ)
  let P := BetaFunctor.obj (asTych (ℕ × ℕ))
  let N := BetaFunctor.obj (asTych ℕ)
  let left : K ⟶ N := CompHausLike.ofHom _ ⟨Prod.fst,continuous_fst⟩
  let right : K ⟶ N := CompHausLike.ofHom _ ⟨Prod.snd,continuous_snd⟩
  let p : P ⟶ N := BetaFunctor.map firstNat
  let q : P ⟶ N := BetaFunctor.map secondNat
  let project : P ⟶ K := CompHausLike.ofHom _
    ⟨fun x => (p x,q x),p.hom.hom.continuous.prodMk q.hom.hom.continuous⟩
  have unique (T : CompHaus.{0}) (a b : T ⟶ P)
      (first : a ≫ p = b ≫ p) (second : a ≫ q = b ≫ q) : a = b := by
    apply (adj.homEquiv T (asTych (ℕ × ℕ))).symm.injective
    have tests (r : asTych (ℕ × ℕ) ⟶ asTych ℕ)
        (equal : a ≫ BetaFunctor.map r = b ≫ BetaFunctor.map r) :=
      congrArg (adj.homEquiv T (asTych ℕ)).symm equal
    have firstEq := tests firstNat first
    have secondEq := tests secondNat second
    rw [adj.homEquiv_naturality_right_symm,adj.homEquiv_naturality_right_symm] at firstEq secondEq
    apply ObjectProperty.hom_ext
    apply TopCat.hom_ext
    exact ContinuousMap.ext fun t => Prod.ext
      (congrArg (fun f : G.obj T ⟶ asTych ℕ => f.hom t) firstEq)
      (congrArg (fun f : G.obj T ⟶ asTych ℕ => f.hom t) secondEq)
  let a := (adj.homEquiv K (asTych ℕ)).symm left
  let b := (adj.homEquiv K (asTych ℕ)).symm right
  let pair : G.obj K ⟶ asTych (ℕ × ℕ) := ObjectProperty.homMk
    (TopCat.ofHom ⟨fun t => (a.hom t,b.hom t),a.hom.hom.continuous.prodMk b.hom.hom.continuous⟩)
  let lift : K ⟶ P := adj.homEquiv K (asTych (ℕ × ℕ)) pair
  have lp : lift ≫ p = left := by
    rw [show lift ≫ p = _ from (adj.homEquiv_naturality_right pair firstNat).symm]
    exact (adj.homEquiv K (asTych ℕ)).apply_symm_apply left
  have lq : lift ≫ q = right := by
    rw [show lift ≫ q = _ from (adj.homEquiv_naturality_right pair secondNat).symm]
    exact (adj.homEquiv K (asTych ℕ)).apply_symm_apply right
  have inverse : K ≅ P := {
    hom := lift
    inv := project
    hom_inv_id := by
      apply ConcreteCategory.coe_ext
      funext x
      have first := CategoryTheory.congr_fun lp x
      have second := CategoryTheory.congr_fun lq x
      change (p (lift x) : Beta ℕ) = (x : Beta ℕ × Beta ℕ).1 at first
      change (q (lift x) : Beta ℕ) = (x : Beta ℕ × Beta ℕ).2 at second
      change ((p (lift x),q (lift x)) : Beta ℕ × Beta ℕ) = x
      exact Prod.ext first second
    inv_hom_id := unique P _ _ (by rw [Category.assoc,lp,Category.id_comp]; rfl)
      (by rw [Category.assoc,lq,Category.id_comp]; rfl) }
  exact problem_14_1_106_b ⟨CompHausLike.homeoOfIso inverse⟩
abbrev BetaHasNoLeftAdjoint := problem_14_3_118 -- 335:35-36 | Transposing the two projections would identify beta of the square with the square of beta.

theorem p332_l35 :
    ∃ f : C(ℕ,({-1,1} : Set ℝ)), ¬ ∃ F : C(OnePoint ℕ,({-1,1} : Set ℝ)),
      ∀ n : ℕ, F n = f n := by
  let f : C(ℕ,({-1,1} : Set ℝ)) :=
    ⟨fun n => ⟨2 * parityReal n - 1,by unfold parityReal; split <;> norm_num⟩,
      continuous_of_discreteTopology⟩
  refine ⟨f,?_⟩
  rintro ⟨F,agrees⟩
  let decode : C(OnePoint ℕ,ℝ) := ⟨fun x => ((F x).val+1)/2,by fun_prop⟩
  apply alternatingHasNoLimit (decode OnePoint.infty)
  apply ((decode.continuous.tendsto _).comp naturalEndpoint).congr
  intro n
  change ((F n).val+1)/2 = parityReal n
  rw [agrees]; change (2 * parityReal n - 1 + 1)/2 = _; ring
abbrev OnePointCannotExtendAllArrows := p332_l35 -- 332:35-38 | Alternation into a compact two-point space has no continuous value at infinity.

end Wilansky.TopologyForAnalysis.Chapter14
