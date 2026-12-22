import Kinsey.TopologyOfSurfaces.Chapter09.Homotopies
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

namespace Kinsey.TopologyOfSurfaces.Chapter09
open AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev integers := ModuleCat.of ℤ ℤ
abbrev homology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj integers
abbrev singular (X : Type) [TopologicalSpace X] (k : ℕ) :=
  (homology k).obj (TopCat.of X)

theorem theorem_9_2 {f g : C(X,Y)} (h : f.Homotopic g) (k : ℕ) :
    (homology k).map (TopCat.ofHom f) = (homology k).map (TopCat.ofHom g) := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H integers k
abbrev HomotopyInvariance := @theorem_9_2

def homologyIso (e : X ≃ₕ Y) (k : ℕ) : singular X k ≅ singular Y k where
  hom := (homology k).map (TopCat.ofHom e.toFun)
  inv := (homology k).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp,← TopCat.ofHom_comp,theorem_9_2 e.left_inv,
      TopCat.ofHom_id,CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← Functor.map_comp,← TopCat.ofHom_comp,theorem_9_2 e.right_inv,
      TopCat.ofHom_id,CategoryTheory.Functor.map_id]

def retractEquiv {i : C(X,Y)} {r : C(Y,X)} (h : Function.LeftInverse r i)
    (H : (i.comp r).Homotopic (ContinuousMap.id Y)) : X ≃ₕ Y where
  toFun := i
  invFun := r
  left_inv := by
    rw [show r.comp i = ContinuousMap.id X from ContinuousMap.ext h]
  right_inv := H

theorem exercise_9_1 {A : Set X} (r : C(X,A)) (hr : Retraction A r)
    (H : ((inclusion A).comp r).Homotopic (ContinuousMap.id X)) (k : ℕ) :
    (homology k).map (TopCat.ofHom (inclusion A)) ≫ (homology k).map (TopCat.ofHom r) =
      𝟙 (singular A k) ∧
    (homology k).map (TopCat.ofHom r) ≫ (homology k).map (TopCat.ofHom (inclusion A)) =
      𝟙 (singular X k) := by
  constructor
  · rw [← Functor.map_comp,← TopCat.ofHom_comp,(p192_l34 A r).1 hr,
      TopCat.ofHom_id,CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp,← TopCat.ofHom_comp,theorem_9_2 H,
      TopCat.ofHom_id,CategoryTheory.Functor.map_id]
abbrev InclusionAndRetractionInverseInHomology := @exercise_9_1

theorem theorem_9_5 {A : Set X} (h : DeformationRetract A) (k : ℕ) :
    Nonempty (singular A k ≅ singular X k) := by
  obtain ⟨r,hr,H⟩ := h
  obtain ⟨left,right⟩ := exercise_9_1 r hr H k
  exact ⟨⟨_,_,left,right⟩⟩
abbrev DeformationPreservesHomology := @theorem_9_5

def PointGroups (X : Type) [TopologicalSpace X] :=
  Nonempty (singular X 0 ≅ integers) ∧ ∀ k : ℕ, 0 < k → IsZero (singular X k)

theorem p193_l26 (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    PointGroups X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  refine ⟨⟨asIso ((TopCat.of X).singularHomology₀ε integers)⟩,fun k hk => ?_⟩
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) k integers (TopCat.of Unit) hk.ne').of_iso (homologyIso e k)
abbrev HomologyOfContractibleSpace := p193_l26

end
end Kinsey.TopologyOfSurfaces.Chapter09
