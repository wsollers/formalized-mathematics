import Laures.ABasicCourseInTopology.Chapter11.Barycentric
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory AlgebraicTopology Simplicial Opposite
universe u

abbrev p238_l22 (X : Type u) : FreeAbelianGroup X ≃+ (X →₀ ℤ) :=
  FreeAbelianGroup.equivFinsupp X
abbrev FiniteIntegralCombinations := p238_l22

abbrev p238_l33 : Type u ⥤ AddCommGrpCat.{u} := AddCommGrpCat.free
abbrev FreeGroupFunctor := p238_l33
abbrev p238_l35 : FreeGroupFunctor.{u} ⊣ forget AddCommGrpCat := AddCommGrpCat.adj
abbrev FreeGroupAdjunction := p238_l35

theorem p239_l04 {X A : Type u} [AddCommGroup A] (values : X → A) :
    ∃! extension : FreeAbelianGroup X →+ A,
      ∀ generator, extension (FreeAbelianGroup.of generator) = values generator := by
  refine ⟨FreeAbelianGroup.lift values, fun generator => by simp, ?_⟩
  intro candidate agrees
  ext generator
  simp [agrees]
abbrev ExtendGenerators := @p239_l04

def p239_l09 : SSet.{u} ⥤ SimplicialObject AddCommGrpCat.{u} :=
  (Functor.whiskeringRight _ _ _).obj FreeGroupFunctor
abbrev DegreewiseFreeGroup := p239_l09
def p239_l12 := SingularFunctor.{u} ⋙ DegreewiseFreeGroup
abbrev LinearizedSingular := p239_l12

def underlyingSet (groups : SimplicialObject AddCommGrpCat.{u}) : SSet.{u} :=
  groups ⋙ forget AddCommGrpCat

def p239_l18 (groups : SimplicialObject AddCommGrpCat.{u}) :
    (Functor.const SimplexCategoryᵒᵖ).obj (PUnit.{u + 1}) ⟶ underlyingSet groups where
  app degree := ↾fun _ => (0 : groups.obj degree)
  naturality source target restriction := by
    refine ConcreteCategory.hom_ext _ _ fun point => ?_
    exact (map_zero (groups.map restriction).hom).symm
abbrev ZeroSection := p239_l18

def p239_l19 (space : TopCat.{u}) :=
  SSet.toTop.obj (underlyingSet (LinearizedSingular.obj space))
abbrev RealizedLinearization := p239_l19

-- The complex is built from the groups themselves and normalised because of Errata Laures-044.
abbrev p239_l21 : SimplicialObject AddCommGrpCat.{u} ≌ ChainComplex AddCommGrpCat ℕ :=
  Abelian.DoldKan.equivalence
abbrev NormalizedChainEquivalence := p239_l21

abbrev p239_l24 (groups : SimplicialObject AddCommGrpCat.{u}) :=
  AlternatingFaceMapComplex.obj groups
abbrev UnnormalizedChains := p239_l24

theorem p239_l26_counterexample :
    ¬ Nonempty (FreeAbelianGroup (ZMod 1) ≃+ ZMod 1) := by
  rintro ⟨equivalence⟩
  have equal : FreeAbelianGroup.of (0 : ZMod 1) = 0 :=
    equivalence.injective (Subsingleton.elim _ _)
  have coefficients := congrArg (FreeAbelianGroup.lift (fun _ : ZMod 1 => (1 : ℤ))) equal
  simp at coefficients
abbrev FreeOnZeroGroupIsNotZero := p239_l26_counterexample

theorem p239_l34 (groups : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    (UnnormalizedChains groups).d (n + 1) n =
      ∑ index : Fin (n + 2), (-1 : ℤ) ^ index.val • groups.δ index :=
  AlternatingFaceMapComplex.obj_d_eq groups n
abbrev AlternatingBoundary := p239_l34

theorem p239_l39 (groups : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AlternatingFaceMapComplex.objD groups (n + 1) ≫
      AlternatingFaceMapComplex.objD groups n = 0 :=
  AlternatingFaceMapComplex.d_squared groups n
abbrev BoundarySquared := p239_l39

def p239_l43 (space : TopCat.{u}) (n : ℕ) : AddCommGrpCat.{u} :=
  (UnnormalizedChains (LinearizedSingular.obj space)).homology n
abbrev IntegralSingularHomology := p239_l43

def p240_l07 (coefficients : AddCommGrpCat.{u}) (n : ℕ) : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
  (singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj coefficients
abbrev HomologyWithCoefficients := p240_l07

def dualCoboundary (complex : ChainComplex AddCommGrpCat.{u} ℕ)
    (coefficients : AddCommGrpCat.{u}) (n : ℕ) :
    AddCommGrpCat.of (complex.X n ⟶ coefficients) ⟶
      AddCommGrpCat.of (complex.X (n + 1) ⟶ coefficients) :=
  AddCommGrpCat.ofHom {
    toFun := fun cochain => complex.d (n + 1) n ≫ cochain
    map_zero' := by simp
    map_add' := fun left right => by simp }

def singularCochains (space : TopCat.{u}) (coefficients : AddCommGrpCat.{u}) :
    CochainComplex AddCommGrpCat.{u} ℕ := by
  let complex := UnnormalizedChains (LinearizedSingular.obj space)
  refine CochainComplex.of (fun n => AddCommGrpCat.of (complex.X n ⟶ coefficients))
    (dualCoboundary complex coefficients) ?_
  intro n
  refine ConcreteCategory.hom_ext _ _ fun cochain => ?_
  change complex.d (n + 2) (n + 1) ≫ complex.d (n + 1) n ≫ cochain = 0
  rw [← Category.assoc, complex.d_comp_d, Limits.zero_comp]

def p240_l08 (space : TopCat.{u}) (coefficients : AddCommGrpCat.{u}) (n : ℕ) :=
  (singularCochains space coefficients).homology n
abbrev CohomologyWithCoefficients := p240_l08

end Laures.ABasicCourseInTopology.Chapter11
