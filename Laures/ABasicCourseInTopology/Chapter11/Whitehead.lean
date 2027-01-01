import Laures.ABasicCourseInTopology.Chapter09.AcyclicCofibrations
import Laures.ABasicCourseInTopology.Chapter09.CellCofibrations

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open Chapter06 Chapter09 CategoryTheory Limits Set Topology
open scoped unitInterval ContinuousMap

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma acyclicFirst {f : C(X,Y)} {g : C(Y,Z)} (second : AcyclicMap g)
    (both : AcyclicMap (g.comp f)) : AcyclicMap f := by
  constructor
  · have equal : OnComponents (g.comp f) = OnComponents g ∘ OnComponents f := by
      funext c
      obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective c
      rfl
    have composed : Function.Bijective (OnComponents g ∘ OnComponents f) := equal ▸ both.1
    exact (second.1.of_comp_iff' _).mp composed
  · intro x n
    have equal : inducedMap (g.comp f) x (n+1) =
        inducedMap g (f x) (n+1) ∘ inducedMap f x (n+1) := by
      funext c
      obtain ⟨a,rfl⟩ := Quotient.exists_rep c
      rfl
    have composed : Function.Bijective (inducedMap g (f x) (n+1) ∘ inducedMap f x (n+1)) :=
      equal ▸ both.2 x n
    exact (Function.Bijective.of_comp_iff' (second.2 (f x) n) _).mp composed

lemma identityAcyclic : AcyclicMap (ContinuousMap.id X) :=
  HomotopyEquivalenceIsWeak (ContinuousMap.HomotopyEquiv.refl X)

-- Replace the map by an acyclic fibration. The target is built from
-- cells, so its identity lifts.
lemma rightInverse (cells : TopCat.CWComplex (TopCat.of Y)) (f : C(X,Y)) (weak : WeakEquivalence f) :
    ∃ g : C(Y,X), (f.comp g).Homotopic (ContinuousMap.id Y) := by
  let q := (ContinuousMap.id Y).comp (finish f)
  have fibration : SerreFibration q := by
    refine finishFibration f (ContinuousMap.id Y) ⟨continuous_id,fun _ initial motion start => ?_⟩
    exact ⟨motion,rfl,start⟩
  have related : ((f.comp (startMark f))).Homotopic q :=
    ContinuousMap.Homotopic.comp (.refl q) ⟨retractPaths f⟩
  have acyclic : AcyclicMap q := homotopicAcyclic related
    (acyclicComp (HomotopyEquivalenceIsWeak (pathsEquivalence f)) weak)
  let empty := (initial.to (TopCat.of (PathsFrom f))).hom
  obtain ⟨section',_,over⟩ := RelativeComplexCofibration _ cells q fibration acyclic empty
    (ContinuousMap.id Y) (congrArg TopCat.Hom.hom
      (initialIsInitial.hom_ext (initial.to _ ≫ TopCat.ofHom q) (initial.to (TopCat.of Y) ≫
        TopCat.ofHom (ContinuousMap.id Y))))
  refine ⟨(startMark f).comp section',?_⟩
  have moved : ((f.comp (startMark f)).comp section').Homotopic (q.comp section') :=
    related.comp (.refl section')
  rwa [over] at moved

theorem p236_l08 (source : TopCat.CWComplex (TopCat.of X)) (target : TopCat.CWComplex (TopCat.of Y))
    (f : C(X,Y)) (weak : WeakEquivalence f) : ∃ e : X ≃ₕ Y, e.toFun = f := by
  obtain ⟨g,right⟩ := rightInverse target f weak
  have back : WeakEquivalence g := acyclicFirst weak (homotopicAcyclic right.symm identityAcyclic)
  obtain ⟨h,left⟩ := rightInverse source g back
  have same : h.Homotopic f := by
    have first : (f.comp (g.comp h)).Homotopic f := .comp (.refl f) left
    have second : ((f.comp g).comp h).Homotopic h := .comp right (.refl h)
    exact second.symm.trans first
  exact ⟨⟨f,g,(ContinuousMap.Homotopic.comp (.refl g) same.symm).trans left,right⟩,rfl⟩
abbrev WeakEquivalenceOfComplexes := @p236_l08

end Laures.ABasicCourseInTopology.Chapter11
