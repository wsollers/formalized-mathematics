import Laures.ABasicCourseInTopology.Chapter09.MappingFibrations
import Laures.ABasicCourseInTopology.Chapter11.MovingBasepoint

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter06 Chapter07 Chapter11 Set Topology
open scoped unitInterval ContinuousMap

universe u

section Transport
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma homotopicBijective {f g : C(X,Y)} (homotopy : f.Homotopic g) (x : X) (n : ℕ)
    (bijective : Function.Bijective (inducedMap f x n)) :
    Function.Bijective (inducedMap g x n) := by
  obtain ⟨H⟩ := homotopy
  let along (a : ↥(GenLoop (Fin n) X x)) : (loopImage f a).val.Homotopy (loopImage g a).val :=
    H.comp (ContinuousMap.Homotopy.refl a.val)
  have track (a : ↥(GenLoop (Fin n) X x)) (t : I) (z : Box n) (edge : z ∈ Cube.boundary (Fin n)) :
      along a (t,z) = H.evalAt x t := congrArg (fun v => H (t,v)) (a.property z edge)
  constructor
  · intro c d equal
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    obtain ⟨b,rfl⟩ := Quotient.exists_rep d
    exact bijective.1 (Quotient.sound (sameTrack (H.evalAt x).symm (along a).symm (along b).symm
      (fun t => track a (σ t)) (fun t => track b (σ t)) (Quotient.exact equal)))
  · intro c
    obtain ⟨b,rfl⟩ := Quotient.exists_rep c
    obtain ⟨d,F,side⟩ := moveAlong (H.evalAt x).symm b
    obtain ⟨c,hc⟩ := bijective.2 ⟦d⟧
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    refine ⟨⟦a⟧,Quotient.sound (sameTrack (H.evalAt x) (along a) F.symm (track a) ?_
      (Quotient.exact hc))⟩
    intro t z edge
    exact (side (σ t) z edge).trans (congrArg (H.evalAt x) (unitInterval.symm_symm t))

theorem homotopicAcyclic {f g : C(X,Y)} (homotopy : f.Homotopic g) (acyclic : AcyclicMap f) :
    AcyclicMap g :=
  ⟨(congrArg Function.Bijective (HomotopicComponentMaps homotopy)).mp acyclic.1,
    fun x n => homotopicBijective homotopy x (n+1) (acyclic.2 x n)⟩

theorem acyclicComp {f : C(X,Y)} {g : C(Y,Z)} (first : AcyclicMap f) (second : AcyclicMap g) :
    AcyclicMap (g.comp f) := by
  constructor
  · have equal : OnComponents (g.comp f) = OnComponents g ∘ OnComponents f := by
      funext c
      obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective c
      rfl
    rw [equal]
    exact second.1.comp first.1
  · intro x n
    have equal : inducedMap (g.comp f) x (n+1) =
        inducedMap g (f x) (n+1) ∘ inducedMap f x (n+1) := by
      funext c
      obtain ⟨a,rfl⟩ := Quotient.exists_rep c
      rfl
    change Function.Bijective (inducedMap (g.comp f) x (n+1))
    rw [equal]
    exact (second.2 (f x) n).comp (first.2 x n)
end Transport

section PathsFrom
variable {A E : Type*} [TopologicalSpace A] [TopologicalSpace E]

-- Paths in E whose start is the image of a marked point of A.
def PathsFrom (s : C(A,E)) := {u : A × Paths E // u.2 0 = s u.1}
instance (s : C(A,E)) : TopologicalSpace (PathsFrom s) := inferInstanceAs (TopologicalSpace (Subtype _))

def startMark (s : C(A,E)) : C(PathsFrom s,A) := ⟨fun u => u.val.1,continuous_subtype_val.fst⟩
def finish (s : C(A,E)) : C(PathsFrom s,E) :=
  ⟨fun u => u.val.2 1,(continuous_eval_const _).comp continuous_subtype_val.snd⟩
def still (s : C(A,E)) : C(A,PathsFrom s) :=
  ⟨fun a => ⟨(a,ContinuousMap.const I (s a)),rfl⟩,
    (continuous_id.prodMk (ContinuousMap.const'.continuous.comp s.continuous)).subtype_mk _⟩

def retractPaths (s : C(A,E)) : ((still s).comp (startMark s)).Homotopy (ContinuousMap.id _) where
  toFun v := ⟨(v.2.val.1,⟨fun t => v.2.val.2 (v.1 * t),by fun_prop⟩),
    (congrArg v.2.val.2 (mul_zero v.1)).trans v.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_snd.subtype_val.fst.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact (continuous_fst.snd.subtype_val.snd).eval (continuous_fst.fst.mul continuous_snd)
  map_zero_left u := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
    (congrArg u.val.2 (zero_mul t)).trans u.property))
  map_one_left u := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
    congrArg u.val.2 (one_mul t)))

def pathsEquivalence (s : C(A,E)) : PathsFrom s ≃ₕ A where
  toFun := startMark s
  invFun := still s
  left_inv := ⟨retractPaths s⟩
  right_inv := .refl _

-- First lift the endpoint, then use the endpoint fibration to drag the path.
theorem finishFibration {B : Type*} [TopologicalSpace B] (s : C(A,E)) (r : C(E,B))
    (fibration : SerreFibration r) : SerreFibration (r.comp (finish s)) := by
  refine ⟨(r.comp (finish s)).continuous,fun n initial motion start => ?_⟩
  obtain ⟨ends,over,first⟩ := fibration.2 n ((finish s).comp initial) motion start
  let paths : C(Box n,Paths E) := ⟨fun z => (initial z).val.2,initial.continuous.subtype_val.snd⟩
  let marks : C(Box n,A) := (startMark s).comp initial
  obtain ⟨lift,track,base⟩ := example_9_5_6.2 n paths
    (⟨fun u => (s (marks u.2),ends u),(s.continuous.comp (marks.continuous.comp continuous_snd)).prodMk
      ends.continuous⟩ : C(I × Box n,E × E))
    (fun z => Prod.ext (initial z).property.symm (first z))
  exact ⟨⟨fun u => ⟨(marks u.2,lift u),congrArg Prod.fst (congrFun track u)⟩,
    ((marks.continuous.comp continuous_snd).prodMk lift.continuous).subtype_mk _⟩,
    funext fun u => (congrArg (fun v : E × E => r v.2) (congrFun track u)).trans (congrFun over u),
    fun z => Subtype.ext (Prod.ext rfl (base z))⟩
end PathsFrom

-- Factor the map into the pulled back total space through its path
-- space. The second factor is an acyclic fibration over B, so the
-- defining lifting property gives a section extending the first factor.
theorem p211_l25_acyclic {A B X Y : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] (inclusion : C(A,B))
    (cofibration : Cofibration.{u,u,u,u} inclusion) (acyclic : AcyclicMap inclusion)
    (projection : C(X,Y)) (fibration : SerreFibration projection) :
    LeftLifting inclusion projection := by
  intro top bottom square
  let s : C(A,FiberProduct bottom projection) :=
    ⟨fun a => ⟨(inclusion a,top a),(DFunLike.congr_fun square a).symm⟩,
      (inclusion.continuous.prodMk top.continuous).subtype_mk _⟩
  let r : C(FiberProduct bottom projection,B) := leftProjection bottom projection
  have pulled : SerreFibration r := PullbackFibration projection bottom fibration
  let q := r.comp (finish s)
  have factor : AcyclicMap q := by
    refine homotopicAcyclic ?_ (acyclicComp (HomotopyEquivalenceIsWeak (pathsEquivalence s)) acyclic)
    exact ContinuousMap.Homotopic.comp (.refl q) ⟨retractPaths s⟩
  obtain ⟨lift,upper,lower⟩ := cofibration q (finishFibration s r pulled) factor (still s)
    (ContinuousMap.id B) (ContinuousMap.ext fun _ => rfl)
  let rise := (rightProjection bottom projection).comp ((finish s).comp lift)
  refine ⟨rise,ContinuousMap.ext fun a => ?_,ContinuousMap.ext fun b => ?_⟩
  · exact congrArg (fun v => rightProjection bottom projection (finish s v)) (DFunLike.congr_fun upper a)
  · exact (finish s (lift b)).property.symm.trans (congrArg bottom (DFunLike.congr_fun lower b))
abbrev AcyclicCofibrationLifts := @p211_l25_acyclic

end Laures.ABasicCourseInTopology.Chapter09
