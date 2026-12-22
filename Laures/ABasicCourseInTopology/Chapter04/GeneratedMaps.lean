import Laures.ABasicCourseInTopology.Chapter04.Generated

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Topology
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure ProbeMap (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] where
  map : C(X,Y)

def restrictProbe {P : LocalProbe.{u}} (s : C(P.carrier,X)) (f : ProbeMap X Y) :=
  f.map.comp s

instance : TopologicalSpace (ProbeMap X Y) :=
  ⨅ (P : LocalProbe.{u}) (s : C(P.carrier,X)),
    TopologicalSpace.induced (restrictProbe (Y := Y) s) inferInstance

theorem p089_l20 (f : Z → ProbeMap X Y) :
    Continuous f ↔ ∀ (P : LocalProbe.{u}) (s : C(P.carrier,X)),
      Continuous (fun z => restrictProbe s (f z)) := by
  change Continuous[_, ⨅ (P : LocalProbe.{u}) (s : C(P.carrier,X)),
    TopologicalSpace.induced (restrictProbe (Y := Y) s) inferInstance] f ↔ _
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]
abbrev ProbeInitialTopology := @p089_l20

theorem p089_l23 : Continuous (ProbeMap.mk : C(X,Y) → ProbeMap X Y) :=
  (p089_l20 _).mpr fun _ s => theorem_4_4_5_pre s
abbrev CoarserThanCompactOpen := @p089_l23

abbrev definition_4_5_8 (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :=
  KSpace (ProbeMap X Y)
abbrev KHom := definition_4_5_8

def repack (f : C(X,Y)) : KHom X Y := intoK ⟨f⟩
def runK (f : KHom X Y) : C(X,Y) := (forgetK f).map

theorem runInjective : Function.Injective (runK (X := X) (Y := Y)) := by
  intro f g h
  exact forgetK.injective (congrArg ProbeMap.mk h)

theorem p090_l04 [LocalGeneration X] (g : X → KHom Y Z) :
    Continuous g ↔ ∀ (P : LocalProbe.{u}) (s : C(P.carrier,Y)),
      Continuous (fun x => (runK (g x)).comp s) := by
  constructor
  · intro h
    exact (p089_l20 _).mp (continuousForget.comp h)
  · intro h
    exact liftK (Y := ProbeMap Y Z) (f := fun x => forgetK (g x))
      ((p089_l20 (fun x => forgetK (g x))).mpr h)
abbrev TestGeneratedMaps := @p090_l04

theorem p090_l18 :
    Continuous (fun p : KProd (KHom X Y) X => runK (firstK p) (secondK p)) := by
  rw [WithGeneratedByTopology.continuous_from_iff]
  intro P s
  have h := (p090_l04 (fun z => (s z).1)).mp (continuous_fst.comp s.continuous)
    P (ContinuousMap.snd.comp s)
  exact continuous_eval.comp (h.prodMk continuous_id)
abbrev GeneratedEvaluation := @p090_l18

theorem applyK [LocalGeneration X] {g : X → KHom Y Z} {f : X → Y}
    (hg : Continuous g) (hf : Continuous f) : Continuous (fun x => runK (g x) (f x)) :=
  p090_l18.comp (pairContinuous hg hf)

theorem p090_l09 [LocalGeneration X] (g : X → KHom Y Z) :
    Continuous g ↔ Continuous (fun p : KProd X Y => runK (g (firstK p)) (secondK p)) := by
  refine ⟨fun h => applyK (h.comp firstContinuous) secondContinuous, fun h => ?_⟩
  apply (p090_l04 g).mpr
  intro P s
  letI : LocalGeneration (X × P.carrier) := example_4_5_7
  exact ContinuousMap.continuous_of_continuous_uncurry _ (h.comp
    (pairContinuous continuous_fst (s.continuous.comp continuous_snd)))
abbrev GeneratedAdjunctionCriterion := @p090_l09

def curryK [LocalGeneration X] [LocalGeneration Y] (f : KHom (KProd X Y) Z) :
    KHom X (KHom Y Z) :=
  let g (x : X) := repack (⟨fun y => runK f (pairK x y),
    (runK f).continuous.comp (pairContinuous continuous_const continuous_id)⟩ : C(Y,Z))
  repack ⟨g,(p090_l09 g).mpr (runK f).continuous⟩

def uncurryK (g : KHom X (KHom Y Z)) : KHom (KProd X Y) Z :=
  repack ⟨fun p => runK (runK g (firstK p)) (secondK p),
    applyK ((runK g).continuous.comp firstContinuous) secondContinuous⟩

theorem p090_l21 [LocalGeneration X] [LocalGeneration Y] :
    Continuous (curryK : KHom (KProd X Y) Z → KHom X (KHom Y Z)) := by
  apply (p090_l09 _).mpr
  apply (p090_l09 _).mpr
  exact applyK (X := KProd (KProd (KHom (KProd X Y) Z) X) Y) (Y := KProd X Y) (Z := Z)
    (g := fun p => firstK (firstK p)) (f := fun p => pairK (secondK (firstK p)) (secondK p))
    (firstContinuous.comp firstContinuous)
    (pairContinuous (secondContinuous.comp firstContinuous) secondContinuous)
abbrev GeneratedCurryContinuous := @p090_l21

theorem p090_l24 :
    Continuous (uncurryK : KHom X (KHom Y Z) → KHom (KProd X Y) Z) := by
  apply (p090_l09 _).mpr
  exact applyK (X := KProd (KHom X (KHom Y Z)) (KProd X Y)) (Y := Y) (Z := Z)
    (g := fun p => runK (firstK p) (firstK (secondK p))) (f := fun p => secondK (secondK p))
    (applyK (g := firstK) (f := fun p => firstK (secondK p))
      firstContinuous (firstContinuous.comp secondContinuous))
    (secondContinuous.comp secondContinuous)
abbrev GeneratedUncurryContinuous := @p090_l24

def theorem_4_5_9 (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [LocalGeneration X] [LocalGeneration Y] [LocalGeneration Z] :
    KHom (KProd X Y) Z ≃ₜ KHom X (KHom Y Z) where
  toFun := curryK
  invFun := uncurryK
  left_inv f := runInjective (ContinuousMap.ext fun _ => rfl)
  right_inv g := runInjective (ContinuousMap.ext fun _ =>
    runInjective (ContinuousMap.ext fun _ => rfl))
  continuous_toFun := p090_l21
  continuous_invFun := p090_l24
abbrev GeneratedExponentialHomeomorphism := theorem_4_5_9

end Laures.ABasicCourseInTopology.Chapter04
