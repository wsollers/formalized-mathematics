import Laures.ABasicCourseInTopology.Chapter06.Paths
import Laures.ABasicCourseInTopology.Chapter02.SquareQuotients
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Chapter02 Function Set Topology
open scoped unitInterval

abbrev definition_6_1_4_free (X : Type*) [TopologicalSpace X] := C(Circle,X)
abbrev FreeLoops := definition_6_1_4_free

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]

def around : C(I,Circle) := ⟨turn,turn_identification.continuous⟩

theorem descendCircle (a : C(T,Paths X)) (h : ∀ t, a t 0 = a t 1) :
    ∃! b : C(T,FreeLoops X), ∀ t s, b t (turn s) = a t s := by
  let p := Prod.map (id : T → T) turn
  have hp : IsProperMap p := isProperMap_id.prodMap turn_identification.continuous.isProperMap
  have hq : IsQuotientMap p := hp.isClosedMap.isQuotientMap hp.continuous
    (fun ⟨t,z⟩ => by obtain ⟨s,rfl⟩ := turn_identification.surjective z; exact ⟨(t,s),rfl⟩)
  let F : T × Circle → X := fun z => a z.1 (surjInv turn_identification.surjective z.2)
  have e (t : T) (s : I) : F (t,turn s) = a t s := by
    let u := surjInv turn_identification.surjective (turn s)
    change a t u = a t s
    rcases (example_2_4_7_kernel u s).mp (surjInv_eq turn_identification.surjective _) with
      eq|⟨hu,hs⟩
    · rw [eq]
    simp only [mem_insert_iff,mem_singleton_iff] at hu hs
    rcases hu with hu|hu <;> rcases hs with hs|hs <;> rw [hu,hs] <;> simp [h t]
  have hc : Continuous F := hq.continuous_iff.mpr (by
    rw [show F ∘ p = ⇑a.uncurry from funext fun z => e z.1 z.2]
    exact a.uncurry.continuous)
  refine ⟨(⟨F,hc⟩ : C(T × Circle,X)).curry,e,?_⟩
  intro b hb
  ext t z
  obtain ⟨s,rfl⟩ := turn_identification.surjective z
  exact (hb t s).trans (e t s).symm

theorem exercise_6_1_99 (a : C(T,Paths X)) (b : C(T,X))
    (h : ∀ t, p109_l20 (a t) = (b t,b t)) :
    ∃! l : C(T,FreeLoops X), (∀ t, (l t).comp around = a t) ∧ (∀ t, l t 1 = b t) := by
  obtain ⟨l,hl,hu⟩ := descendCircle a fun t =>
    (congrArg Prod.fst (h t)).trans (congrArg Prod.snd (h t)).symm
  refine ⟨l,⟨fun t => ContinuousMap.ext (hl t),fun t => ?_⟩,fun k hk =>
    hu k (fun t s => DFunLike.congr_fun (hk.1 t) s)⟩
  rw [← p041_l30.1, hl]
  exact congrArg Prod.fst (h t)
abbrev FreeLoopPullback := @exercise_6_1_99

theorem exercise_6_1_99_square :
    Continuous (fun f : FreeLoops X => f.comp around) ∧
    Continuous (fun f : FreeLoops X => f 1) ∧
    ∀ f : FreeLoops X, p109_l20 (f.comp around) = (f 1,f 1) :=
  ⟨ContinuousMap.continuous_precomp _,continuous_eval_const _,
    fun f => Prod.ext (congrArg f p041_l30.1) (congrArg f p041_l30.2)⟩
abbrev ContinuousLoopSquare := @exercise_6_1_99_square

def exercise_6_1_99_fiber (x : X) : {f : FreeLoops X // f 1 = x} ≃ₜ BasedLoops x := by
  let a : C(BasedLoops x,Paths X) := ⟨fun p => p.toContinuousMap,continuous_induced_dom⟩
  let h := descendCircle a (fun p => p.source.trans p.target.symm)
  let b := h.exists.choose
  have hb : ∀ p s, b p (turn s) = a p s := h.exists.choose_spec
  exact {
    toFun := fun f => ⟨f.val.comp around,(congrArg f.val p041_l30.1).trans f.property,
      (congrArg f.val p041_l30.2).trans f.property⟩
    invFun := fun p => ⟨b p,by rw [← p041_l30.1,hb]; exact p.source⟩
    continuous_toFun := continuous_induced_rng.mpr
      ((ContinuousMap.continuous_precomp around).comp continuous_subtype_val)
    continuous_invFun := b.continuous.subtype_mk (fun p => by
      rw [← p041_l30.1,hb]; exact p.source)
    left_inv := by
      intro f
      apply Subtype.ext
      ext z
      obtain ⟨s,rfl⟩ := turn_identification.surjective z
      exact hb _ s
    right_inv := fun p => Path.ext (funext (hb p)) }
abbrev FreeLoopFiber := @exercise_6_1_99_fiber

def p112_l07 : (Σ x : X, BasedLoops x) ≃ FreeLoops X :=
  (Equiv.sigmaCongrRight fun x => (exercise_6_1_99_fiber x).symm.toEquiv).trans
    (Equiv.sigmaFiberEquiv fun p : FreeLoops X => p 1)
abbrev FreeLoopsPartition := @p112_l07

theorem p112_l08 : ¬ Continuous (p112_l07 (X := ℝ)).symm := by
  classical
  let f : (Σ x : ℝ, BasedLoops x) → Bool := fun z => decide (z.1 = 0)
  have hf : Continuous f := continuous_sigma fun x => continuous_const (y := decide (x = 0))
  intro h
  have he := Chapter03.p051_l09 _ (hf.comp (h.comp (ContinuousMap.continuous_const' (X := Circle))))
    (0 : ℝ) 1
  change decide ((0 : ℝ) = 0) = decide ((1 : ℝ) = 0) at he
  simp at he
abbrev LoopPartitionNeedNotBeTopological := p112_l08

end Laures.ABasicCourseInTopology.Chapter06
