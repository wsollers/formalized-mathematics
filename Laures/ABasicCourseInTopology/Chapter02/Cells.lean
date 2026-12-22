import Laures.ABasicCourseInTopology.Chapter02.Pushout
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Set Metric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev p044_l23 (n : ℕ) := closedBall (0 : Rn n) 1
abbrev Disk := p044_l23
abbrev Rim (n : ℕ) := sphere (0 : Rn n) 1

theorem disk_norm {n : ℕ} {x : Rn n} : x ∈ Disk n ↔ ‖x‖ ≤ 1 := by
  simp [Disk,p044_l23,mem_closedBall]
theorem rim_norm {n : ℕ} {x : Rn n} : x ∈ Rim n ↔ ‖x‖ = 1 := by
  simp [Rim,mem_sphere]

def rimIn (n : ℕ) : C(↥(Rim n),↥(Disk n)) :=
  ⟨fun x => ⟨x.val,disk_norm.mpr (rim_norm.mp x.property).le⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem rim_closed (n : ℕ) : IsClosedEmbedding (rimIn n) :=
  (rimIn n).continuous.isClosedEmbedding fun _ _ h =>
    Subtype.ext (congrArg (fun x : Disk n => x.val) h)

abbrev definition_2_4_17 {n : ℕ} (f : C(↥(Rim n),X)) := Pushout f (rimIn n)
abbrev AttachCell := @definition_2_4_17

theorem figure_2_9 {n : ℕ} (f : C(↥(Rim n),X)) (a : Rim n) :
    pushLeft f (rimIn n) (f a) = pushRight f (rimIn n) (rimIn n a) :=
  pushCommutes f (rimIn n) a
abbrev CellSeam := @figure_2_9

theorem p046_l10 {n : ℕ} (f : C(↥(Rim n),X)) (g : C(X,Y)) (u : C(↥(Disk n),Y)) :
    (∃! k : C(AttachCell f,Y), k ∘ pushLeft f (rimIn n) = g ∧
      k ∘ pushRight f (rimIn n) = u) ↔ g ∘ f = u ∘ rimIn n := by
  refine ⟨?_,theorem_2_4_15 f (rimIn n) g u⟩
  rintro ⟨k,⟨hg,hu⟩,_⟩
  exact funext fun a => (congrFun hg (f a)).symm.trans
    ((congrArg k (figure_2_9 f a)).trans (congrFun hu (rimIn n a)))
abbrev CellExtensionCriterion := @p046_l10

theorem p046_l13 {n m : ℕ} (f : C(↥(Rim n),X)) (g : C(↥(Rim m),AttachCell f))
    (v : C(X,Y)) (u : C(↥(Disk n),Y)) (w : C(↥(Disk m),Y))
    (h : v ∘ f = u ∘ rimIn n)
    (h' : pushDesc f (rimIn n) v u h ∘ g = w ∘ rimIn m) :
    ∃! k : C(AttachCell g,Y),
      (k ∘ pushLeft g (rimIn m)) ∘ pushLeft f (rimIn n) = v ∧
      (k ∘ pushLeft g (rimIn m)) ∘ pushRight f (rimIn n) = u ∧
      k ∘ pushRight g (rimIn m) = w := by
  let b := pushDesc f (rimIn n) v u h
  obtain ⟨k,⟨hk,hw⟩,uniq⟩ := (p046_l10 g b w).mpr h'
  refine ⟨k,⟨by rw [hk] <;> rfl,by rw [hk] <;> rfl,hw⟩,?_⟩
  rintro l ⟨hl,hr,hm⟩
  have H : (l.comp (pushLeft g (rimIn m))) = b := by
    obtain ⟨_,_,unique⟩ := (p046_l10 f v u).mpr h
    exact (unique (l.comp (pushLeft g (rimIn m))) ⟨hl,hr⟩).trans
      (unique b ⟨rfl,rfl⟩).symm
  exact uniq l ⟨funext fun x => congrArg (fun a : C(AttachCell f,Y) => a x) H,hm⟩
abbrev TwoSuccessiveAttachments := @p046_l13

theorem exercise_2_4_47 {n : ℕ} (f : C(↥(Rim n),X)) :
    IsClosedEmbedding (pushLeft f (rimIn n)) :=
  pushLeftClosed f (rimIn n) f.continuous (rim_closed n)
abbrev ClosedInclusionAfterAttachment := @exercise_2_4_47

structure p046_l21 (V E : Type*) where
  source : E → V
  target : E → V
abbrev DirectedMultigraph := p046_l21

abbrev p046_l24 {V E : Type*} (Q : DirectedMultigraph V E) :=
  Pushout (fun z : Σ _ : E, Bool =>
    WithTopology.toTopology (⊥ : TopologicalSpace V) (if z.2 then Q.target z.1 else Q.source z.1))
    (fun z : Σ _ : E, Bool =>
      (⟨z.1,if z.2 then 1 else 0⟩ : Σ _ : E, ↥unitInterval))
abbrev GraphRealization := @p046_l24

theorem p046_l30 (m n : ℕ) :
    frontier (Disk m ×ˢ Disk n) = Rim m ×ˢ Disk n ∪ Disk m ×ˢ Rim n := by
  rw [frontier_prod_eq,union_comm]
  simp only [Disk,p044_l23,Rim,isClosed_closedBall.closure_eq,
    frontier_closedBall _ one_ne_zero]
abbrev BoundaryOfDiskProduct := p046_l30

theorem p047_l10 (m n : ℕ) :
    (Rim m ×ˢ Disk n) ∩ (Disk m ×ˢ Rim n) = Rim m ×ˢ Rim n := by
  ext ⟨x,y⟩
  exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h =>
    ⟨⟨h.1,disk_norm.mpr (rim_norm.mp h.2).le⟩,⟨disk_norm.mpr (rim_norm.mp h.1).le,h.2⟩⟩⟩
abbrev CommonRim := p047_l10

variable {m n : ℕ}

def surgeryRemainder (e : (↥(Rim m) × ↥(Disk n)) → X) : Set X :=
  (e '' {z | ‖z.2.val‖ < 1})ᶜ

def retainedSeam (e : (↥(Rim m) × ↥(Disk n)) → X) (he : IsEmbedding e)
    (z : ↥(Rim m) × ↥(Rim n)) : surgeryRemainder e :=
  ⟨e (z.1,rimIn n z.2),by
    rintro ⟨w,hw,h⟩
    have eq := he.injective h
    subst w
    exact (rim_norm.mp z.2.property).not_lt hw⟩

abbrev p047_l11 (e : (↥(Rim m) × ↥(Disk n)) → X) (he : IsEmbedding e) :=
  Pushout (retainedSeam e he)
    (fun z : ↥(Rim m) × ↥(Rim n) => (rimIn m z.1,z.2))
abbrev Surgery := @p047_l11

theorem p047_l14 (e : (↥(Rim m) × ↥(Disk n)) → X) (he : IsEmbedding e) :
    IsEmbedding (retainedSeam e he) := by
  have hi : IsEmbedding (fun z : ↥(Rim m) × ↥(Rim n) => (z.1,rimIn n z.2)) :=
    IsEmbedding.id.prodMap (rim_closed n).isEmbedding
  exact IsEmbedding.subtypeVal.of_comp_iff.mp (he.comp hi)
abbrev RetainedBoundaryEmbedding := @p047_l14

abbrev p047_l16 (k : Fin 2)
    (e : ↥(Rim (k.val+1)) × ↥(Disk (1-k.val)) → (↥(UnitSphere 1) ⊕ ↥(UnitSphere 1)))
    (he : IsEmbedding e) := Surgery e he
abbrev SurgeryOnTwoCircles := p047_l16

abbrev p047_l17 (k : Fin 3)
    (e : ↥(Rim (k.val+1)) × ↥(Disk (2-k.val)) → (↥(UnitSphere 2) ⊕ ↥(UnitSphere 2)))
    (he : IsEmbedding e) := Surgery e he
abbrev SurgeryOnTwoSpheres := p047_l17

end Laures.ABasicCourseInTopology.Chapter02
