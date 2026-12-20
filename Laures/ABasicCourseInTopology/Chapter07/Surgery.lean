import Laures.ABasicCourseInTopology.Chapter07.Torus
import Laures.ABasicCourseInTopology.Chapter07.ProjectiveCells

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 Topology Set

def p156_l34 (e : PlaneDisk → Torus) (h : IsEmbedding e) :
    C(Circle,{z : Torus // z ≠ e ⟨0,by simp⟩}) :=
  ⟨fun z => ⟨e (boundaryIn z),fun eq => z.coe_ne_zero (congrArg Subtype.val (h.injective eq))⟩,
    (h.continuous.comp boundaryIn.continuous).subtype_mk _⟩
abbrev EmbeddedDiskBoundary := p156_l34

structure Neck (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  disks : ↥(Rim 1) × ↥(Disk 2) → X ⊕ Y
  emb : IsEmbedding disks
  sides : ∀ s t, (disks (s,t)).isLeft = decide (s.val 0 < 0)

abbrev neckSum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : Neck X Y) :=
  Chapter02.p047_l11 n.disks n.emb

abbrev figure_7_12 (n : Neck Torus Torus) := neckSum n
abbrev DoubleTorus := figure_7_12

inductive p156_l49 : ℕ → TopCat → Prop
  | sphere : p156_l49 0 (TopCat.of ↥(UnitSphere 2))
  | torus : p156_l49 1 (TopCat.of Torus)
  | attach {k : ℕ} {X : TopCat} (h : p156_l49 (k+1) X) (n : Neck X Torus) :
      p156_l49 (k+2) (TopCat.of (neckSum n))
abbrev HandleModels := p156_l49

inductive p157_l33 : ℕ → TopCat → Prop
  | plane : p157_l33 1 (TopCat.of (RealProjective 2))
  | attach {k : ℕ} {X : TopCat} (h : p157_l33 (k+1) X) (n : Neck X (RealProjective 2)) :
      p157_l33 (k+2) (TopCat.of (neckSum n))
abbrev CrosscapModels := p157_l33

end Laures.ABasicCourseInTopology.Chapter07
