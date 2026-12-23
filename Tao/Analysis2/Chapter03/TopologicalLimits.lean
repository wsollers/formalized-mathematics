import Tao.Analysis2.Chapter03.LimitTests
import Tao.Analysis2.Chapter02.Hausdorff

/-! Exercise 3.1.3. The neighborhood definition, extension and uniqueness (PDF 55). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set
open scoped Classical

variable {X Y : Type*} {E : Set X} {x : X} {L M : Y}

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] {f : E → Y}

def exercise_3_1_3_limit (E : Set X) (f : E → Y) (x : X) (L : Y) : Prop :=
  x ∈ TopologicalClosure E ∧ ∀ V, OpenNeighborhood L V →
    ∃ U, OpenNeighborhood x U ∧ ∀ t : E, t.val ∈ U → f t ∈ V

abbrev TopologicalLimitIn := @exercise_3_1_3_limit

def TopologicalExtension (f : E → Y) (x : X) (L : Y) : Prop :=
  TopologicallyContinuousAt (extendedValue f x L) (addedPoint E x) ∧
    ∀ hx : x ∈ E, f ⟨x,hx⟩ = L

theorem topologicalExtensionContinuous (h : TopologicalLimitIn E f x L) :
    TopologicallyContinuousAt (extendedValue f x L) (addedPoint E x) := by
  intro V hv
  rw [extendedValue_self] at hv
  obtain ⟨U,hu,hb⟩ := h.2 V hv
  refine ⟨Subtype.val ⁻¹' U, ⟨⟨U,hu.1,rfl⟩,hu.2⟩, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  by_cases he : t.val = x
  · rw [extendedValue,dif_pos he]
    exact hv.2
  · rw [extendedValue,dif_neg he]
    exact hb _ ht

theorem topologicalExtensionLimit (ha : x ∈ TopologicalClosure E)
    (h : TopologicalExtension f x L) : TopologicalLimitIn E f x L := by
  refine ⟨ha,fun V hv => ?_⟩
  obtain ⟨U,⟨ho,hm⟩,hi⟩ := h.1 V (by rwa [extendedValue_self])
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp ho
  refine ⟨W,⟨hw,hm⟩,fun t ht => ?_⟩
  exact hi ⟨⟨t.val,Or.inr t.property⟩,ht,extendedValue_agrees f x L h.2 t⟩

theorem exercise_3_1_3_extension (hh : Hausdorff Y) (ha : x ∈ TopologicalClosure E) :
    TopologicalLimitIn E f x L ↔ TopologicalExtension f x L := by
  refine ⟨fun h => ⟨topologicalExtensionContinuous h, fun hx => ?_⟩, topologicalExtensionLimit ha⟩
  by_contra hn
  obtain ⟨U,V,hu,hv,hd⟩ := hh _ _ hn
  obtain ⟨W,hw,hm⟩ := h.2 V hv
  exact disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hd) hu.2 (hm ⟨x,hx⟩ hw.2)

abbrev HausdorffLimitByExtension := @exercise_3_1_3_extension

theorem exercise_3_1_3_unique (hh : Hausdorff Y) (h : TopologicalLimitIn E f x L)
    (h' : TopologicalLimitIn E f x M) : L = M := by
  by_contra hn
  obtain ⟨V,W,hv,hw,hd⟩ := hh _ _ hn
  obtain ⟨U,hu,hb⟩ := h.2 V hv
  obtain ⟨T,ht,hc⟩ := h'.2 W hw
  obtain ⟨t,⟨htu,htt⟩,hte⟩ := h.1 (U ∩ T) ⟨hu.1.inter ht.1,hu.2,ht.2⟩
  exact disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hd)
    (hb ⟨t,hte⟩ htu) (hc ⟨t,hte⟩ htt)

abbrev HausdorffLimitUnique := @exercise_3_1_3_unique

end Topology

theorem exercise_3_1_3_counterexample :
    letI : TopologicalSpace Bool := ⊤
    let E : Set Bool := univ
    let f : E → Bool := fun _ => false
    ¬ Hausdorff Bool ∧ TopologicalLimitIn E f true false ∧ TopologicalLimitIn E f true true ∧
      ¬ TopologicalExtension f true true := by
  letI : TopologicalSpace Bool := ⊤
  let f : ↥(univ : Set Bool) → Bool := fun _ => false
  have h (b : Bool) : TopologicalLimitIn univ f true b := by
    refine ⟨fun V hv => ⟨true,hv.2,mem_univ _⟩,fun V hv => ?_⟩
    rw [trivialOpen hv]
    exact ⟨univ,⟨isOpen_univ,mem_univ _⟩,fun _ _ => mem_univ _⟩
  refine ⟨exercise_2_5_4_counterexample.1,h false,h true,fun ht => ?_⟩
  exact (show false ≠ true by decide) (ht.2 (mem_univ _))

abbrev NonHausdorffLimitFailure := exercise_3_1_3_counterexample

theorem p054_l08 [MetricSpace X] [MetricSpace Y] (f : E → Y) (x : X) (L : Y) :
    TopologicalLimitIn E f x L ↔ LimitIn dist dist E f x L := by
  unfold TopologicalLimitIn exercise_3_1_3_limit
  rw [topClosure_eq, ← closureBridge]
  constructor
  · rintro ⟨ha,h⟩
    apply (proposition_3_1_5 (distLaws X) (distLaws Y) f ha L).2.1.mpr
    intro V hv hm
    obtain ⟨U,hu,hb⟩ := h V ⟨(openBridge _).mp hv,hm⟩
    exact ⟨U,(openBridge _).mpr hu.1,hu.2,hb⟩
  · intro h
    refine ⟨h.1,fun V hv => ?_⟩
    obtain ⟨U,ho,hu,hb⟩ := (proposition_3_1_5 (distLaws X) (distLaws Y) f h.1 L).2.1.mp h V
      ((openBridge _).mpr hv.1) hv.2
    exact ⟨U,⟨(openBridge _).mp ho,hu⟩,hb⟩

abbrev TopologicalMetricLimitAgreement := @p054_l08

end

end Tao.Analysis2.Chapter03
