import Tao.Analysis2.Chapter02.ConnectedImages

/-! Exercises 2.4.8–9. Closures and connected components (PDF 48). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X : Type*} {d : X → X → ℝ} {E F : Set X}

/-- Each side of an open separation that meets the intermediate set
also meets the original set. -/
theorem connectedBetween (hd : MetricLaws d) (hc : ConnectedSubset d E)
    (he : E ⊆ F) (hf : F ⊆ ClosureOf d E) : ConnectedSubset d F := by
  obtain ⟨hn, hp⟩ := (connectedTest hd E).mp hc
  have hm (V : Set X) (ho : OpenIn d V) (hnv : (F ∩ V).Nonempty) : (E ∩ V).Nonempty := by
    obtain ⟨x, hx, hv⟩ := hnv
    obtain ⟨r, hr, hb⟩ := (proposition_1_2_15_a hd V).2.mp ho x hv
    obtain ⟨z, hz, hze⟩ := hf hx r hr
    exact ⟨z, hze, hb hz⟩
  refine (connectedTest hd F).mpr ⟨hn.mono he, ?_⟩
  intro V W hv hw hcover hnV hnW
  obtain ⟨x, hx, h⟩ := hp V W hv hw (he.trans hcover) (hm V hv hnV) (hm W hw hnW)
  exact ⟨x, he hx, h⟩

theorem exercise_2_4_8 (hd : MetricLaws d) (hc : ConnectedSubset d E) :
    ConnectedSubset d (ClosureOf d E) :=
  connectedBetween hd hc (proposition_1_2_15_h hd _).2.2.1 Subset.rfl

abbrev ConnectedClosure := @exercise_2_4_8

theorem exercise_2_4_8_converse :
    ∃ E : Set ℝ, ConnectedSubset RealDistance (ClosureOf RealDistance E) ∧
      ¬ ConnectedSubset RealDistance E := by
  let E : Set ℝ := Iio 0 ∪ Ioi 0
  refine ⟨E, ?_, fun hc => ?_⟩
  · have he : ClosureOf RealDistance E = univ := by
      change ClosureOf dist (Iio (0 : ℝ) ∪ Ioi 0) = univ
      rw [closureBridge, closure_union, closure_Iio, closure_Ioi]
      exact eq_univ_of_forall fun x => le_total x 0
    rw [he]
    exact (theorem_2_4_5 univ_nonempty).1.mpr fun _ _ _ _ _ => subset_univ _
  · have hm := connectedContainsSegments hc (-1) (Or.inl (by norm_num : (-1 : ℝ) < 0))
      1 (Or.inr (zero_lt_one : (0:ℝ) < 1)) (by norm_num) (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
    simp [E] at hm

abbrev ConnectedClosureConverseFails := exercise_2_4_8_converse

def exercise_2_4_9_relation (d : X → X → ℝ) (x y : X) : Prop :=
  ∃ E, ConnectedSubset d E ∧ x ∈ E ∧ y ∈ E
abbrev InSameComponent := @exercise_2_4_9_relation

def exercise_2_4_9_class (d : X → X → ℝ) (x : X) : Set X := {y | InSameComponent d y x}
abbrev ComponentOf := @exercise_2_4_9_class

theorem componentRefl (hd : MetricLaws d) (x : X) : InSameComponent d x x := by
  letI := asMetricSpace hd
  exact ⟨{x}, (connectedBridge _).mpr isConnected_singleton, rfl, rfl⟩

theorem componentConnected (hd : MetricLaws d) (x : X) : ConnectedSubset d (ComponentOf d x) := by
  let J := {E : Set X // ConnectedSubset d E ∧ x ∈ E}
  obtain ⟨E, hc, hx, _⟩ := componentRefl hd x
  haveI : Nonempty J := ⟨⟨E, hc, hx⟩⟩
  have he : ComponentOf d x = ⋃ i : J, i.val := by
    ext y
    rw [mem_iUnion]
    exact ⟨fun ⟨E, h, hy, he⟩ => ⟨⟨E, h, he⟩, hy⟩,
      fun ⟨i, hy⟩ => ⟨i.val, i.property.1, hy, i.property.2⟩⟩
  rw [he]
  exact exercise_2_4_6 hd _ (fun i => i.property.1)
    ⟨x, mem_iInter.mpr (fun i => i.property.2)⟩

theorem exercise_2_4_9 (hd : MetricLaws d) : Equivalence (InSameComponent d) := by
  refine ⟨componentRefl hd, ?_, ?_⟩
  · rintro x y ⟨E, h, hx, hy⟩
    exact ⟨E, h, hy, hx⟩
  · rintro x y z hxy ⟨E, h, hy, hz⟩
    exact ⟨_, componentConnected hd y, hxy, ⟨E, h, hz, hy⟩⟩

abbrev ComponentEquivalence := @exercise_2_4_9

theorem exercise_2_4_9_closed (hd : MetricLaws d) (x : X) :
    ClosedIn d (ComponentOf d x) ∧ ConnectedSubset d (ComponentOf d x) := by
  have hc := componentConnected hd x
  refine ⟨(proposition_1_2_15_b hd _).1.mpr ?_, hc⟩
  intro y hy
  exact ⟨_, exercise_2_4_8 hd hc, hy, (proposition_1_2_15_h hd _).2.2.1 (componentRefl hd x)⟩

abbrev ClosedConnectedComponents := @exercise_2_4_9_closed

end

end Tao.Analysis2.Chapter02
