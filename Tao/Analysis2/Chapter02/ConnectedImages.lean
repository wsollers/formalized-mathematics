import Tao.Analysis2.Chapter02.Intervals
import Tao.Analysis2.Chapter02.Extrema

/-! §2.4. Continuous images, intermediate values and unions (PDF 47–48). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ} {E : Set X}

theorem theorem_2_4_6 (hd : MetricLaws d) (hρ : MetricLaws ρ)
    {f : X → Y} (hf : ContinuousIn d ρ f) (hc : ConnectedSubset d E) :
    ConnectedSubset ρ (f '' E) := by
  obtain ⟨hn, hp⟩ := (connectedTest hd E).mp hc
  apply (connectedTest hρ _).mpr
  refine ⟨hn.image f, ?_⟩
  rintro V W hv hw hcover ⟨_, ⟨x, hx, rfl⟩, hxv⟩ ⟨_, ⟨y, hy, rfl⟩, hyw⟩
  have ho := (theorem_2_1_5 hd hρ f).2.1.mp hf
  obtain ⟨t, ht, htv, htw⟩ := hp _ _ (ho V hv) (ho W hw)
    (fun a ha => hcover (mem_image_of_mem _ ha)) ⟨x, hx, hxv⟩ ⟨y, hy, hyw⟩
  exact ⟨f t, mem_image_of_mem _ ht, htv, htw⟩

abbrev ContinuousImageConnected := @theorem_2_4_6
abbrev exercise_2_4_4 := @theorem_2_4_6
abbrev VerifyContinuousImageConnected := @exercise_2_4_4

theorem corollary_2_4_7 (hd : MetricLaws d) {f : X → ℝ}
    (hf : ContinuousIn d RealDistance f) (hc : ConnectedSubset d E)
    {a b : X} (ha : a ∈ E) (hb : b ∈ E) {y : ℝ}
    (hy : f a ≤ y ∧ y ≤ f b ∨ f b ≤ y ∧ y ≤ f a) : ∃ c ∈ E, f c = y := by
  have hi := connectedContainsSegments (theorem_2_4_6 hd example_1_1_4 hf hc)
  have aux (x z : X) (hx : x ∈ E) (hz : z ∈ E) (hm : f x ≤ y ∧ y ≤ f z) :
      y ∈ f '' E := by
    rcases hm.1.eq_or_lt with h | h
    · exact ⟨x, hx, h⟩
    exact hi _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hz) (h.trans_le hm.2) hm
  exact hy.elim (aux a b ha hb) (aux b a hb ha)

abbrev IntermediateValue := @corollary_2_4_7
abbrev exercise_2_4_5 := @corollary_2_4_7
abbrev VerifyIntermediateValue := @exercise_2_4_5

theorem exercise_2_4_1 {x y : X} (hx : x ∈ E) (hy : y ∈ E) (hne : x ≠ y) :
    DisconnectedSubset discreteDistance E := by
  have he : (fun a b : E => discreteDistance a.val b.val) = discreteDistance := by
    ext a b
    simp [discreteDistance, Subtype.val_inj]
  unfold DisconnectedSubset definition_2_4_3_disconnected
  rw [he]
  apply (p045_l35 (example_1_1_11 E)).mpr
  let z : E := ⟨x, hx⟩
  refine ⟨{z}, singleton_nonempty _, ?_, (remark_1_2_14 (example_1_1_11 E)).2.2.2 _⟩
  intro hall
  have hh : (⟨y, hy⟩ : E) ∈ ({z} : Set E) := hall.symm ▸ mem_univ _
  exact hne (congrArg Subtype.val (mem_singleton_iff.mp hh).symm)

abbrev DiscreteSetSeparation := @exercise_2_4_1

theorem exercise_2_4_2 (hd : MetricLaws d) (hc : ConnectedIn d) (f : X → Y) :
    ContinuousIn d discreteDistance f ↔ ∃ c, ∀ x, f x = c := by
  constructor
  · intro hf
    obtain ⟨x⟩ := hc.1
    have hi := theorem_2_4_6 hd (example_1_1_11 Y) hf ((connectedUniv hd).mpr hc)
    refine ⟨f x, fun y => by_contra fun hn => hi.2 ?_⟩
    exact exercise_2_4_1 (mem_image_of_mem _ (mem_univ y)) (mem_image_of_mem _ (mem_univ x)) hn
  · rintro ⟨c, hc⟩ x ε hε
    exact ⟨1, zero_lt_one, fun y _ => by rw [hc, hc, (example_1_1_11 Y).self]; exact hε⟩

abbrev DiscreteTargetConstant := @exercise_2_4_2

theorem exercise_2_4_6 (hd : MetricLaws d) {ι : Type*} [Nonempty ι] (A : ι → Set X)
    (h : ∀ i, ConnectedSubset d (A i)) (hn : (⋂ i, A i).Nonempty) :
    ConnectedSubset d (⋃ i, A i) := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine (connectedTest hd _).mpr ⟨⟨a, mem_iUnion.mpr ⟨i, mem_iInter.mp ha i⟩⟩, ?_⟩
  rintro V W hv hw hcover ⟨x,hx,hxv⟩ ⟨y,hy,hyw⟩
  have aux (j : ι) (hV : (A j ∩ V).Nonempty) (hW : (A j ∩ W).Nonempty) :
      ((⋃ i, A i) ∩ (V ∩ W)).Nonempty := by
    obtain ⟨z, hz, hm⟩ := ((connectedTest hd _).mp (h j)).2 V W hv hw
      ((subset_iUnion A j).trans hcover) hV hW
    exact ⟨z, mem_iUnion.mpr ⟨j,hz⟩, hm⟩
  rcases hcover (mem_iUnion.mpr ⟨i, mem_iInter.mp ha i⟩) with hV | hW
  · obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
    exact aux j ⟨a, mem_iInter.mp ha j, hV⟩ ⟨y, hyj, hyw⟩
  · obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact aux j ⟨x, hxj, hxv⟩ ⟨a, mem_iInter.mp ha j, hW⟩

abbrev CommonPointUnion := @exercise_2_4_6

theorem exercise_2_4_10 (hd : MetricLaws d) (hc : CompactIn d) (hn : ConnectedIn d)
    {f : X → ℝ} (hf : ContinuousIn d RealDistance f) :
    ∃ a b, f a ≤ f b ∧ range f = Icc (f a) (f b) := by
  obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := (proposition_2_3_2 hd hc hf).2 hn.1
  refine ⟨a, b, ha b, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨ha x, hb x⟩
  · intro y hy
    obtain ⟨x, _, he⟩ := corollary_2_4_7 hd hf ((connectedUniv hd).mpr hn)
      (mem_univ a) (mem_univ b) (.inl hy)
    exact ⟨x, he⟩

abbrev CompactConnectedRange := @exercise_2_4_10

end

end Tao.Analysis2.Chapter02
