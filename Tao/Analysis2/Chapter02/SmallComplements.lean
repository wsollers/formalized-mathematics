import Tao.Analysis2.Chapter02.Hausdorff

/-! Exercises 2.5.6–7. Finite and countable complements (PDF 51). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology
open scoped Classical

variable {X : Type*}

abbrev smallComplement (small : Set X → Prop) (he : small ∅)
    (hm : ∀ A B, A ⊆ B → small B → small A)
    (hu : ∀ A B, small A → small B → small (A ∪ B)) : TopologicalSpace X where
  IsOpen V := V = ∅ ∨ small Vᶜ
  isOpen_univ := Or.inr (by simpa using he)
  isOpen_inter V W hV hW := by
    rcases hV with rfl | hV
    · exact Or.inl (empty_inter _)
    rcases hW with rfl | hW
    · exact Or.inl (inter_empty _)
    exact Or.inr (by rw [compl_inter]; exact hu _ _ hV hW)
  isOpen_sUnion S hS := by
    rcases (⋃₀ S).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · exact Or.inl h
    obtain ⟨V,hv,hmv⟩ := mem_sUnion.mp hx
    exact Or.inr (hm _ _ (compl_subset_compl.mpr (subset_sUnion_of_mem hv))
      ((hS V hv).resolve_left (nonempty_iff_ne_empty.mp ⟨x,hmv⟩)))

abbrev finiteComplement (X : Type*) : TopologicalSpace X :=
  smallComplement Set.Finite finite_empty (fun _ _ h hf => hf.subset h)
    (fun _ _ ha hb => ha.union hb)

abbrev countableComplement (X : Type*) : TopologicalSpace X :=
  smallComplement Set.Countable countable_empty (fun _ _ h hc => hc.mono h)
    (fun _ _ ha hb => ha.union hb)

theorem exercise_2_5_6_topology (X : Type*) :
    TopologyLaws {V : Set X | V = ∅ ∨ Vᶜ.Finite} := @topologyLaws X (finiteComplement X)

abbrev CofiniteTopologyLaws := exercise_2_5_6_topology

theorem exercise_2_5_7_topology (X : Type*) :
    TopologyLaws {V : Set X | V = ∅ ∨ Vᶜ.Countable} := @topologyLaws X (countableComplement X)

abbrev CocountableTopologyLaws := exercise_2_5_7_topology

section Large

variable [Uncountable X]

theorem commonPoint (A B : Set X) (ha : Aᶜ.Countable) (hb : Bᶜ.Countable) :
    (A ∩ B).Nonempty := by
  by_contra h
  apply not_countable_univ (α := X)
  apply (ha.union hb).mono
  intro x _
  by_cases hx : x ∈ A
  · exact .inr fun hy => h ⟨x,hx,hy⟩
  · exact .inl hx

theorem largeOpenConsequences [TopologicalSpace X]
    (ho : ∀ V : Set X, IsOpen V → V.Nonempty → Vᶜ.Countable) :
    ¬ Hausdorff X ∧ ConnectedTopology X := by
  constructor
  · intro hh
    obtain ⟨x, y, hn⟩ := exists_pair_ne X
    obtain ⟨V, W, hv, hw, he⟩ := hh x y hn
    exact (commonPoint V W (ho _ hv.1 ⟨x,hv.2⟩) (ho _ hw.1 ⟨y,hw.2⟩)).ne_empty he
  · refine ⟨inferInstance, ?_⟩
    rintro ⟨V,W,hv,hw,hn,hm,hdis,_⟩
    exact (commonPoint V W (ho V hv hn) (ho W hw hm)).ne_empty
      (disjoint_iff_inter_eq_empty.mp hdis)

theorem exercise_2_5_6 (X : Type*) [Uncountable X] :
    ¬ @Hausdorff X (finiteComplement X) ∧ @ConnectedTopology X (finiteComplement X) := by
  letI := finiteComplement X
  apply largeOpenConsequences
  intro V hv hn
  change V = ∅ ∨ Vᶜ.Finite at hv
  exact (hv.resolve_left hn.ne_empty).countable

abbrev CofiniteSeparation := exercise_2_5_6

theorem exercise_2_5_6_compact (X : Type*) [Uncountable X] :
    @CompactTopology X (finiteComplement X) := by
  intro ι V ho hcover
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
  have hv : V i = ∅ ∨ (V i)ᶜ.Finite := ho i
  have hfin := hv.resolve_left (nonempty_iff_ne_empty.mp ⟨x, hi⟩)
  choose j hj using fun y => mem_iUnion.mp (hcover (mem_univ y))
  refine ⟨insert i (hfin.toFinset.image j), fun y _ => mem_iUnion₂.mpr ?_⟩
  by_cases hy : y ∈ V i
  · exact ⟨i, Finset.mem_insert_self _ _, hy⟩
  exact ⟨j y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem j
    (hfin.mem_toFinset.mpr hy)), hj y⟩

abbrev CofiniteCompact := exercise_2_5_6_compact

theorem exercise_2_5_6_inter (x : X) (V : ℕ → Set X)
    (hv : ∀ n, @OpenNeighborhood X (finiteComplement X) x (V n)) :
    (⋂ n, V n) ≠ {x} := by
  have hc : ∀ n, (V n)ᶜ.Countable := by
    intro n
    have ho : V n = ∅ ∨ (V n)ᶜ.Finite := (hv n).1
    exact (ho.resolve_left (nonempty_iff_ne_empty.mp ⟨x,(hv n).2⟩)).countable
  intro he
  apply not_countable_univ (α := X)
  have ht := countable_iUnion hc
  rw [← compl_iInter, he] at ht
  exact (ht.insert x).mono (fun y _ => (eq_or_ne y x).elim Or.inl (fun h => Or.inr h))

abbrev CofiniteCountableIntersection := @exercise_2_5_6_inter

theorem exercise_2_5_6_nonmetric (X : Type*) [Uncountable X] :
    ¬ @ComesFromMetric X (finiteComplement X) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rintro ⟨d, hd, he⟩
  let V := fun n : ℕ => OpenBall d x (1 / ((n : ℝ) + 1))
  have ho : ∀ n, @OpenNeighborhood X (finiteComplement X) x (V n) := fun n =>
    ⟨(he _).mpr (proposition_1_2_15_c hd x _ (by positivity)).1,
      (remark_1_2_4 hd x).2.1 _ (by positivity)⟩
  apply exercise_2_5_6_inter x V ho
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    by_contra hn
    obtain ⟨n, h⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (hd.pos y x hn))).exists
    exact h.not_gt (mem_iInter.mp hy n)
  · rintro rfl
    exact mem_iInter.mpr fun n => (ho n).2

abbrev CofiniteNotMetrizable := exercise_2_5_6_nonmetric

theorem exercise_2_5_7 (X : Type*) [Uncountable X] :
    ¬ @Hausdorff X (countableComplement X) ∧ @ConnectedTopology X (countableComplement X) ∧
    ¬ @ComesFromMetric X (countableComplement X) := by
  letI := countableComplement X
  have ht : ¬ Hausdorff X ∧ ConnectedTopology X := by
    apply largeOpenConsequences
    intro V hv hn
    change V = ∅ ∨ Vᶜ.Countable at hv
    exact hv.resolve_left hn.ne_empty
  exact ⟨ht.1, ht.2, fun hm => ht.1 (metricForcesHausdorff hm)⟩

abbrev CocountableSeparation := exercise_2_5_7

theorem exercise_2_5_7_noncompact (X : Type*) [Uncountable X] :
    ¬ @CompactTopology X (countableComplement X) := by
  letI := countableComplement X
  intro hc
  haveI : CompactSpace X := (compactTopologyBridge _).mp hc
  let u := _root_.Infinite.natEmbedding X
  let V := fun n => (range u)ᶜ ∪ {u n}
  have ho : ∀ n, IsOpen (V n) := by
    intro n
    change V n = ∅ ∨ (V n)ᶜ.Countable
    exact .inr ((countable_range u).mono fun x hx => by_contra fun h => hx (Or.inl h))
  have hcover : univ ⊆ ⋃ n, V n := by
    intro x _
    by_cases hx : x ∈ range u
    · obtain ⟨n, rfl⟩ := hx
      exact mem_iUnion.mpr ⟨n, Or.inr rfl⟩
    · exact mem_iUnion.mpr ⟨0, Or.inl hx⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover V ho hcover
  obtain ⟨n, _, hn⟩ := (infinite_univ (α := ℕ)).exists_notMem_finset F
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hF (mem_univ (u n)))
  have he : u n = u i := h.resolve_left (fun h' => h' (mem_range_self n))
  exact hn ((u.injective he).symm ▸ hi)

abbrev CocountableNotCompact := exercise_2_5_7_noncompact

end Large

end

end Tao.Analysis2.Chapter02
