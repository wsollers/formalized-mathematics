import Abbott.UnderstandingAnalysis.Chapter03.Compact
import Abbott.UnderstandingAnalysis.Chapter03.Category
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

theorem definition_3_4_1 (P : Set ℝ) : Perfect P ↔ IsClosed P ∧ P ⊆ derivedSet P := perfect_def P
abbrev PerfectCriterion := @definition_3_4_1

theorem exercise_3_4_3_b (x : ℝ) (hx : x ∈ cantorSet) (n : ℕ) :
    ∃ y ∈ cantorSet ∩ preCantorSet n, y ≠ x ∧ |x-y| ≤ (1/3:ℝ)^n := by
  obtain ⟨a,_,he,ha⟩ := theorem_P097L053 n
  have hs : cantorSet ⊆ preCantorSet n := iInter_subset _ n
  obtain ⟨i,hi⟩ := mem_iUnion.mp (he ▸ hs hx : x ∈ ⋃ i, Icc (a i) (a i + (1/3:ℝ)^n))
  obtain ⟨hl,hr⟩ := ha i
  by_cases h : a i = x
  · refine ⟨_,⟨hr,hs hr⟩,?_,?_⟩
    · linarith [show 0 < (1/3:ℝ)^n by positivity]
    · rw [h,sub_add_cancel_left,abs_neg,abs_of_pos (by positivity)]
  · exact ⟨_,⟨hl,hs hl⟩,h,by rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]; linarith [hi.2]⟩
abbrev CantorNearbyEndpoints := @exercise_3_4_3_b

theorem exercise_3_4_3_a (x : ℝ) (hx : x ∈ cantorSet) :
    ∃ y ∈ cantorSet ∩ preCantorSet 1, y ≠ x ∧ |x-y| ≤ 1/3 := by
  simpa using exercise_3_4_3_b x hx 1
abbrev FirstCantorNeighbor := @exercise_3_4_3_a

theorem example_3_4_2 : Perfect cantorSet := by
  refine ⟨isClosed_cantorSet,fun x hx => (definition_3_2_4 _ _).2 fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/3:ℝ)<1)
  obtain ⟨y,hy,hne,hd⟩ := exercise_3_4_3_b x hx n
  exact ⟨y,⟨by rw [mem_ball,dist_comm,Real.dist_eq]; exact hd.trans_lt hn,hy.1⟩,hne⟩
abbrev PerfectCantorSet := @example_3_4_2

theorem theorem_3_4_3 (P : Set ℝ) (hp : Perfect P) (hn : P.Nonempty) : Uncountable P := by
  obtain ⟨f,hf,_,hi⟩ := hp.exists_nat_bool_injection hn
  let g : cantorSet → P := fun x => ⟨f (cantorSetEquivNatToBool x),hf (mem_range_self _)⟩
  have hg : Function.Injective g := fun _ _ h =>
    cantorSetEquivNatToBool.injective (hi (congrArg Subtype.val h))
  letI := theorem_P099L023
  exact hg.uncountable
abbrev NonemptyPerfectUncountable := @theorem_3_4_3

theorem exercise_3_4_1 (P K : Set ℝ) (hp : Perfect P) (hk : IsCompact K) :
    IsCompact (P ∩ K) ∧ ∃ A B : Set ℝ, Perfect A ∧ IsCompact B ∧ ¬ Perfect (A ∩ B) := by
  refine ⟨by rw [inter_comm]; exact hk.inter_right hp.closed,
    univ,{0},PerfectSpace.univ_perfect ℝ,isCompact_singleton,?_⟩
  rw [univ_inter]
  intro h
  obtain ⟨x,hx,hne⟩ := preperfect_iff_nhds.mp h.acc 0 rfl univ univ_mem
  exact hne hx.2
abbrev PerfectCompactIntersection := @exercise_3_4_1

theorem exercise_3_4_2 (P : Set ℝ) (hp : Perfect P) (h : P ⊆ RationalPoints) : P = ∅ := by
  by_contra hn
  letI := theorem_3_4_3 P hp (nonempty_iff_ne_empty.mpr hn)
  exact not_countable (α := P) (countable_coe_iff.mpr ((countable_range _).mono h))
abbrev RationalPerfectEmpty := @exercise_3_4_2

def SeparatedParts (A B : Set ℝ) : Prop :=
  Disjoint (closure A) B ∧ Disjoint A (closure B)

theorem PartitionCriterion (E : Set ℝ) : IsPreconnected E ↔
    ∀ A B : Set ℝ, A.Nonempty → B.Nonempty → Disjoint A B → E = A ∪ B →
      (closure A ∩ B).Nonempty ∨ (A ∩ closure B).Nonempty := by
  constructor
  · rintro h A B ⟨a,ha⟩ ⟨b,hb⟩ _ rfl
    obtain ⟨x,hx,h1,h2⟩ := isPreconnected_closed_iff.mp h _ _ isClosed_closure
      isClosed_closure (union_subset_union subset_closure subset_closure)
      ⟨a,Or.inl ha,subset_closure ha⟩ ⟨b,Or.inr hb,subset_closure hb⟩
    exact hx.elim (fun h => Or.inr ⟨x,h,h2⟩) (fun h => Or.inl ⟨x,h1,h⟩)
  · intro h
    apply isPreconnected_closed_iff.mpr
    intro U V hu hv hs ha hb
    by_contra hn
    have hd : Disjoint (E ∩ U) (E ∩ V) :=
      disjoint_left.mpr fun x hx hy => hn ⟨x,hx.1,hx.2,hy.2⟩
    have he : E = (E ∩ U) ∪ (E ∩ V) := by rw [← inter_union_distrib_left,inter_eq_self_of_subset_left hs]
    rcases h _ _ ha hb hd he with ⟨x,hx,hy⟩ | ⟨x,hx,hy⟩
    · exact hn ⟨x,hy.1,closure_minimal inter_subset_right hu hx,hy.2⟩
    · exact hn ⟨x,hx.1,hx.2,closure_minimal inter_subset_right hv hy⟩

theorem definition_3_4_4 (E : Set ℝ) : IsPreconnected E ↔
    ¬ ∃ A B : Set ℝ, A.Nonempty ∧ B.Nonempty ∧ E = A ∪ B ∧ SeparatedParts A B := by
  rw [PartitionCriterion]
  constructor
  · rintro h ⟨A,B,ha,hb,he,h1,h2⟩
    exact (h A B ha hb (h1.mono_left subset_closure) he).elim
      (not_disjoint_iff_nonempty_inter.mpr · h1) (not_disjoint_iff_nonempty_inter.mpr · h2)
  · intro h A B ha hb _ he
    by_contra! hn
    exact h ⟨A,B,ha,hb,he,disjoint_iff_inter_eq_empty.mpr hn.1,
      disjoint_iff_inter_eq_empty.mpr hn.2⟩
abbrev ConnectedBySeparation := @definition_3_4_4

theorem theorem_3_4_6 (E : Set ℝ) : IsPreconnected E ↔
    ∀ A B : Set ℝ, A.Nonempty → B.Nonempty → Disjoint A B → E = A ∪ B →
      (∃ x ∈ B, ∃ u : ℕ → ℝ, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)) ∨
      (∃ x ∈ A, ∃ u : ℕ → ℝ, (∀ n, u n ∈ B) ∧ Tendsto u atTop (𝓝 x)) := by
  simp only [PartitionCriterion,Set.Nonempty,mem_inter_iff,mem_closure_iff_seq_limit]
  simp only [and_comm]
abbrev ConnectedBySequences := @theorem_3_4_6

theorem theorem_3_4_7 (E : Set ℝ) : IsPreconnected E ↔ ∀ a ∈ E, ∀ b ∈ E, ∀ c : ℝ, a < c → c < b → c ∈ E := by
  rw [isPreconnected_iff_ordConnected,ordConnected_iff]
  refine ⟨fun h a ha b hb c h1 h2 => h a ha b hb (h1.trans h2).le ⟨h1.le,h2.le⟩,?_⟩
  rintro h a ha b hb _ c ⟨hc,hd⟩
  rcases hc.eq_or_lt with rfl|h1
  · exact ha
  rcases hd.eq_or_lt with rfl|h2
  · exact hb
  exact h a ha b hb c h1 h2
abbrev ConnectedIntervalCriterion := @theorem_3_4_7

theorem exercise_3_4_5 (A B U V : Set ℝ) (hu : IsOpen U) (hv : IsOpen V)
    (ha : A ⊆ U) (hb : B ⊆ V) (hd : Disjoint U V) : SeparatedParts A B :=
  ⟨disjoint_left.mpr fun _ hx hy =>
    (closure_minimal (hd.subset_compl_right |>.trans' ha) hv.isClosed_compl hx) (hb hy),
   disjoint_left.mpr fun _ hx hy =>
    (closure_minimal (hd.symm.subset_compl_right |>.trans' hb) hu.isClosed_compl hy) (ha hx)⟩
abbrev OpenSeparation := @exercise_3_4_5

theorem exercise_3_4_6 (E : Set ℝ) : IsPreconnected E ↔
    ∀ A B : Set ℝ, A.Nonempty → B.Nonempty → Disjoint A B → E = A ∪ B →
      (∃ x ∈ B, ∃ u : ℕ → ℝ, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)) ∨
      (∃ x ∈ A, ∃ u : ℕ → ℝ, (∀ n, u n ∈ B) ∧ Tendsto u atTop (𝓝 x)) := theorem_3_4_6 E
abbrev SequencePartitionExercise := @exercise_3_4_6

theorem exercise_3_4_8_a (x y : ℝ) (h : x < y) : ∃ n : ℕ, ∀ a : ℝ,
    ¬ (x ∈ Icc a (a+(1/3:ℝ)^n) ∧ y ∈ Icc a (a+(1/3:ℝ)^n)) := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1/3:ℝ)<1)
  exact ⟨n,fun a ⟨hx,hy⟩ => by linarith [hx.1,hy.2]⟩
abbrev CantorComponentsShrink := @exercise_3_4_8_a

theorem exercise_3_4_8_b : IsTotallyDisconnected cantorSet :=
  totallyDisconnectedSpace_subtype_iff.mp cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
abbrev CantorTotalDisconnection := @exercise_3_4_8_b

theorem exercise_3_5_9_d : IsNowhereDense cantorSet := by
  rw [isClosed_cantorSet.isNowhereDense_iff,eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [Real.ball_eq_Ioo] at hsub
  have hs := exercise_3_4_8_b _ hsub isPreconnected_Ioo
  exact (show x ≠ x+ε/2 by linarith) (hs ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
abbrev CantorNowhereDense := @exercise_3_5_9_d

end Abbott.UnderstandingAnalysis.Chapter03
