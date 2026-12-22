import Laures.ABasicCourseInTopology.Chapter04.Digits
import Mathlib.Order.Zorn

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Filter Topology
variable {X : Type*}

abbrev definition_4_3_2 (X : Type*) := {F : Filter X // NeBot F}
abbrev ProperFilter := definition_4_3_2

theorem p076_l23 (S : Set (Set X)) :
    (∃ F : ProperFilter X, F.val.sets = S) ↔
      (∀ A ∈ S, ∀ B, A ⊆ B → B ∈ S) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ∩ B ∈ S) ∧ S.Nonempty ∧ ∅ ∉ S := by
  constructor
  · rintro ⟨⟨F,hF⟩,rfl⟩
    exact ⟨fun _ ha _ hb => mem_of_superset ha hb, fun _ ha _ hb => inter_mem ha hb,
      ⟨univ, univ_mem⟩, empty_notMem F⟩
  · rintro ⟨hu, hi, ⟨A, ha⟩, hn⟩
    let F : Filter X := ⟨S, hu A ha _ (subset_univ _), fun h s => hu _ h _ s,
      fun h k => hi _ h _ k⟩
    exact ⟨⟨F, ⟨fun e => hn (empty_mem_iff_bot.mpr (show F = ⊥ from e))⟩⟩, rfl⟩
abbrev ProperFilterLaws := @p076_l23

def example_4_3_3 [TopologicalSpace X] (x : X) : ProperFilter X := ⟨𝓝 x, inferInstance⟩
abbrev NeighborhoodFilter := @example_4_3_3

abbrev definition_4_3_4 (X : Type*) := {B : FilterBasis X // ∅ ∉ B}
abbrev ProperBasis := definition_4_3_4

def p077_l04 (B : ProperBasis X) : ProperFilter X := by
  refine ⟨B.val.filter, ⟨fun he => ?_⟩⟩
  obtain ⟨A, ha, h⟩ := B.val.mem_filter_iff.mp (empty_mem_iff_bot.mpr he)
  exact B.property ((Set.eq_empty_of_subset_empty h) ▸ ha)
abbrev GeneratedFilter := @p077_l04

theorem p077_l05 (B : ProperBasis X) (A : Set X) :
    A ∈ (p077_l04 B).val ↔ ∃ V ∈ B.val, V ⊆ A := Iff.rfl
abbrev GeneratedMembership := @p077_l05

theorem p077_l06 [MetricSpace X] (x : X) :
    (𝓝 x).HasBasis (fun _ => True) (fun n : ℕ => Metric.ball x (1/(n+1 : ℝ))) :=
  Metric.nhds_basis_ball_inv_nat_succ
abbrev ReciprocalNeighborhoodBase := @p077_l06

def definition_4_3_5 [TopologicalSpace X] (F : ProperFilter X) (x : X) := F.val ≤ 𝓝 x
abbrev ConvergesTo := @definition_4_3_5

theorem p077_l12 [TopologicalSpace X] (a : ℕ → X) (x : X) :
    (∀ A : Set X, A ∈ map a atTop ↔ ∃ N, ∀ n ≥ N, a n ∈ A) ∧
      (Tendsto a atTop (𝓝 x) ↔ definition_4_3_5 ⟨map a atTop, inferInstance⟩ x) :=
  ⟨fun _ => eventually_atTop, Iff.rfl⟩
abbrev TailFilterConvergence := @p077_l12

theorem definition_4_3_6 (F : ProperFilter X) :
    (∃ u : Ultrafilter X, u.toFilter = F.val) ↔
      ∀ G : ProperFilter X, G.val ≤ F.val → G = F := by
  constructor
  · rintro ⟨u, hu⟩ G h
    rw [← hu] at h
    exact Subtype.ext ((u.unique h G.property).trans hu)
  · intro h
    letI := F.property
    let u := Ultrafilter.of F.val
    exact ⟨u, congrArg Subtype.val (h ⟨u, inferInstance⟩ (Ultrafilter.of_le F.val))⟩
abbrev UltrafilterMaximality := @definition_4_3_6

theorem p077_l19 {P : Type*} [PartialOrder P]
    (h : ∀ c : Set P, IsChain (· ≤ ·) c → BddAbove c) : ∃ m : P, IsMax m := zorn_le h
abbrev MaximalElementCriterion := @p077_l19

theorem theorem_4_3_7 (F : ProperFilter X) : ∃ u : Ultrafilter X, u.toFilter ≤ F.val := by
  letI := F.property
  exact ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
abbrev UltrafilterExtension := @theorem_4_3_7

theorem p077_l24 {J : Type*} [Nonempty J] (f : J → ProperFilter X)
    (h : ∀ i j, (f i).val ≤ (f j).val ∨ (f j).val ≤ (f i).val) :
    ∃ F : ProperFilter X, ∀ A, A ∈ F.val ↔ ∃ i, A ∈ (f i).val := by
  have hd : Directed (· ≥ ·) (fun i => (f i).val) := by
    intro i j
    exact (h i j).elim (fun e => ⟨i, le_rfl, e⟩) (fun e => ⟨j, e, le_rfl⟩)
  exact ⟨⟨_, (iInf_neBot_iff_of_directed' hd).mpr fun i => (f i).property⟩,
    mem_iInf_of_directed hd⟩
abbrev ChainUnionFilter := @p077_l24

theorem theorem_4_3_8 (u : Ultrafilter X) (A : Set X) : A ∈ u ∨ Aᶜ ∈ u :=
  u.mem_or_compl_mem A
abbrev UltrafilterDecision := @theorem_4_3_8

theorem p078_l06 (u : Ultrafilter X) (A : Set X)
    (h : ∀ S ∈ u, (S ∩ A).Nonempty) :
    u.toFilter ⊓ 𝓟 A = u.toFilter ∧ A ∈ u := by
  have he := u.unique (inf_le_left (a := u.toFilter) (b := 𝓟 A))
    (inf_principal_neBot_iff.mpr h)
  exact ⟨he, le_principal_iff.mp (inf_eq_left.mp he)⟩
abbrev IntersectUltrafilter := @p078_l06

theorem theorem_4_3_9 (X : Type*) [TopologicalSpace X] :
    CompactSpace X ↔ ∀ u : Ultrafilter X, ∃ x : X, u.toFilter ≤ 𝓝 x := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  simp
abbrev UltrafilterCompactness := theorem_4_3_9

theorem p078_l17 {J : Type*} (U : J → Set X)
    (hn : ∀ t : Finset J, ¬ univ ⊆ ⋃ j ∈ t, U j) :
    ∃ B : ProperBasis X, B.val.sets = range (fun t : Finset J => (⋃ j ∈ t, U j)ᶜ) := by
  classical
  let V (t : Finset J) := (⋃ j ∈ t, U j)ᶜ
  refine ⟨⟨⟨range V, range_nonempty V, ?_⟩, ?_⟩, rfl⟩
  · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨_, mem_range_self (s ∪ t), fun _ hx =>
      ⟨fun h => hx (iUnion₂_mono' (fun i hi => ⟨i, Finset.mem_union_left t hi, Subset.rfl⟩) h),
       fun h => hx (iUnion₂_mono' (fun i hi => ⟨i, Finset.mem_union_right s hi, Subset.rfl⟩) h)⟩⟩
  · rintro ⟨t, he⟩
    exact hn t (Set.compl_empty_iff.mp he).symm.subset
abbrev FiniteCoverObstructionBasis := @p078_l17

variable {J : Type*} {F : J → Type*}

theorem p078_l30 (u : Ultrafilter (∀ i, F i)) (i : J) (S : Set (F i)) :
    S ∈ u.map (Function.eval i) ↔ ∃ A ∈ u, Function.eval i '' A = S := by
  obtain ⟨x⟩ := nonempty_of_neBot u.toFilter
  letI : ∀ j, Nonempty (F j) := fun j => ⟨x j⟩
  constructor
  · intro h
    exact ⟨Function.eval i ⁻¹' S, h, (Function.surjective_eval i).image_preimage S⟩
  · rintro ⟨A, ha, rfl⟩
    change Function.eval i ⁻¹' (Function.eval i '' A) ∈ u.toFilter
    exact mem_of_superset ha (subset_preimage_image _ _)
abbrev ExactProjectionUltrafilter := @p078_l30

theorem p078_l39 (u : Ultrafilter (∀ i, F i)) (i : J) (G : ProperFilter (F i))
    (h : G.val ≤ (u.map (Function.eval i)).toFilter) :
    ∃ B : ProperBasis (∀ i, F i),
      B.val.sets = {S | ∃ V ∈ G.val, ∃ A ∈ u, S = Function.eval i ⁻¹' V ∩ A} ∧
      (p077_l04 B).val = u.toFilter := by
  have he := (u.map (Function.eval i)).unique h G.property
  let B : ProperBasis (∀ i, F i) :=
    ⟨⟨u.toFilter.sets,⟨univ,univ_mem⟩,fun hs ht => ⟨_,inter_mem hs ht,Subset.rfl⟩⟩,
      empty_notMem u.toFilter⟩
  refine ⟨B,?_,?_⟩
  · ext S
    constructor
    · intro hs
      exact ⟨univ,univ_mem,S,hs,by simp⟩
    · rintro ⟨V,hv,A,ha,rfl⟩
      rw [he] at hv
      exact inter_mem (show Function.eval i ⁻¹' V ∈ u.toFilter from hv) ha
  · apply Filter.ext
    intro S
    exact ⟨fun ⟨_,ha,hs⟩ => mem_of_superset ha hs, fun hs => ⟨S,hs,Subset.rfl⟩⟩
abbrev ProjectedRefinementBasis := @p078_l39

theorem p079_l10 [∀ i, TopologicalSpace (F i)] (u : Filter (∀ i, F i)) (x : ∀ i, F i) :
    u ≤ 𝓝 x ↔ ∀ i, map (Function.eval i) u ≤ 𝓝 (x i) := by
  simpa only [Tendsto, map_id, id_eq, Function.eval] using
    (tendsto_pi_nhds (f := id) (g := x) (u := u))
abbrev CoordinateFilterLimits := @p079_l10

theorem theorem_4_3_1 (F : J → Type*) [∀ i, TopologicalSpace (F i)] [∀ i, CompactSpace (F i)] :
    CompactSpace (∀ i, F i) := by
  apply (theorem_4_3_9 _).mpr
  intro u
  choose x hx using fun i => (theorem_4_3_9 (F i)).mp inferInstance (u.map (Function.eval i))
  exact ⟨x, (p079_l10 _ _).mpr hx⟩
abbrev TychonoffProduct := @theorem_4_3_1

theorem p076_l11 : SeqCompactSpace (Fin 10) ∧ ¬ SeqCompactSpace (Ico (0 : ℝ) 1 → Fin 10) := by
  exact ⟨inferInstance, fun _ => p069_l19.2 (SeqCompactSpace.tendsto_subseq p069_l20)⟩
abbrev SequentialProductFailure := p076_l11

theorem p076_l13 : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  have e := congrFun hn n
  change f n n = !(f n n) at e
  cases h : f n n <;> simp [h] at e
abbrev BinarySequencesUncountable := p076_l13

end Laures.ABasicCourseInTopology.Chapter04
