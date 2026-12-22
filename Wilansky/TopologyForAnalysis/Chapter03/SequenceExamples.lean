import Wilansky.TopologyForAnalysis.Chapter03.Sequences
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactification.StoneCech

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
variable {X : Type*}

theorem problem_3_1_2 (u : Sequence X) (x : X) :
    Tendsto u atTop (@nhds X ⊥ x) ↔ ∀ᶠ n in atTop, u n = x := by
  letI : TopologicalSpace X := ⊥
  exact ⟨fun limit => limit.eventually (show ∀ᶠ y in 𝓝 x, y = x from
    (show IsOpen ({x} : Set X) from trivial).mem_nhds rfl),problem_3_1_1⟩
abbrev DiscreteSequenceCriterion := @problem_3_1_2

theorem example_3_1_3_a (u : Sequence X) (x : X) :
    Tendsto u atTop (@nhds X (CocountableTopology X) x) ↔ ∀ᶠ n in atTop, u n = x := by
  letI := CocountableTopology X
  refine ⟨fun limit => ?_,problem_3_1_1⟩
  let excluded := range u \ {x}
  have opened : IsOpen excludedᶜ := fun _ => by
    rw [compl_compl]; exact (countable_range u).mono sdiff_subset
  have near := opened.mem_nhds (show x ∈ excludedᶜ from fun h => h.2 rfl)
  exact (limit.eventually (eventually_mem_set.mpr near)).mono fun n outside =>
    Classical.byContradiction fun different => outside ⟨⟨n,rfl⟩,different⟩
abbrev CocountableSequenceCriterion := @example_3_1_3_a

theorem example_3_1_3_b (X : Type*) [Uncountable X] :
    CocountableTopology X ≠ ⊥ ∧ SequentiallyEquivalent (CocountableTopology X) ⊥ := by
  refine ⟨fun discrete => ?_,fun u x limit =>
    (problem_3_1_2 u x).2 ((example_3_1_3_a u x).1 limit),problem_3_1_9 bot_le⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have opened : IsOpen[CocountableTopology X] ({x} : Set X) := by rw [discrete]; trivial
  have small := (countable_singleton x).union (opened ⟨x,rfl⟩)
  rw [union_compl_self] at small
  exact not_countable_univ small
abbrev CocountableMimicsDiscrete := example_3_1_3_b

-- Successive differences of shrinking basic neighborhoods separate alternating terms.
theorem ultrafilterTail (u : Sequence (Ultrafilter ℕ)) (x : Ultrafilter ℕ)
    (limit : Tendsto u atTop (𝓝 x)) : ∀ᶠ n in atTop, u n = x := by
  classical
  by_contra failure
  have often : ∃ᶠ n in atTop, u n ≠ x := not_eventually.mp failure
  have eventuallyContains (S : Set ℕ) (near : S ∈ x) : ∀ᶠ n in atTop, S ∈ u n :=
    limit.eventually (eventually_mem_set.mpr ((ultrafilter_isOpen_basic S).mem_nhds near))
  let neighborhoods := {S : Set ℕ // S ∈ x}
  have shrink (n : ℕ) (S : neighborhoods) :
      ∃ T : neighborhoods, T.val ⊆ S.val ∧ ∃ k ≥ n, S.val \ T.val ∈ u k := by
    obtain ⟨k,different,inside,late⟩ := (often.and_eventually
      ((eventuallyContains S.val S.property).and (eventually_ge_atTop n))).exists
    have separates : ∃ A ∈ x, A ∉ u k := by
      by_contra! missing
      exact different (Ultrafilter.eq_of_le (fun _ member => missing _ member))
    obtain ⟨A,near,absent⟩ := separates
    refine ⟨⟨S.val ∩ A,inter_mem S.property near⟩,inter_subset_left,k,late,?_⟩
    exact mem_of_superset (inter_mem inside (Ultrafilter.compl_mem_iff_notMem.2 absent))
      (fun _ h => ⟨h.1,fun both => h.2 both.2⟩)
  choose subdivide smaller visits using shrink
  let sets : ℕ → neighborhoods := Nat.rec ⟨univ,univ_mem⟩ subdivide
  have decreasing : Antitone (fun n => (sets n).val) :=
    antitone_nat_of_succ_le fun n => smaller n (sets n)
  let layer := fun n => (sets n).val \ (sets (n+1)).val
  have separate {i j : ℕ} (earlier : i < j) : Disjoint (layer i) (layer j) :=
    disjoint_left.2 fun _ left right => left.2 (decreasing (show i+1 ≤ j from earlier) right.1)
  let evenLayers := ⋃ n, layer (2*n)
  by_cases even : evenLayers ∈ x
  · obtain ⟨n,tail⟩ := eventually_atTop.1 (eventuallyContains _ even)
    obtain ⟨k,late,hit⟩ := visits (2*n+1) (sets (2*n+1))
    obtain ⟨a,member,odd⟩ := Filter.nonempty_of_mem (inter_mem (tail k (by omega)) hit)
    obtain ⟨j,other⟩ := mem_iUnion.1 member
    rcases lt_or_gt_of_ne (show 2*j ≠ 2*n+1 by omega) with before | after
    · exact disjoint_left.1 (separate before) other odd
    · exact disjoint_left.1 (separate after) odd other
  · obtain ⟨n,tail⟩ := eventually_atTop.1 (eventuallyContains _ (Ultrafilter.compl_mem_iff_notMem.2 even))
    obtain ⟨k,late,hit⟩ := visits (2*n) (sets (2*n))
    obtain ⟨_,outside,inside⟩ := Filter.nonempty_of_mem (inter_mem (tail k (by omega)) hit)
    exact outside (mem_iUnion.2 ⟨n,inside⟩)

theorem p047_l22 : CompactSpace (Ultrafilter ℕ) ∧ T4Space (Ultrafilter ℕ) ∧
    (inferInstance : TopologicalSpace (Ultrafilter ℕ)) ≠ ⊥ ∧
    SequentiallyEquivalent (inferInstance : TopologicalSpace (Ultrafilter ℕ)) ⊥ := by
  refine ⟨inferInstance,inferInstance,fun discrete => ?_,fun u x limit =>
    (problem_3_1_2 u x).2 (ultrafilterTail u x limit),problem_3_1_9 bot_le⟩
  letI : DiscreteTopology (Ultrafilter ℕ) := ⟨discrete⟩
  letI := finite_of_compact_of_discrete (X := Ultrafilter ℕ)
  exact (infinite_range_of_injective (Ultrafilter.pure_injective (α := ℕ))) (toFinite _)
abbrev CompactNormalSequentiallyDiscrete := p047_l22

theorem p047_l24_a (X : Type*) [Uncountable X] : ¬ @CompactSpace X (CocountableTopology X) := by
  letI := CocountableTopology X
  intro compact
  let points := Infinite.natEmbedding X
  let cover := fun x : X => insert x (range points)ᶜ
  have opened (x : X) : IsOpen (cover x) := by
    intro _
    exact (countable_range points).mono fun _ outside => Classical.byContradiction
      fun missing => outside (Or.inr missing)
  obtain ⟨finite,covers⟩ := (isCompact_univ (X := X)).elim_finite_subcover cover opened
    (fun x _ => mem_iUnion.2 ⟨x,Or.inl rfl⟩)
  apply infinite_range_of_injective points.injective
  apply finite.finite_toSet.subset
  intro x member
  obtain ⟨y,chosen,inside⟩ := mem_iUnion₂.1 (covers (mem_univ x))
  exact (show x = y from inside.resolve_right fun missing => missing member).symm ▸ chosen
abbrev CocountableNotCompact := p047_l24_a

theorem p047_l24_b (X : Type*) [Uncountable X] : ¬ @T4Space X (CocountableTopology X) := by
  letI := CocountableTopology X
  intro normal
  obtain ⟨x,y,different⟩ := exists_pair_ne X
  obtain ⟨U,V,left,right,first,second,separated⟩ := t2_separation different
  apply not_countable_univ (α := X)
  apply ((left ⟨x,first⟩).union (right ⟨y,second⟩)).mono
  exact fun _ _ => or_iff_not_imp_left.2 fun present => disjoint_left.1 separated (not_not.mp present)
abbrev CocountableNotNormalHausdorff := p047_l24_b

theorem problem_3_1_4 [Uncountable X] {S : Set X} {x : X}
    (small : Sᶜ.Countable) (outside : x ∉ S) :
    x ∈ closure[CocountableTopology X] S ∧
    ¬ ∃ u : Sequence X, (∀ n, u n ∈ S) ∧ Tendsto u atTop (@nhds X (CocountableTopology X) x) := by
  letI := CocountableTopology X
  constructor
  · apply mem_closure_iff.2
    intro U opened inside
    by_contra missing
    apply not_countable_univ (α := X)
    apply ((opened ⟨x,inside⟩).union small).mono
    intro y _
    exact or_iff_not_imp_left.2 fun present member => missing ⟨y,not_not.mp present,member⟩
  · rintro ⟨u,inside,limit⟩
    obtain ⟨n,equal⟩ := ((example_3_1_3_a u x).1 limit).exists
    exact outside (equal ▸ inside n)
abbrev ClosureNotCapturedBySequences := @problem_3_1_4

theorem problem_3_1_10 (X : Type*) [Uncountable X] :
    SequentiallyStronger (CocountableTopology X) ⊥ ∧
    ¬ CocountableTopology X ≤ ⊥ ∧ ¬ @FirstCountableTopology X (CocountableTopology X) := by
  obtain ⟨different,same⟩ := example_3_1_3_b X
  exact ⟨same.1,fun finer => different (bot_unique finer),
    fun countable => different (bot_unique (problem_3_1_11 countable same))⟩
abbrev SequentialStrengthInsufficient := problem_3_1_10

theorem problem_3_1_6 :
    ∃ (V : ℕ → Set ℝ) (u : Sequence ℝ), LocalBase 0 (range V) ∧
      (∀ n, u n ∈ V n) ∧ ¬ Tendsto u atTop (𝓝 0) := by
  let V := fun n : ℕ => if n % 2 = 0 then Metric.ball (0 : ℝ) (reciprocal (n/2)) else univ
  let u := fun n : ℕ => if n % 2 = 0 then (0 : ℝ) else 1
  refine ⟨V,u,⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    unfold V; split
    · exact Metric.ball_mem_nhds _ (reciprocalPositive _)
    · exact univ_mem
  · intro U near
    obtain ⟨_,⟨n,rfl⟩,inside⟩ := (example_2_6_1_a (0 : ℝ)).2 _ near
    exact ⟨_,⟨2*n,rfl⟩,by simpa [V] using inside⟩
  · intro n
    unfold V u; split
    · exact Metric.mem_ball_self (reciprocalPositive _)
    · trivial
  · intro limit
    obtain ⟨start,tail⟩ := eventually_atTop.1 (limit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    have late : u (2*start+1) < 1 := tail _ (by omega)
    simp [u,show (2*start+1)%2 ≠ 0 by omega] at late
abbrev OscillatingBaseSelections := problem_3_1_6

theorem problem_3_1_102 [Infinite X] {u : Sequence X} (injective : Function.Injective u) (x : X) :
    Tendsto u atTop (@nhds X .cofinite x) := by
  letI : TopologicalSpace X := .cofinite
  apply (injective.tendsto_cofinite.mono_left atTop_le_cofinite).mono_right
  intro N near
  obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.1 near
  exact mem_of_superset (show U ∈ Filter.cofinite from opened ⟨x,member⟩) inside
abbrev CofiniteInjectiveAllLimits := @problem_3_1_102

theorem problem_3_1_103 :
    ∃ u : Sequence ℕ, (range u).Infinite ∧ ¬ Tendsto u atTop (@nhds ℕ .cofinite 1) := by
  letI : TopologicalSpace ℕ := .cofinite
  let u := fun n : ℕ => if n % 2 = 0 then n else 0
  refine ⟨u,?_,fun limit => ?_⟩
  · have many := infinite_range_of_injective (f := fun n : ℕ => 2*n) (by
      intro i j equal
      change 2 * i = 2 * j at equal
      omega)
    apply many.mono
    rintro _ ⟨n,rfl⟩; exact ⟨2*n,by simp [u]⟩
  · have opened : IsOpen ({0}ᶜ : Set ℕ) := fun _ => by simp
    obtain ⟨n,tail⟩ := eventually_atTop.1
      (limit.eventually (eventually_mem_set.mpr (opened.mem_nhds (show 1 ∈ ({0}ᶜ : Set ℕ) by simp))))
    have outside := tail (2*n+1) (by omega)
    simp [u,show (2*n+1)%2 ≠ 0 by omega] at outside
abbrev InfiniteRangeRepeatingZero := problem_3_1_103

theorem problem_3_1_107 :
    ∃ t : TopologicalSpace Bool, @FirstCountableTopology Bool t ∧ ¬ Semimetrizable t := by
  obtain ⟨t,_,impossible⟩ := example_2_3_3 true false (by decide)
  exact ⟨t,@example_3_1_4 Bool t inferInstance,impossible⟩
abbrev FiniteAsymmetricExample := problem_3_1_107

theorem problem_3_1_202 (u : Sequence ℝ) (x : ℝ) :
    Tendsto u atTop (@nhds ℝ RightHalfOpenTopology x) ↔
      Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, x ≤ u n := by
  constructor
  · intro limit
    exact ⟨limit.mono_right (nhds_mono p044_l13.le),
      limit.eventually (eventually_mem_set.mpr ((rightNeighborhood x (Ici x)).2
        ⟨x+1,lt_add_one _,fun _ h => h.1⟩))⟩
  · rintro ⟨limit,right⟩ N near
    obtain ⟨b,larger,inside⟩ := (rightNeighborhood x N).1 near
    exact (right.and (limit.eventually (gt_mem_nhds larger))).mono fun _ h => inside h
abbrev RightHalfOpenConvergence := problem_3_1_202

end Wilansky.TopologyForAnalysis.Chapter03
