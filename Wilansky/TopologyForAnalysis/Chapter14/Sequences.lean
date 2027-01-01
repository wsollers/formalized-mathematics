import Wilansky.TopologyForAnalysis.Chapter14.OpenClosures
import Wilansky.TopologyForAnalysis.Chapter10.Sums
import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Mathlib.Data.Fintype.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Filter Set Topology TopologicalSpace Chapter08 Function
variable {X : Type*} [TopologicalSpace X] {x : X} {u : ℕ → X}

def SeparatedTerms (u : ℕ → X) :=
  ∃ W : ℕ → Set X, (∀ n, IsOpen (W n)) ∧ (∀ n, u n ∈ W n) ∧ Pairwise (Disjoint on W)

theorem lemma_14_1_3 [T2Space X] (limit : Tendsto u atTop (𝓝 x))
    (distinct : Function.Injective u) (miss : ∀ n, u n ≠ x) : SeparatedTerms u := by
  classical
  let erase (n k : ℕ) := if k = n then x else u k
  have separate (n : ℕ) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      (∀ k, k ≠ n → u k ∈ U) ∧ u n ∈ V ∧ Disjoint U V := by
    have converges : Tendsto (erase n) atTop (𝓝 x) :=
      limit.congr' ((eventually_gt_atTop n).mono fun k after => by simp [erase,after.ne'])
    have outside : u n ∉ insert x (range (erase n)) := by
      rintro (equal | ⟨k,equal⟩)
      · exact miss n equal
      by_cases same : k = n
      · exact miss n (by simpa [erase,same] using equal.symm)
      exact same (distinct (by simpa [erase,same] using equal))
    obtain ⟨U,V,left,right,inside,member,apart⟩ :=
      converges.isCompact_insert_range.separation_of_notMem outside
    exact ⟨U,V,left,right,fun k other => inside (.inr ⟨k,by simp [erase,other]⟩),member,apart⟩
  choose U V left right contains center separate using separate
  let W (n : ℕ) := V n ∩ ⋂ k ∈ Finset.range n, U k
  have earlier {m n : ℕ} (less : m < n) : Disjoint (W m) (W n) :=
    (separate m).symm.mono inter_subset_left (fun _ hit =>
      mem_iInter₂.mp hit.2 m (Finset.mem_range.mpr less))
  refine ⟨W,fun n => (right n).inter (isOpen_biInter_finset fun k _ => left k),
    fun n => ⟨center n,mem_iInter₂.mpr fun k before =>
      contains k n (Finset.mem_range.mp before).ne'⟩,?_⟩
  intro m n different
  exact (lt_or_gt_of_ne different).elim earlier (fun later => (earlier later).symm)
abbrev SeparateConvergentDistinctTerms := @lemma_14_1_3 -- 321:16-26 | Remove each term and separate it from the remaining compact sequence. | IsCompact.separation_of_notMem

theorem noDistinctLimit [ExtremallyDisconnected X] (limit : Tendsto u atTop (𝓝 x))
    (apart : SeparatedTerms u) : False := by
  obtain ⟨W,opened,inside,disjoint⟩ := apart
  let layer (offset : ℕ) := ⋃ n, W (2*n+offset)
  have accumulates (offset : ℕ) : x ∈ closure (layer offset) := by
    have grows : StrictMono (fun n : ℕ => 2*n+offset) := by intro i j less; dsimp; omega
    exact isClosed_closure.mem_of_tendsto (limit.comp grows.tendsto_atTop)
      (.of_forall fun n => subset_closure (mem_iUnion.mpr ⟨n,inside _⟩))
  have separate : Disjoint (layer 0) (layer 1) := disjoint_iUnion_left.mpr fun n =>
    disjoint_iUnion_right.mpr fun m => disjoint (by omega : 2*n+0 ≠ 2*m+1)
  exact disjoint_left.mp (theorem_14_1_1.mp inferInstance _ _
    (isOpen_iUnion fun n => opened _) (isOpen_iUnion fun n => opened _) separate)
    (accumulates 0) (accumulates 1)

def TrivialConvergence (X : Type*) [TopologicalSpace X] :=
  ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n = x

theorem theorem_14_1_5_a [T2Space X] [ExtremallyDisconnected X] : TrivialConvergence X := by
  classical
  intro u x limit
  by_contra failure
  have misses : ∃ᶠ n in atTop, u n ≠ x := not_eventually.mp failure
  obtain ⟨indices,avoid,ordered⟩ := exists_seq_of_forall_finset_exists
    (fun n => u n ≠ x) (fun m n => m < n ∧ u m ≠ u n) (by
      intro past previous
      have outside : x ∉ u '' (past : Set ℕ) := by
        rintro ⟨m,member,rfl⟩; exact previous m member rfl
      have eventual := limit.eventually (eventually_mem_set.mpr
        ((past.finite_toSet.image u).isClosed.isOpen_compl.mem_nhds outside))
      obtain ⟨n,miss,away,after⟩ := (misses.and_eventually
        (eventual.and (eventually_gt_atTop (past.sup id)))).exists
      exact ⟨n,miss,fun m member => ⟨lt_of_le_of_lt (Finset.le_sup (f := id) member) after,
        fun equal => away ⟨m,member,equal⟩⟩⟩)
  have grows : StrictMono indices := fun m n less => (ordered m n less).1
  have unique : Function.Injective (u ∘ indices) := by
    intro m n equal
    exact le_antisymm (le_of_not_gt fun greater => (ordered n m greater).2 equal.symm)
      (le_of_not_gt fun less => (ordered m n less).2 equal)
  have sublimit := limit.comp grows.tendsto_atTop
  exact noDistinctLimit sublimit (lemma_14_1_3 sublimit unique avoid)
abbrev ConvergenceForcesStabilization := @theorem_14_1_5_a -- 321:27-44 | A nonstabilizing sequence gives two disjoint open layers with common limit. | exists_seq_of_forall_finset_exists

theorem problem_14_1_3 [T2Space X] [ExtremallyDisconnected X] (S : Set X) : IsSeqClosed S := by
  intro u x inside limit
  obtain ⟨n,equal⟩ := (theorem_14_1_5_a u x limit).exists
  exact equal ▸ inside n
abbrev EverySubsetSequentiallyClosed := @problem_14_1_3 -- 323:19-20 | All subsets are sequentially closed.

theorem discreteOfTrivial [SequentialSpace X] (stable : TrivialConvergence X) :
    DiscreteTopology X := by
  apply discreteTopology_iff_forall_isClosed.mpr
  intro S
  apply isSeqClosed_iff_isClosed.mp
  intro u x inside limit
  obtain ⟨n,equal⟩ := (stable u x limit).exists
  exact equal ▸ inside n

theorem theorem_14_1_5_b [FirstCountableTopology X] [T2Space X] [ExtremallyDisconnected X] :
    DiscreteTopology X := discreteOfTrivial theorem_14_1_5_a
abbrev FirstCountableCaseDiscrete := @theorem_14_1_5_b -- 321:31-49 | First countability forces discreteness, in particular for metric spaces.

theorem trivialOn (S : Set X) (stable : TrivialConvergence X) : TrivialConvergence S := by
  intro sequence point limit
  exact (stable _ _ ((continuous_subtype_val.tendsto point).comp limit)).mono
    fun _ equal => Subtype.ext equal

theorem problem_14_1_103 [T2Space X] [ExtremallyDisconnected X] (S : Set X)
    [FrechetUrysohnSpace S] : DiscreteTopology S :=
  discreteOfTrivial (trivialOn S theorem_14_1_5_a)
abbrev FrechetSubspaceDiscrete := @problem_14_1_103 -- 323:26-27 | Closure by sequences suffices even in subspaces.

theorem problem_14_1_108_t2 [T2Space X] :
    TrivialConvergence X ↔ ∀ K : Set X, IsCompact K → K.Finite ∨ ¬ K.Countable := by
  constructor
  · intro stable K compact
    apply or_iff_not_imp_right.mpr
    intro small
    haveI := (not_not.mp small).to_subtype
    haveI := isCompact_iff_compactSpace.mp compact
    haveI := Chapter10.problem_10_1_109_b (X := K)
    haveI := discreteOfTrivial (trivialOn K stable)
    exact Set.finite_coe_iff.mp finite_of_compact_of_discrete
  intro small u x limit
  have finite := (small _ limit.isCompact_insert_range).resolve_right
    (not_not.mpr ((countable_range u).insert x))
  have near := (finite.diff (t := {x})).isClosed.isOpen_compl.mem_nhds
    (show x ∉ insert x (range u) \ {x} from fun hit => hit.2 rfl)
  filter_upwards [limit near] with n away
  exact by_contradiction fun different => away ⟨.inr (mem_range_self n),different⟩
abbrev HausdorffCompactCardinalityCriterion := @problem_14_1_108_t2 -- 323:41-44 | In Hausdorff spaces stabilization is equivalent to excluding countably infinite compact subsets.

theorem problem_14_1_108_regular_forward [RegularSpace X] (stable : TrivialConvergence X)
    (K : Set X) (compact : IsCompact K) : K.Finite ∨ ¬ K.Countable := by
  haveI : T1Space X := t1Space_iff_specializes_imp_eq.mpr fun x y specializes => by
    have limit : Tendsto (fun _ : ℕ => x) atTop (𝓝 y) :=
      tendsto_const_pure.mono_right (specializes_iff_pure.mp specializes)
    obtain ⟨_,same⟩ := (stable _ _ limit).exists
    exact same
  exact problem_14_1_108_t2.mp stable K compact
abbrev RegularStabilizationExcludesCountablyInfiniteCompactSets := @problem_14_1_108_regular_forward -- 323:41-44 | Stabilization at each limit forces T1 by constant sequences, so the Hausdorff implication applies. | t1Space_iff_specializes_imp_eq

theorem problem_14_1_108_regular_counterexample :
    letI : TopologicalSpace Bool := ⊤
    RegularSpace Bool ∧ (∀ K : Set Bool, IsCompact K → K.Finite ∨ ¬ K.Countable) ∧
      ¬ TrivialConvergence Bool ∧
      ∃ u : ℕ → Bool, Tendsto u atTop (𝓝 false) ∧ ¬ ∃ z, ∀ᶠ n in atTop, u n = z := by
  letI : TopologicalSpace Bool := ⊤
  let u := fun n : ℕ => decide (n % 2 = 0)
  have limit : Tendsto u atTop (𝓝 false) := by
    rw [nhds_top]; exact le_top
  have varies : ¬ ∃ z, ∀ᶠ n in atTop, u n = z := by
    rintro ⟨z,eventual⟩
    obtain ⟨N,tail⟩ := eventually_atTop.mp eventual
    have same := (tail (2*N) (by omega)).trans (tail (2*N+1) (by omega)).symm
    simp [u,Nat.add_mod] at same
  exact ⟨inferInstance,fun K _ => .inl K.toFinite,
    fun stable => varies ⟨false,stable _ _ limit⟩,u,limit,varies⟩
abbrev RegularWithoutSeparationCounterexample := problem_14_1_108_regular_counterexample -- 323:41-44 | In the finite regular indiscrete space even an alternating sequence converges.
-- `[T1Space X]` added because of Errata Wilansky-059.
theorem problem_14_1_108_regular_corrected [RegularSpace X] [T1Space X] : TrivialConvergence X ↔
    ∀ K : Set X, IsCompact K → K.Finite ∨ ¬ K.Countable := problem_14_1_108_t2
abbrev RegularT1StabilizationCriterion := @problem_14_1_108_regular_corrected -- 323:41-44 | Regular spaces with closed points are Hausdorff, so the Hausdorff criterion applies.

theorem problem_14_1_107 [T2Space X] [ExtremallyDisconnected X] (K : Set X) (compact : IsCompact K) :
    K.Finite ∨ ¬ K.Countable := problem_14_1_108_t2.mp theorem_14_1_5_a K compact
abbrev CompactSubsetsFiniteOrUncountable := @problem_14_1_107 -- 323:39-40 | No countably infinite compact subspace.

theorem problem_14_1_109 [T2Space X] [ExtremallyDisconnected X] [SeqCompactSpace X] :
    Finite X := by
  by_contra! infinite
  let terms := Infinite.natEmbedding X
  obtain ⟨point,indices,grows,limit⟩ := SeqCompactSpace.tendsto_subseq terms
  obtain ⟨start,tail⟩ := eventually_atTop.mp (theorem_14_1_5_a _ _ limit)
  exact (grows (Nat.lt_succ_self start)).ne (terms.injective
    ((tail start le_rfl).trans (tail _ (Nat.le_succ start)).symm))
abbrev SequentialCompactnessForcesFinite := @problem_14_1_109 -- 323:45 | Sequential compactness rules out even an infinite injective sequence. | SeqCompactSpace.tendsto_subseq

theorem problem_14_1_105_counterexample :
    Countable Bool ∧ Nontrivial Bool ∧ DiscreteTopology Bool ∧
      ExtremallyDisconnected (Bool → Bool) := ⟨inferInstance,inferInstance,inferInstance,p319_l09_a⟩
abbrev FiniteDiscreteProductHasOpenClosures := problem_14_1_105_counterexample -- 323:31-33 | Two two-point factors give a finite discrete product.

-- `[Infinite I]` added because of Errata Wilansky-087.
theorem problem_14_1_105_corrected {I : Type*} [Infinite I] (D : I → Type*)
    [∀ i, TopologicalSpace (D i)] [∀ i, DiscreteTopology (D i)] [∀ i, Nontrivial (D i)] :
    ¬ ExtremallyDisconnected (∀ i, D i) := by
  classical
  intro property
  let coordinate := Infinite.natEmbedding I
  choose a b different using fun i => exists_pair_ne (D i)
  let sequence (n : ℕ) (k : I) := if k = coordinate n then b k else a k
  have converges : Tendsto sequence atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro k
    by_cases selected : k ∈ range coordinate
    · obtain ⟨index,rfl⟩ := selected
      exact tendsto_const_nhds.congr' ((eventually_gt_atTop index).mono fun n after => by
        simp [sequence,coordinate.injective.ne after.ne])
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      simp [sequence,show k ≠ coordinate n from fun same => selected ⟨n,same.symm⟩])
  obtain ⟨n,equal⟩ := (theorem_14_1_5_a _ _ converges).exists
  exact different (coordinate n) (by simpa [sequence] using congrFun equal.symm (coordinate n))
abbrev InfiniteDiscreteProductFails := @problem_14_1_105_corrected -- 323:31-33 | A moving coordinate prevents stabilization for every infinite product of nontrivial discrete factors.

end Wilansky.TopologyForAnalysis.Chapter14
