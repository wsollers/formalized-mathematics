import Zorich.MathematicalAnalysis2.Chapter09.CompactSets
import Mathlib.Analysis.SpecificLimits.Basic

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Metric Topology

universe u
variable {X : Type u} [MetricSpace X]

-- PDF 33:37–42. Work also on subsets, with centers taken in the set.
def definition_9_3_2 (K E : Set X) (ε : ℝ) : Prop :=
  E ⊆ K ∧ ∀ x ∈ K, ∃ e ∈ E, dist e x < ε

def FiniteGrids (K : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ E : Finset X, definition_9_3_2 K E ε

-- PDF 33:43–34:8. Keep the centers of the finitely many selected balls.
theorem lemma_9_3_4 {K : Set X} (compact : IsCompact K) : FiniteGrids K := by
  classical
  intro ε positive
  let G := fun x : K => ball x.val ε
  have cover : K ⊆ ⋃ x, G x := fun x member =>
    mem_iUnion.mpr ⟨⟨x,member⟩, mem_ball_self positive⟩
  obtain ⟨s, finite⟩ := compact.elim_finite_subcover G (fun _ => isOpen_ball) cover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro x inside
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp inside
    exact y.property
  intro x member
  obtain ⟨y, chosen, close⟩ := mem_iUnion₂.mp (finite member)
  exact ⟨y.val, Finset.mem_image_of_mem _ chosen, by rw [dist_comm]; exact close⟩

-- PDF 34:9–20. A subsequence is given by strictly increasing indices.
def ConvergentSubsequences (K : Set X) : Prop :=
  ∀ x : ℕ → X, (∀ n, x n ∈ K) →
    ∃ (a : X) (φ : ℕ → ℕ), a ∈ K ∧ StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)

theorem p034_l16 (x : ℕ → X) (a : X) :
    Tendsto x atTop (𝓝 a) ↔
      ∀ U, definition_9_2_5 a U → ∃ N, ∀ n > N, x n ∈ U := by
  rw [tendsto_atTop_nhds]
  constructor
  · intro tends U neighborhood
    obtain ⟨N, tail⟩ := tends U neighborhood.2 neighborhood.1
    exact ⟨N, fun n larger => tail n larger.le⟩
  intro tends U contains opened
  obtain ⟨N, tail⟩ := tends U ⟨opened,contains⟩
  exact ⟨N+1, fun n large => tail n large⟩

-- PDF 34:21–29. A failed finite grid allows each next term to avoid
-- every earlier open ball. No two terms can share a ball of half the radius.
theorem lemma_9_3_5 {K : Set X} (sequential : ConvergentSubsequences K) : FiniteGrids K := by
  intro ε positive
  by_contra none
  have next (s : Finset X) (inside : ∀ x ∈ s, x ∈ K) :
      ∃ y ∈ K, ∀ x ∈ s, ε ≤ dist x y := by
    by_contra! failure
    exact none ⟨s, fun _ h => inside _ h, failure⟩
  obtain ⟨x, member, separated⟩ := exists_seq_of_forall_finset_exists (fun y => y ∈ K)
    (fun y z => ε ≤ dist y z) next
  obtain ⟨a, φ, _, increasing, tends⟩ := sequential x member
  obtain ⟨N, tail⟩ := Metric.tendsto_atTop.mp tends (ε/2) (half_pos positive)
  have first := tail N le_rfl
  have second := tail (N+1) (Nat.le_succ _)
  change dist (x (φ N)) a < ε / 2 at first
  change dist (x (φ (N+1))) a < ε / 2 at second
  have far := separated _ _ (increasing (Nat.lt_succ_self N))
  linarith [dist_triangle_right (x (φ N)) (x (φ (N+1))) a]

-- PDF 34:30–41. Every fixed closed set contains a tail of the subsequence.
theorem lemma_9_3_6 (sequential : ConvergentSubsequences (univ : Set X))
    (K : ℕ → Set X) (nested : Antitone K) (inhabited : ∀ n, (K n).Nonempty)
    (closed : ∀ n, IsClosed (K n)) : (⋂ n, K n).Nonempty := by
  choose x member using inhabited
  obtain ⟨a, φ, _, increasing, tends⟩ := sequential x (fun _ => mem_univ _)
  refine ⟨a, mem_iInter.mpr ?_⟩
  intro n
  apply (closed n).mem_of_tendsto tends
  filter_upwards [eventually_ge_atTop n] with i large
  exact nested (large.trans (increasing.id_le i)) (member (φ i))

namespace ShrinkingBalls

-- PDF 34:43–35:34. In the first argument a set can be discarded if
-- it contains only finitely many terms. In the second it can be discarded
-- if it is covered by finitely many members of the proposed cover.
structure Discardable (P : Set X → Prop) : Prop where
  empty : P ∅
  subset : ∀ {A B}, A ⊆ B → P B → P A
  union : ∀ {A B}, P A → P B → P (A ∪ B)

variable {P : Set X → Prop}

omit [MetricSpace X] in
private lemma finiteUnion (rules : Discardable P) (E : Finset X) (U : X → Set X)
    (all : ∀ e ∈ E, P (U e)) : P (⋃ e ∈ E, U e) := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa using rules.empty
  | @insert e E fresh previous =>
    rw [Finset.set_biUnion_insert]
    exact rules.union (all e (by simp))
      (previous (fun y member => all y (Finset.mem_insert_of_mem member)))

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

private lemma refineBall (rules : Discardable P) (grids : ∀ K : Set X, IsClosed K → FiniteGrids K)
    (n : ℕ) (K : {K : Set X // IsClosed K ∧ ¬ P K}) :
    ∃ F : {K : Set X // IsClosed K ∧ ¬ P K}, F.val ⊆ K.val ∧
      ∀ x ∈ F.val, ∀ y ∈ F.val, dist x y ≤ radius n + radius n := by
  obtain ⟨E, _, covers⟩ :=
    grids K.val K.property.1 (radius n) (by unfold radius; positivity)
  let U := fun e => K.val ∩ closedBall e (radius n)
  have retain : ∃ e ∈ E, ¬ P (U e) := by
    by_contra! discarded
    apply K.property.2
    apply rules.subset _ (finiteUnion rules E U discarded)
    intro x member
    obtain ⟨e, chosen, close⟩ := covers x member
    rw [dist_comm] at close
    exact mem_iUnion₂.mpr ⟨e,chosen,member,mem_closedBall.mpr close.le⟩
  obtain ⟨e, _, keep⟩ := retain
  refine ⟨⟨U e,K.property.1.inter isClosed_closedBall,keep⟩, inter_subset_left, ?_⟩
  intro x hx y hy
  exact (dist_triangle_right x y e).trans
    (add_le_add (mem_closedBall.mp hx.2) (mem_closedBall.mp hy.2))

theorem nestedBalls (rules : Discardable P) (start : ¬ P univ)
    (grids : ∀ K : Set X, IsClosed K → FiniteGrids K) :
    ∃ K : ℕ → Set X, Antitone K ∧ (∀ n, (K n).Nonempty) ∧ (∀ n, IsClosed (K n)) ∧
      (∀ n, ¬ P (K n)) ∧
      ∀ n, ∀ x ∈ K n, ∀ y ∈ K n, dist x y ≤ radius n + radius n := by
  choose refineSet step using refineBall rules grids
  let chain : ℕ → {K : Set X // IsClosed K ∧ ¬ P K} :=
    Nat.rec ⟨univ,isClosed_univ,start⟩ refineSet
  let K := fun n => (chain (n+1)).val
  refine ⟨K, antitone_nat_of_succ_le (fun n => (step (n+1) (chain (n+1))).1), ?_,
    fun n => (chain (n+1)).property.1, fun n => (chain (n+1)).property.2,
    fun n => (step n (chain n)).2⟩
  intro n
  by_contra missing
  have discarded : P (K n) := by rw [not_nonempty_iff_eq_empty.mp missing]; exact rules.empty
  exact (chain (n+1)).property.2 discarded

lemma shrinks {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ n in atTop, radius n + radius n < ε := by
  have tends : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact (tends.add tends).eventually (gt_mem_nhds (by simpa))

-- PDF 34:43–35:11. The repeated-value case is included because we
-- count indices, so even a constant sequence supplies infinitely many.
theorem extract (compact : IsCompact (univ : Set X)) :
    ConvergentSubsequences (univ : Set X) := by
  intro x _
  let P := fun K : Set X => (x ⁻¹' K).Finite
  have rules : Discardable P := by
    refine ⟨by simp [P], fun sub finite => finite.subset (preimage_mono sub), ?_⟩
    intro A B first second
    exact first.union second
  have start : ¬ P univ := by simpa [P] using (infinite_univ : (univ : Set ℕ).Infinite)
  have compactPart (K : Set X) (closed : IsClosed K) : IsCompact K :=
    lemma_9_3_3 compact (subset_univ K) (closed.preimage continuous_subtype_val)
  obtain ⟨K, nested, inhabited, closed, retained, diameter⟩ :=
    nestedBalls rules start (fun K h => lemma_9_3_4 (compactPart K h))
  obtain ⟨a, member⟩ := lemma_9_3_2 K nested inhabited (fun n => compactPart _ (closed n))
  have late (n N : ℕ) : ∃ i > N, x i ∈ K n := by
    by_contra! bounded
    exact retained n ((finite_Iic N).subset (fun i inside =>
      le_of_not_gt fun later => bounded i later inside))
  choose index later inside using late
  let φ : ℕ → ℕ := Nat.rec (index 0 0) (fun n i => index (n+1) i)
  have selected (n) : x (φ n) ∈ K n := by
    cases n with
    | zero => exact inside 0 0
    | succ n => exact inside (n+1) (φ n)
  refine ⟨a, φ, mem_univ _, strictMono_nat_of_lt_succ (fun n => later (n+1) (φ n)), ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [shrinks positive] with n small
  exact (diameter n _ (selected n) a (mem_iInter.mp member n)).trans_lt small

-- PDF 35:12–34. Failure of a finite subcover persists in the next
-- relative closed ball. Its diameter tends to zero, so the common
-- point is unique and one open set eventually covers a whole ball.
theorem coverFromGrids (grids : ∀ K : Set X, IsClosed K → FiniteGrids K)
    (intersection : ∀ K : ℕ → Set X, Antitone K → (∀ n, (K n).Nonempty) →
      (∀ n, IsClosed (K n)) →
      (∀ n, ∀ x ∈ K n, ∀ y ∈ K n, dist x y ≤ radius n + radius n) →
      (⋂ n, K n).Nonempty) :
    IsCompact (univ : Set X) := by
  classical
  apply (definition_9_3_1 _).mpr
  intro ι G opened covers
  let P := fun K : Set X => ∃ s : Finset ι, K ⊆ ⋃ i ∈ s, G i
  have rules : Discardable P := by
    refine ⟨⟨∅,empty_subset _⟩, ?_, ?_⟩
    · rintro A B sub ⟨s, finite⟩
      exact ⟨s,sub.trans finite⟩
    rintro A B ⟨s, first⟩ ⟨t, second⟩
    refine ⟨s ∪ t, union_subset ?_ ?_⟩
    · exact first.trans (biUnion_subset_biUnion_left (Finset.subset_union_left))
    · exact second.trans (biUnion_subset_biUnion_left (Finset.subset_union_right))
  by_contra start
  obtain ⟨K, nested, inhabited, closed, retained, diameter⟩ :=
    nestedBalls rules start grids
  have unique : ∃! a, a ∈ ⋂ n, K n := by
    obtain ⟨a, member⟩ := intersection K nested inhabited closed diameter
    refine ⟨a, member, ?_⟩
    intro b inside
    by_contra different
    obtain ⟨n, small⟩ := (shrinks (dist_pos.mpr different)).exists
    exact (not_lt_of_ge (diameter n b (mem_iInter.mp inside n) a (mem_iInter.mp member n))) small
  obtain ⟨a, member, _⟩ := unique
  obtain ⟨i, chosen⟩ := mem_iUnion.mp (covers (mem_univ a))
  obtain ⟨ε, pos, contains⟩ := Metric.isOpen_iff.mp (opened i) a chosen
  obtain ⟨n, small⟩ := (shrinks pos).exists
  apply retained n
  refine ⟨{i}, ?_⟩
  intro y inside
  exact mem_iUnion₂.mpr ⟨i,by simp,contains (mem_ball.mpr
    ((diameter n y inside a (mem_iInter.mp member n)).trans_lt small))⟩

theorem cover (sequential : ConvergentSubsequences (univ : Set X)) :
    IsCompact (univ : Set X) := by
  have sequentialPart (K : Set X) (closed : IsClosed K) : ConvergentSubsequences K := by
    intro x member
    obtain ⟨a, φ, _, increasing, tends⟩ := sequential x (fun _ => mem_univ _)
    exact ⟨a, φ, closed.mem_of_tendsto tends (Eventually.of_forall fun i => member (φ i)),
      increasing, tends⟩
  exact coverFromGrids (fun K h => lemma_9_3_5 (sequentialPart K h))
    (fun K nested inhabited closed _ => lemma_9_3_6 sequential K nested inhabited closed)

end ShrinkingBalls

-- PDF 34:13–15, proof PDF 34:43–35:34.
theorem proposition_9_3_2 : IsCompact (univ : Set X) ↔ ConvergentSubsequences (univ : Set X) :=
  ⟨ShrinkingBalls.extract, ShrinkingBalls.cover⟩

abbrev MetricCompactnessCriterion := @proposition_9_3_2
abbrev p034_l43 := @ShrinkingBalls.extract
abbrev p035_l12 := @ShrinkingBalls.cover
abbrev ExtractConvergentSubsequence := @p034_l43
abbrev ObtainFiniteSubcover := @p035_l12

abbrev EpsilonGrid := @definition_9_3_2
abbrev CompactFiniteGrids := @lemma_9_3_4
abbrev SequenceConvergence := @p034_l16
abbrev SequentialFiniteGrids := @lemma_9_3_5
abbrev NestedClosedSets := @lemma_9_3_6

end
end Zorich.MathematicalAnalysis2.Chapter09
