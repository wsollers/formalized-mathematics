import Copson.MetricSpaces.Chapter06.Nets

noncomputable section
open Set Metric Topology Filter
namespace Copson.MetricSpaces.Chapter06
variable {X : Type*} [MetricSpace X]

-- A covering ball meeting the previous one need not refine it.
abbrev BrokenInterval := (insert (0 : ℝ) (Icc (3/4) 1) : Set ℝ)

theorem p082_l15_counterexample :
    let origin : BrokenInterval := ⟨0, Or.inl rfl⟩
    let sample : BrokenInterval := ⟨3/4, Or.inr ⟨le_rfl, by norm_num⟩⟩
    CompactSpace BrokenInterval ∧ sample ∈ ball origin 1 ∧
      ∀ center : BrokenInterval, sample ∈ ball center (1/2) →
        ¬ ball center (1/2) ⊆ ball origin 1 := by
  intro origin sample
  refine ⟨isCompact_iff_compactSpace.mp (isCompact_Icc.insert _), ?_, ?_⟩
  · change dist (3 / 4 : ℝ) 0 < 1
    norm_num [Real.dist_eq]
  · intro center close contained
    let endpoint : BrokenInterval := ⟨1, Or.inr ⟨by norm_num, le_rfl⟩⟩
    have near : endpoint ∈ ball center (1/2) := by
      change dist (1 : ℝ) center.val < 1/2
      change dist (3/4 : ℝ) center.val < 1/2 at close
      rcases center.property with zero | range
      · rw [show center.val = 0 from zero, Real.dist_eq] at close
        norm_num at close
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [range.1, range.2]
    have impossible := contained near
    change dist (1 : ℝ) 0 < 1 at impossible
    norm_num [Real.dist_eq] at impossible
abbrev CannotRefineEveryChosenBall := p082_l15_counterexample

-- Sequences are refined but spheres are not nested, because of Errata Copson-025.
theorem p082_l15_corrected (total : TotallyBoundedSpace X) (terms : ℕ → X) :
    ∃ centers : ℕ → X, ∃ rows : ℕ → ℕ → ℕ,
      (∀ k, StrictMono (rows k)) ∧
      (∀ k, ∃ select : ℕ → ℕ, StrictMono select ∧ rows (k+1) = rows k ∘ select) ∧
      ∀ k n, terms (rows k n) ∈ ball (centers k) (MeshRadius k) := by
  have step (k : ℕ) (row : ℕ → ℕ) :
      ∃ center : X, ∃ select : ℕ → ℕ, StrictMono select ∧
        ∀ n, terms (row (select n)) ∈ ball center (MeshRadius k) := by
    obtain ⟨center, _, indices, increasing, inside⟩ :=
      p082_l05 total (terms ∘ row) (meshPositive k)
    exact ⟨center, indices, increasing, inside⟩
  choose center select grows inside using step
  let prior : ℕ → ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ → ℕ)
    id (fun j row => row ∘ select j row) k
  have ordered (k : ℕ) : StrictMono (prior k) := by
    induction k with
    | zero => exact strictMono_id
    | succ k previous => exact previous.comp (grows k (prior k))
  exact ⟨fun k => center k (prior k), fun k => prior (k+1), fun k => ordered (k+1),
    fun k => ⟨_, grows (k+1) (prior (k+1)), rfl⟩, fun k => inside k (prior k)⟩
abbrev RefineTheRowsWithoutRefiningBalls := @p082_l15_corrected

theorem p082_l16 [CompleteSpace X] (total : TotallyBoundedSpace X) (terms : ℕ → X) :
    ∃ centers : ℕ → X, ∃ rows : ℕ → ℕ → ℕ,
      (∀ k, StrictMono (rows k)) ∧ (∀ k n, rows (k+1) n = rows k (n+1)) ∧
      (∀ k, ball (centers (k+1)) (MeshRadius (k+1)) ⊆ ball (centers k) (MeshRadius k)) ∧
      ∀ k n, terms (rows k n) ∈ ball (centers k) (MeshRadius k) := by
  obtain ⟨center, indices, increasing, converges⟩ :=
    (p079_l08_b.mp (p082_l04 total)) terms
  have late (n : ℕ) : ∃ᶠ j in atTop, terms (indices j) ∈ ball center (MeshRadius n) :=
    (converges.eventually (ball_mem_nhds _ (meshPositive n))).frequently
  obtain ⟨select, grows, near⟩ := extraction_forall_of_frequently late
  refine ⟨fun _ => center, fun k n => indices (select (k + n)), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ lt => increasing (grows (Nat.add_lt_add_left lt _))
  · intro k n
    exact congrArg (fun j => indices (select j)) (show k + 1 + n = k + (n + 1) by omega)
  · exact fun k => ball_subset_ball (meshDescending (Nat.le_succ k))
  · exact fun k n => ball_subset_ball (meshDescending (Nat.le_add_right k n)) (near (k+n))
abbrev NestedReciprocalBallSelections := @p082_l16

theorem p082_l18 {terms centers : ℕ → X} {rows : ℕ → ℕ → ℕ}
    (increasing : ∀ k, StrictMono (rows k))
    (refineRows : ∀ k, ∃ select : ℕ → ℕ, StrictMono select ∧ rows (k+1) = rows k ∘ select)
    (inside : ∀ k n, terms (rows k n) ∈ ball (centers k) (MeshRadius k)) :
    StrictMono (fun k => rows k k) ∧
      ∀ k m, k < m → terms (rows m m) ∈ ball (centers k) (MeshRadius k) ∧
        dist (terms (rows m m)) (terms (rows k k)) < 2 * MeshRadius k := by
  have nested {k m : ℕ} (before : k ≤ m) : ∀ n, ∃ j, rows m n = rows k j := by
    induction m, before using Nat.le_induction with
    | base => exact fun n => ⟨n, rfl⟩
    | succ m _ previous =>
      obtain ⟨select, _, step⟩ := refineRows m
      intro n
      rw [step]
      exact previous (select n)
  constructor
  · apply strictMono_nat_of_lt_succ
    intro k
    obtain ⟨select, grows, step⟩ := refineRows k
    rw [step]
    exact increasing k ((Nat.lt_succ_self k).trans_le (grows.id_le _))
  · intro k m later
    obtain ⟨j, same⟩ := nested later.le m
    rw [same]
    refine ⟨inside k j, (dist_triangle_right _ _ (centers k)).trans_lt ?_⟩
    rw [two_mul]
    exact add_lt_add (mem_ball.mp (inside k j)) (mem_ball.mp (inside k k))
abbrev DiagonalIndexAndDistanceControl := @p082_l18

theorem p082_l21 {diagonal : ℕ → X}
    (gap : ∀ k m, k < m → dist (diagonal m) (diagonal k) < 2 * MeshRadius k) :
    CauchySeq diagonal := by
  apply (Chapter04.p054_l02 _).mpr
  intro ε positive
  obtain ⟨start, small⟩ := exists_nat_one_div_lt (half_pos positive)
  change MeshRadius start < ε / 2 at small
  refine ⟨start, fun k late m later => (gap k m later).trans ?_⟩
  linarith [meshDescending late]
abbrev ReciprocalDiagonalIsCauchy := @p082_l21

theorem p082_l24 [CompleteSpace X] {diagonal : ℕ → X}
    (gap : ∀ k m, k < m → dist (diagonal m) (diagonal k) < 2 * MeshRadius k) :
    ∃ point, Tendsto diagonal atTop (𝓝 point) :=
  cauchySeq_tendsto_of_complete (p082_l21 gap)
abbrev CompleteDiagonalConverges := @p082_l24

end Copson.MetricSpaces.Chapter06
