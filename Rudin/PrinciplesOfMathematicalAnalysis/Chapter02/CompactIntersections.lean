import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.Compactness
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Sequences

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology

theorem corollary_2_35 {X : Type*} [MetricSpace X] (F K : Set X)
    (hF : definition_2_18d F) (hK : definition_2_32 K) : definition_2_32 (F ∩ K) :=
  (helper_compact_iff _).mpr (((helper_compact_iff K).mp hK).inter_left
    ((helper_closed_iff F).mp hF))
abbrev ClosedIntersectCompactIsCompact := @corollary_2_35

theorem theorem_2_36 {X I : Type*} [MetricSpace X] (K : I → Set X)
    (hK : ∀ i, definition_2_32 (K i))
    (hfin : ∀ t : Finset I, (⋂ i ∈ t, K i).Nonempty) : (⋂ i, K i).Nonempty := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simpa using hfin ∅
  | inr h =>
    let i₀ : I := Classical.choice h
    have hi := ((helper_compact_iff _).mp (hK i₀)).inter_iInter_nonempty K
      (fun i => ((helper_compact_iff _).mp (hK i)).isClosed) (fun t => by
        simpa only [Finset.mem_insert,Set.iInter_iInter_eq_or_left] using hfin (insert i₀ t))
    exact hi.mono Set.inter_subset_right
abbrev CompactFiniteIntersectionProperty := @theorem_2_36

theorem corollary_2_36 {X : Type*} [MetricSpace X] (K : ℕ → Set X)
    (hK : ∀ n, definition_2_32 (K n)) (hne : ∀ n, (K n).Nonempty)
    (hnest : ∀ n, K (n+1) ⊆ K n) : (⋂ n, K n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hnest hne
    ((helper_compact_iff _).mp (hK 0))
    (fun n => ((helper_compact_iff _).mp (hK n)).isClosed)
abbrev NestedNonemptyCompactSetsHaveCommonPoint := @corollary_2_36

theorem theorem_2_37 {X : Type*} [MetricSpace X] (E K : Set X)
    (hE : E.Infinite) (hEK : E ⊆ K) (hK : definition_2_32 K) :
    ∃ p ∈ K, definition_2_18b E p := by
  obtain ⟨p,hp,ha⟩ := hE.exists_accPt_of_subset_isCompact ((helper_compact_iff _).mp hK) hEK
  exact ⟨p,hp,(helper_limit_point_iff _ _).mpr ha⟩
abbrev InfiniteSubsetOfCompactSetHasLimitPointInIt := @theorem_2_37

theorem theorem_2_38_supremum (a b : ℕ → ℝ) (hab : ∀ n, a n ≤ b n)
    (hnest : ∀ n, Set.Icc (a (n+1)) (b (n+1)) ⊆ Set.Icc (a n) (b n)) :
    ∀ n, sSup (Set.range a) ∈ Set.Icc (a n) (b n) := by
  have hm : Antitone (fun n => Set.Icc (a n) (b n)) := antitone_nat_of_succ_le hnest
  have hcross : ∀ n m, a n ≤ b m := by
    intro n m
    have hn := hm (Nat.le_add_right n m) (Set.left_mem_Icc.mpr (hab (n+m)))
    have hh := hm (Nat.le_add_left m n) (Set.left_mem_Icc.mpr (hab (n+m)))
    exact hn.1.trans hh.2
  have hb : BddAbove (Set.range a) := ⟨b 0,by rintro _ ⟨n,rfl⟩; exact hcross n 0⟩
  intro n
  exact ⟨le_csSup hb (Set.mem_range_self n),csSup_le (Set.range_nonempty a)
    (by rintro _ ⟨m,rfl⟩; exact hcross m n)⟩
abbrev SupremumOfNestedIntervalLeftEndpointsIsCommonPoint := @theorem_2_38_supremum

theorem theorem_2_38 (a b : ℕ → ℝ) (hab : ∀ n, a n ≤ b n)
    (hnest : ∀ n, Set.Icc (a (n+1)) (b (n+1)) ⊆ Set.Icc (a n) (b n)) :
    (⋂ n, Set.Icc (a n) (b n)).Nonempty :=
  ⟨sSup (Set.range a),Set.mem_iInter.mpr (theorem_2_38_supremum a b hab hnest)⟩
abbrev NestedClosedIntervalsHaveCommonPoint := @theorem_2_38

theorem theorem_2_39 {k : ℕ} (a b : ℕ → Fin k → ℝ) (hab : ∀ n i, a n i ≤ b n i)
    (hnest : ∀ n, definition_2_17_cell (a (n+1)) (b (n+1)) ⊆ definition_2_17_cell (a n) (b n)) :
    (⋂ n, definition_2_17_cell (a n) (b n)).Nonempty := by
  have hc : ∀ i n, Set.Icc (a (n+1) i) (b (n+1) i) ⊆ Set.Icc (a n i) (b n i) := by
    intro i n x hx
    have ha := hnest n (show WithLp.toLp 2 (a (n+1)) ∈ definition_2_17_cell (a (n+1)) (b (n+1)) from
      fun j => ⟨le_rfl,hab (n+1) j⟩)
    have hb := hnest n (show WithLp.toLp 2 (b (n+1)) ∈ definition_2_17_cell (a (n+1)) (b (n+1)) from
      fun j => ⟨hab (n+1) j,le_rfl⟩)
    exact ⟨(ha i).1.trans hx.1,hx.2.trans (hb i).2⟩
  refine ⟨WithLp.toLp 2 (fun i => sSup (Set.range (fun n => a n i))),?_⟩
  exact Set.mem_iInter.mpr fun n i => theorem_2_38_supremum _ _ (fun m => hab m i) (hc i) n
abbrev NestedEuclideanCellsHaveCommonPoint := @theorem_2_39

theorem theorem_2_40 {k : ℕ} (a b : Fin k → ℝ) : definition_2_32 (definition_2_17_cell a b) := by
  apply (helper_compact_iff _).mpr
  have h := (isCompact_pi_infinite (fun i => isCompact_Icc (a := a i) (b := b i))).image
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
  have he : definition_2_17_cell a b =
      WithLp.toLp 2 '' {y : Fin k → ℝ | ∀ i, y i ∈ Set.Icc (a i) (b i)} := by
    ext x
    constructor
    · intro hx; exact ⟨WithLp.ofLp x,hx,WithLp.toLp_ofLp 2 x⟩
    · rintro ⟨y,hy,rfl⟩; exact hy
  rw [he]
  exact h
abbrev EveryEuclideanCellIsCompact := @theorem_2_40

theorem theorem_2_40_diameter {k : ℕ} (a b : Fin k → ℝ)
    (x y : EuclideanSpace ℝ (Fin k)) (hx : x ∈ definition_2_17_cell a b)
    (hy : y ∈ definition_2_17_cell a b) :
    ‖x-y‖ ≤ Real.sqrt (∑ i, (b i-a i)^2) := by
  have hs : ‖x-y‖^2 ≤ ∑ i, (b i-a i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    have hxi := hx i
    have hyi := hy i
    change (x i-y i)^2 ≤ (b i-a i)^2
    nlinarith [sq_nonneg (x i-y i),mul_nonneg (sub_nonneg.mpr
      (show -(b i-a i) ≤ x i-y i by linarith))
      (sub_nonneg.mpr (show x i-y i ≤ b i-a i by linarith))]
  have hn : 0 ≤ ∑ i, (b i-a i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (∑ i, (b i-a i)^2),norm_nonneg (x-y)]
abbrev EuclideanCellDiagonalBoundsEveryDistance := @theorem_2_40_diameter

def theorem_2_40_subcell {k : ℕ} (a b : Fin k → ℝ) (s : Fin k → Bool) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  definition_2_17_cell (fun i => if s i then (a i+b i)/2 else a i)
    (fun i => if s i then b i else (a i+b i)/2)
abbrev MidpointSubdivisionCell := @theorem_2_40_subcell

theorem theorem_2_40_subdivision {k : ℕ} (a b : Fin k → ℝ) :
    definition_2_17_cell a b = ⋃ s : Fin k → Bool, theorem_2_40_subcell a b s := by
  classical
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    refine ⟨fun i => decide ((a i+b i)/2 ≤ x i),?_⟩
    intro i
    have h := hx i
    simp only [theorem_2_40_subcell,definition_2_17_cell,Set.mem_setOf_eq,
      decide_eq_true_eq]
    split_ifs <;> constructor <;> linarith
  · rintro ⟨s,hs⟩ i
    have h := hs i
    simp only [theorem_2_40_subcell,definition_2_17_cell,Set.mem_setOf_eq] at h
    split_ifs at h <;> constructor <;> linarith
abbrev CellIsUnionOfMidpointSubdivisions := @theorem_2_40_subdivision

theorem theorem_2_40_subdivision_count (k : ℕ) : Fintype.card (Fin k → Bool) = 2^k := by
  simp
abbrev MidpointSubdivisionHasTwoToDimensionLabels := @theorem_2_40_subdivision_count

theorem helper_compact_iff_limit_point_property {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_32 E ↔ ∀ S ⊆ E, S.Infinite → ∃ p ∈ E, definition_2_18b S p := by
  constructor
  · intro h S hS hi; exact theorem_2_37 S E hi hS h
  · intro h
    apply (helper_compact_iff _).mpr
    apply IsSeqCompact.isCompact
    apply IsCountablyCompact.isSeqCompact
    apply isCountablyCompact_iff_infinite_subset_has_accPt.mpr
    intro S hS hi
    obtain ⟨p,hp,ha⟩ := h S hS hi
    exact ⟨p,hp,(helper_limit_point_iff _ _).mp ha⟩
abbrev MetricCompactnessEquivalentToLimitPointProperty := @helper_compact_iff_limit_point_property

theorem theorem_2_41ab {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k))) :
    (definition_2_18d E ∧ definition_2_18i E) ↔ definition_2_32 E := by
  rw [helper_closed_iff,helper_bounded_iff,helper_compact_iff]
  exact Metric.isCompact_iff_isClosed_bounded.symm
abbrev EuclideanClosedBoundedEquivalentToCompact := @theorem_2_41ab

theorem theorem_2_41bc {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k))) :
    definition_2_32 E ↔ ∀ S ⊆ E, S.Infinite → ∃ p ∈ E, definition_2_18b S p :=
  helper_compact_iff_limit_point_property E
abbrev EuclideanCompactEquivalentToLimitPointProperty := @theorem_2_41bc

theorem remark_2_41_metric {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_32 E ↔ ∀ S ⊆ E, S.Infinite → ∃ p ∈ E, definition_2_18b S p :=
  helper_compact_iff_limit_point_property E
abbrev LimitPointCompactnessEquivalenceInEveryMetricSpace := @remark_2_41_metric

theorem theorem_2_42 {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k)))
    (hb : definition_2_18i E) (hi : E.Infinite) : ∃ p, definition_2_18b E p := by
  have hc : IsCompact (closure E) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure,((helper_bounded_iff E).mp hb).closure⟩
  obtain ⟨p,_,hp⟩ := theorem_2_37 E (closure E) hi subset_closure ((helper_compact_iff _).mpr hc)
  exact ⟨p,hp⟩
abbrev WeierstrassBoundedInfiniteEuclideanSetHasLimitPoint := @theorem_2_42

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02


