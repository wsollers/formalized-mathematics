import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceComparison
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! §13.15, Problem 9 and Note 383. Equivalent metrics give the same
topology, not necessarily the same uniformity. In the series, index `n`
denotes the book's `n + 1`. We normalize the initial metric to be at most
one: the counterexample below shows why arbitrary boundedness in the
printed hint does not suffice for the triangle inequality. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric
open scoped Topology

variable {X : Type*} [d : MetricSpace X]

private theorem realizeCompatible (δ : X → X → ℝ) (hδ : MetricLaws δ)
    (hforward : ∀ x : X, ∀ ε > 0, ∃ r > 0, ∀ y, dist x y < r → δ x y < ε)
    (hback : ∀ x : X, ∀ ε > 0, ∃ r > 0, ∀ y, δ x y < r → dist x y < ε) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace ∧
      ∀ x y, @dist X m.toDist x y = δ x y := by
  have hopen (S : Set X) : IsOpen S ↔ ∀ x ∈ S, ∃ r > 0, ∀ y, δ x y < r → y ∈ S := by
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨ε, hε, hS⟩ := h x hx
      obtain ⟨r, hr, h⟩ := hback x ε hε
      exact ⟨r, hr, fun y hy => hS (mem_ball'.mpr (h y hy))⟩
    · intro h x hx
      obtain ⟨ε, hε, hS⟩ := h x hx
      obtain ⟨r, hr, h⟩ := hforward x ε hε
      exact ⟨r, hr, fun y hy => hS y (h y (mem_ball'.mp hy))⟩
  exact ⟨MetricSpace.ofDistTopology δ (fun x => (hδ.2.1 x x).mpr rfl) hδ.2.2.1
    (fun x y z => hδ.2.2.2 x z y) hopen (fun x y => (hδ.2.1 x y).mp), rfl, fun _ _ => rfl⟩

theorem note_383_bounded :
    ∃ b : MetricSpace X, b.toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace ∧
      ∀ x y, @dist X b.toDist x y = min 1 (@dist X d.toDist x y) := by
  refine realizeCompatible _ (note_301 (X := X)).1 ?_ ?_
  · exact fun _ ε hε => ⟨ε, hε, fun _ h => (min_le_right _ _).trans_lt h⟩
  · refine fun x ε hε => ⟨min 1 ε, lt_min zero_lt_one hε, fun y h => ?_⟩
    exact ((min_lt_iff.mp h).resolve_left (not_lt.mpr (min_le_left _ _))).trans_le
      (min_le_right _ _)

abbrev TruncateToACompatibleUnitBoundedMetric := @note_383_bounded

theorem note_383_closed (hnc : ¬ IsCompact (Set.univ : Set X)) :
    ∃ C : ℕ → Set X, Antitone C ∧ (∀ n, IsClosed (C n)) ∧
      (∀ n, (C n).Nonempty) ∧ (⋂ n, C n) = ∅ := by
  by_contra h
  apply hnc
  apply IsSeqCompact.isCompact
  intro u _
  let C := fun n : ℕ => closure (u '' Ici n)
  have hC : Antitone C := fun _ _ hmn => closure_mono (image_mono (Ici_subset_Ici.mpr hmn))
  have he (n : ℕ) : (C n).Nonempty := ⟨u n, subset_closure ⟨n, mem_Ici.mpr le_rfl, rfl⟩⟩
  have hn : (⋂ n, C n).Nonempty := by
    by_contra hempty
    exact h ⟨C, hC, fun _ => isClosed_closure, he, not_nonempty_iff_eq_empty.mp hempty⟩
  obtain ⟨x, hx⟩ := hn
  have hp : MapClusterPt x atTop u :=
    mapClusterPt_atTop_iff_forall_mem_closure.mpr (mem_iInter.mp hx)
  exact ⟨x, mem_univ _, hp.tendsto_subseq⟩

abbrev NoncompactSpaceHasDescendingClosedSetsWithEmptyIntersection := @note_383_closed

def note383Term (C : ℕ → Set X) (x y : X) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) * (|infDist x (C n) - infDist y (C n)| +
    dist x y * min (infDist x (C n)) (infDist y (C n)))

abbrev WeightedClosedSetDistanceTerm := @note383Term

def note383Distance (C : ℕ → Set X) (x y : X) : ℝ := ∑' n, note383Term C x y n

abbrev WeightedClosedSetDistanceSeries := @note383Distance

private theorem coneTriangle {a b c p q r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : p ≤ 1) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : p ≤ q + r) :
    |a - b| + p * min a b ≤ |a - c| + q * min a c + (|c - b| + r * min c b) := by
  by_cases h : min a b ≤ c
  · have h₁ := mul_le_mul_of_nonneg_right ht (le_min ha hb)
    have h₂ := mul_le_mul_of_nonneg_left (le_min (min_le_left a b) h) hq
    have h₃ := mul_le_mul_of_nonneg_left (le_min h (min_le_right a b)) hr
    linarith only [h₁, h₂, h₃, abs_sub_le a c b]
  · obtain ⟨hca, hcb⟩ := lt_min_iff.mp (lt_of_not_ge h)
    rw [min_eq_right hca.le, min_eq_left hcb.le, abs_of_nonneg (sub_nonneg.mpr hca.le),
      abs_of_nonpos (sub_nonpos.mpr hcb.le)]
    have h₁ := mul_le_mul_of_nonneg_right ht hc
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith only [h₁, hca, mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hca.le)]
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith only [h₁, hcb, mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hcb.le)]

variable {C : ℕ → Set X}

private theorem termNonneg (C : ℕ → Set X) (x y : X) (n : ℕ) :
    0 ≤ note383Term C x y n := by
  unfold note383Term
  exact mul_nonneg (by positivity) (add_nonneg (abs_nonneg _)
    (mul_nonneg dist_nonneg (le_min infDist_nonneg infDist_nonneg)))

private theorem termTriangle (hb : ∀ x y : X, dist x y ≤ 1) (C : ℕ → Set X)
    (x y z : X) (n : ℕ) :
    note383Term C x y n ≤ note383Term C x z n + note383Term C z y n := by
  unfold note383Term
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (coneTriangle infDist_nonneg infDist_nonneg infDist_nonneg (hb x y)
      dist_nonneg dist_nonneg (dist_triangle x z y)) (by positivity)

private theorem termUpper (hb : ∀ x y : X, dist x y ≤ 1) (he : ∀ n, (C n).Nonempty)
    (x y : X) (n : ℕ) : note383Term C x y n ≤ (1 / 2 : ℝ) ^ n * dist x y := by
  obtain ⟨z, hz⟩ := he n
  have h₁ : |infDist x (C n) - infDist y (C n)| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitz_infDist_pt (C n)).dist_le_mul x y
  have h₂ : min (infDist x (C n)) (infDist y (C n)) ≤ 1 :=
    (min_le_left _ _).trans ((infDist_le_dist_of_mem hz).trans (hb x z))
  unfold note383Term
  rw [pow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (dist_nonneg (x := x) (y := y))]

private theorem termSummable (hb : ∀ x y : X, dist x y ≤ 1) (he : ∀ n, (C n).Nonempty)
    (x y : X) : Summable (note383Term C x y) :=
  Summable.of_nonneg_of_le (termNonneg C x y) (termUpper hb he x y)
    (summable_geometric_two.mul_right (dist x y))

private theorem compareSeries (hb : ∀ x y : X, dist x y ≤ 1) (hc : ∀ n, IsClosed (C n))
    (he : ∀ n, (C n).Nonempty) (hempty : (⋂ n, C n) = ∅) (x : X) :
    ∃ c > 0, ∀ y, c * dist x y ≤ note383Distance C x y ∧
      note383Distance C x y ≤ 2 * dist x y := by
  have hex : ∃ n, x ∉ C n := by
    by_contra! h
    have hx : x ∈ ⋂ n, C n := mem_iInter.mpr h
    rw [hempty] at hx
    exact hx
  obtain ⟨n, hn⟩ := hex
  have hpos := ((hc n).notMem_iff_infDist_pos (he n)).mp hn
  refine ⟨(1 / 2 : ℝ) ^ (n + 1) * infDist x (C n), mul_pos (by positivity) hpos, fun y => ?_⟩
  have hs := termSummable hb he x y
  constructor
  · refine le_trans ?_ (hs.le_tsum n fun i _ => termNonneg C x y i)
    unfold note383Term
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (infDist x (C n)) (infDist y (C n)) with h | h
    · rw [min_eq_left h, mul_comm (infDist x (C n))]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [mul_le_mul_of_nonneg_right (hb x y) (sub_nonneg.mpr h)]
  · exact (hs.tsum_le_tsum (termUpper hb he x y)
      (summable_geometric_two.mul_right (dist x y))).trans_eq
        (hasSum_geometric_two.mul_right (dist x y)).tsum_eq

private theorem seriesLaws (hb : ∀ x y : X, dist x y ≤ 1) (hc : ∀ n, IsClosed (C n))
    (he : ∀ n, (C n).Nonempty) (hempty : (⋂ n, C n) = ∅) :
    MetricLaws (note383Distance C) := by
  refine ⟨fun x y => tsum_nonneg (termNonneg C x y), ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨c, hpos, h⟩ := compareSeries hb hc he hempty x
    constructor
    · intro hxy
      by_contra hne
      exact (mul_pos hpos (dist_pos.mpr hne)).not_ge ((h y).1.trans_eq hxy)
    · rintro rfl
      simp [note383Distance, note383Term]
  · intro x y
    unfold note383Distance
    apply tsum_congr
    intro n
    unfold note383Term
    rw [abs_sub_comm (infDist x (C n)), dist_comm x y, min_comm (infDist x (C n))]
  · intro x y z
    have hs := termSummable hb he
    unfold note383Distance
    rw [← (hs x z).tsum_add (hs z y)]
    exact (hs x y).tsum_le_tsum (termTriangle hb C x y z) ((hs x z).add (hs z y))

private theorem seriesTail (hb : ∀ x y : X, dist x y ≤ 1) (he : ∀ n, (C n).Nonempty)
    (ha : Antitone C) (n : ℕ) (x : X) (hx : x ∈ C n) (y : X) (hy : y ∈ C n) :
    note383Distance C x y ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + n) := by
  have hs := termSummable hb he x y
  have hzero : ∑ i ∈ Finset.range n, note383Term C x y i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hsub := ha (Finset.mem_range.mp hi).le
    simp [note383Term, infDist_zero_of_mem (hsub hx), infDist_zero_of_mem (hsub hy)]
  unfold note383Distance
  rw [← hs.sum_add_tsum_nat_add n, hzero, zero_add]
  refine ((summable_nat_add_iff n).mpr hs).tsum_le_tsum (fun k => ?_)
    ((summable_nat_add_iff n).mpr summable_geometric_two)
  exact (termUpper hb he x y (k + n)).trans
    (mul_le_of_le_one_right (by positivity) (hb x y))

private theorem shrinkingObstruction (hc : ∀ n, IsClosed (C n)) (he : ∀ n, (C n).Nonempty)
    (ha : Antitone C) (hempty : (⋂ n, C n) = ∅)
    (ht : ∀ n, ∀ x ∈ C n, ∀ y ∈ C n, dist x y ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + n)) :
    Tendsto (fun n => diam (C n)) atTop (𝓝 0) ∧ ¬ CompleteSpace X := by
  have hdiam : Tendsto (fun n => diam (C n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => diam_nonneg)
      (fun n => diam_le_of_forall_dist_le_of_nonempty (he n) (ht n))
      (tendsto_sum_nat_add (fun k : ℕ => (1 / 2 : ℝ) ^ k))
  refine ⟨hdiam, fun hcomplete => ?_⟩
  letI : CompleteSpace X := hcomplete
  have hb (n : ℕ) : Bornology.IsBounded (C n) :=
    Metric.isBounded_iff.mpr ⟨_, fun x hx y hy => ht n x hx y hy⟩
  have hfinite (N : ℕ) : (⋂ n ≤ N, C n).Nonempty := by
    obtain ⟨x, hx⟩ := he N
    exact ⟨x, mem_iInter.mpr fun n => mem_iInter.mpr fun h => ha h hx⟩
  exact (Metric.nonempty_iInter_of_nonempty_biInter hc hb hfinite hdiam).ne_empty hempty

/-- The weighted distance in Note 383, starting with a unit-bounded metric.
Each early summand vanishes on a sufficiently late closed set. -/
theorem note_383_corrected (hb : ∀ x y : X, dist x y ≤ 1) (hnc : ¬ IsCompact (Set.univ : Set X)) :
    ∃ C : ℕ → Set X, Antitone C ∧ (∀ n, IsClosed (C n)) ∧
      (∀ n, (C n).Nonempty) ∧ (⋂ n, C n) = ∅ ∧
      ∃ ρ : MetricSpace X, ρ.toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace ∧
        (∀ x y, @dist X ρ.toDist x y = @note383Distance X d C x y) ∧
        Tendsto (fun n => @Metric.diam X ρ.toPseudoMetricSpace (C n)) atTop (𝓝 0) ∧
        ¬ @CompleteSpace X ρ.toUniformSpace := by
  obtain ⟨C, ha, hc, he, hempty⟩ := note_383_closed hnc
  have hcomp := compareSeries hb hc he hempty
  have hforward (x : X) (ε : ℝ) (hε : 0 < ε) :
      ∃ r > 0, ∀ y, dist x y < r → note383Distance C x y < ε := by
    obtain ⟨_, _, h⟩ := hcomp x
    refine ⟨ε / 2, half_pos hε, fun y hy => (h y).2.trans_lt ?_⟩
    linarith
  have hback (x : X) (ε : ℝ) (hε : 0 < ε) :
      ∃ r > 0, ∀ y, note383Distance C x y < r → dist x y < ε := by
    obtain ⟨c, hpos, h⟩ := hcomp x
    exact ⟨c * ε, mul_pos hpos hε, fun y hy =>
      lt_of_mul_lt_mul_left ((h y).1.trans_lt hy) hpos.le⟩
  obtain ⟨ρ, htop, hdist⟩ := realizeCompatible _ (seriesLaws hb hc he hempty) hforward hback
  refine ⟨C, ha, hc, he, hempty, ρ, htop, hdist, ?_⟩
  have hcρ : ∀ n, @IsClosed X ρ.toUniformSpace.toTopologicalSpace (C n) := by
    rw [htop]
    exact hc
  refine @shrinkingObstruction X ρ C hcρ he ha hempty ?_
  intro n x hx y hy
  rw [hdist]
  exact @seriesTail X d C hb he ha n x hx y hy

abbrev WeightedMetricShrinksClosedSetsAndLosesCompleteness := @note_383_corrected

private theorem largeDiscreteScale [Infinite X] (hd : ∀ a b : X, a ≠ b → dist a b = 4)
    (S : ℕ → Set X) (he : ∀ n, (S n).Nonempty) (x y z : X) (hxy : x ≠ y)
    (hx : ∀ n, x ∉ S n) (hy : ∀ n, y ∉ S n)
    (hz₀ : z ∈ S 0) (hz₁ : z ∈ S 1) (hz : ∀ n, z ∉ S (n + 2)) :
    (∀ n, IsClosed (S n)) ∧ ¬ IsCompact (Set.univ : Set X) ∧ ¬ MetricLaws (note383Distance S) := by
  letI : DiscreteTopology X := DiscreteTopology.of_forall_le_dist
    (by norm_num : (0 : ℝ) < 4) fun a b h => (hd a b h).ge
  refine ⟨fun n => isClosed_discrete _, fun h => Set.infinite_univ h.finite_of_discrete, ?_⟩
  have outside (a : X) (n : ℕ) (ha : a ∉ S n) : infDist a (S n) = 4 := by
    have hdist (b : X) (hb : b ∈ S n) : dist a b = 4 :=
      hd a b (fun h => ha (h.symm ▸ hb))
    obtain ⟨b, hb⟩ := he n
    exact le_antisymm ((infDist_le_dist_of_mem hb).trans_eq (hdist b hb))
      ((le_infDist (he n)).mpr fun t ht => (hdist t ht).ge)
  have hbase : note383Distance S x y = 16 := by
    have hterm : note383Term S x y = fun n => (1 / 2 : ℝ) ^ n * 8 := by
      funext n
      rw [note383Term, outside x n (hx n), outside y n (hy n), hd x y hxy, pow_succ]
      norm_num <;> ring
    rw [note383Distance, hterm, (hasSum_geometric_two.mul_right (8 : ℝ)).tsum_eq]
    norm_num
  have hleg (a : X) (ha : ∀ n, a ∉ S n) : note383Distance S a z = 7 := by
    have haz := hd a z (fun h => ha 0 (h.symm ▸ hz₀))
    have htail : (fun n => note383Term S a z (n + 2)) = fun n => (1 / 2 : ℝ) ^ n * 2 := by
      funext n
      rw [note383Term, outside a (n + 2) (ha _), outside z _ (hz n), haz, pow_succ, pow_add]
      norm_num <;> ring
    have hfirst : ∑ i ∈ Finset.range 2, note383Term S a z i = 3 := by
      norm_num [Finset.sum_range_succ, note383Term, min_def, outside a 0 (ha 0), outside a 1 (ha 1),
        infDist_zero_of_mem hz₀, infDist_zero_of_mem hz₁, haz]
    have hsum : HasSum (note383Term S a z) 7 := by
      apply (hasSum_nat_add_iff' 2).mp
      rw [htail, hfirst]
      convert (hasSum_geometric_two.mul_right (2 : ℝ)) using 1 <;> norm_num <;> rfl
    exact hsum.tsum_eq
  intro h
  have htri := h.2.2.2 x y z
  rw [hbase, hleg x hx, h.2.2.1 z y, hleg y hy] at htri
  norm_num at htri

/-- For the bounded discrete distance four, the proposed series has
lengths 16, 7, 7 on the triangle with vertices 0, 1, 3. -/
theorem note_383_counterexample :
    ∃ (m : MetricSpace ℕ) (S : ℕ → Set ℕ),
      (∀ a b, @dist ℕ m.toDist a b = if a = b then 0 else 4) ∧
      Antitone S ∧ (∀ n, (S n).Nonempty) ∧ (⋂ n, S n) = ∅ ∧
      (∀ n, @IsClosed ℕ m.toUniformSpace.toTopologicalSpace (S n)) ∧
      ¬ @IsCompact ℕ m.toUniformSpace.toTopologicalSpace univ ∧
      ¬ MetricLaws (@note383Distance ℕ m S) := by
  have laws : MetricLaws (fun a b : ℕ => if a = b then (0 : ℝ) else 4) := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩
    · dsimp only
      split <;> norm_num
    · by_cases h : a = b <;> simp [h]
    · by_cases h : a = b
      · simp [h]
      · simp [h, Ne.symm h]
    · dsimp only
      split_ifs <;> norm_num <;> grind
  let m := metricOfLaws laws
  let S := fun n : ℕ => Ici (n + 2)
  have he (n : ℕ) : (S n).Nonempty := ⟨n + 2, mem_Ici.mpr le_rfl⟩
  refine ⟨m, S, fun _ _ => rfl, fun _ _ h => Ici_subset_Ici.mpr (Nat.add_le_add_right h 2),
    he, ?_, ?_⟩
  · apply eq_empty_of_forall_notMem
    intro n hn
    have h : n + 2 ≤ n := mem_iInter.mp hn n
    omega
  · exact @largeDiscreteScale ℕ m inferInstance (fun _ _ h => if_neg h) S he 0 1 3
      (by decide) (by intro n; show ¬ n + 2 ≤ 0; omega) (by intro n; show ¬ n + 2 ≤ 1; omega)
      (by show 0 + 2 ≤ 3; decide) (by show 1 + 2 ≤ 3; decide)
      (by intro n; show ¬ (n + 2) + 2 ≤ 3; omega)

abbrev BoundednessAloneDoesNotMakeTheWeightedSeriesAMetric := note_383_counterexample

private theorem compactComplete (h : IsCompact (Set.univ : Set X)) : CompleteSpace X :=
  completeSpace_iff_isComplete_univ.mpr h.isComplete

theorem exercise_13_15_9 :
    IsCompact (Set.univ : Set X) ↔
      ∀ ρ : MetricSpace X, ρ.toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace →
        @CompleteSpace X ρ.toUniformSpace := by
  constructor
  · intro h ρ htop
    apply @compactComplete X ρ
    rw [htop]
    exact h
  · intro h
    by_contra hnc
    obtain ⟨b, htop, hdist⟩ := note_383_bounded (X := X)
    have hbn : ¬ @IsCompact X b.toUniformSpace.toTopologicalSpace univ := by
      rw [htop]
      exact hnc
    have hb (x y : X) : @dist X b.toDist x y ≤ 1 :=
      (hdist x y).trans_le (min_le_left _ _)
    obtain ⟨_, _, _, _, _, ρ, hρ, _, _, hincomplete⟩ := @note_383_corrected X b hb hbn
    exact hincomplete (h ρ (hρ.trans htop))

abbrev CompactIffEveryTopologicallyEquivalentMetricIsComplete := @exercise_13_15_9

end Bruckner.ElementaryRealAnalysis.Chapter13
