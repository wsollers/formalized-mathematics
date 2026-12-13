import Bruckner.ElementaryRealAnalysis.Chapter13.Ascoli
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Choose

/-! Figure 13.7 and the polygonal net in the proof of Theorem 13.102.
Include the endpoints, use mesh strictly below δ, and round all heights
down: the two rounding errors then differ by less than one grid step. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Chapter04 Chapter08

variable {a b ε δ : ℝ} {n m M : ℕ} {x : ℕ → ℝ} {K : Set C(Icc a b, ℝ)}

theorem p919_l30 (hb : definition_13_98 (ascoliFamily K))
    (he : UniformEquicontinuous (ascoliFamily K)) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ (∀ g ∈ K, ∀ t, |g t| ≤ M) ∧
      ∃ δ > 0, ∀ u v, dist u v < δ → ∀ g ∈ K, |g u - g v| < ε / 4 := by
  obtain ⟨B, hB, h⟩ := hb
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨δ, hd, hu⟩ := (definition_13_100 _).mp he (ε / 4) (by positivity)
  exact ⟨M, Nat.cast_pos.mp (hB.trans hM), fun g hg t => (h ⟨g, hg⟩ t).trans hM.le,
    δ, hd, fun u v huv g hg => hu u v huv ⟨g, hg⟩⟩

abbrev IntegerHeightBoundAndQuarterTolerance := @p919_l30

def gridLevel13 (M m i : ℕ) : ℝ := -(M : ℝ) + i / (m : ℝ)

abbrev AscoliGridLevel := gridLevel13

theorem figure_13_7 (hab : a < b) (hd : 0 < δ) (hε : 0 < ε) (hM : 0 < M) :
    (∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧ MeshBelow n x δ ∧
      ∀ t ∈ Icc a b, ∃ j < n, |t - x j| < δ) ∧
    ∃ m : ℕ, 0 < m ∧ 1 / (m : ℝ) < ε / 4 ∧
      IntervalPartition (-(M : ℝ)) M (2 * M * m) (gridLevel13 M m) ∧
      ∀ j, gridLevel13 M m (j + 1) - gridLevel13 M m j = 1 / (m : ℝ) := by
  constructor
  · obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 hab hd
    refine ⟨n, x, hp, hm, fun t ht => ?_⟩
    rw [(p268_l06 hp).1] at ht
    obtain ⟨i, hi, hl, hr⟩ := mem_iUnion₂.mp ht
    refine ⟨i, hi, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (sub_le_sub_right hr _).trans_lt (hm i hi)
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    let m := k + 1
    have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have step (j) : gridLevel13 M m (j + 1) - gridLevel13 M m j = 1 / (m : ℝ) := by
      simp only [gridLevel13, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      ring
    refine ⟨m, Nat.succ_pos _, by simpa only [m, Nat.cast_succ] using hk,
      ⟨by unfold m; positivity, by simp [gridLevel13], ?_, ?_⟩, step⟩
    · simp only [gridLevel13, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hm.ne']
      ring
    · intro j _
      rw [← sub_pos, step]
      exact one_div_pos.mpr hm

abbrev FineHorizontalAndEqualVerticalPartitions := @figure_13_7

theorem p921_l04_net :
    (∀ t ∈ Icc (0 : ℝ) 1, |t - 0| < 3 / 4 ∨ |t - 1| < 3 / 4) ∧
      ¬ |(1 : ℝ) - 0| < 3 / 4 := by
  refine ⟨fun t ht => ?_, by norm_num⟩
  rw [sub_zero, abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2)]
  by_cases h : t < 3 / 4
  · exact .inl h
  · exact .inr (by linarith)

abbrev NetAloneDoesNotControlAdjacentSpacing := p921_l04_net

private def ramp13 (x : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((t - x i) / (x (i + 1) - x i)))

def p920_l17 (a b : ℝ) (n : ℕ) (x y : ℕ → ℝ) : C(Icc a b, ℝ) :=
  ⟨fun t => y 0 + ∑ i ∈ Finset.range n, ramp13 x i t.val * (y (i + 1) - y i),
    continuous_const.add (continuous_finsetSum _ fun i _ => by unfold ramp13; fun_prop)⟩

abbrev AscoliPolygon := p920_l17

theorem p920_l17_cell (hp : IntervalPartition a b n x) (y : ℕ → ℝ)
    {i : ℕ} (hi : i < n) (t : Icc a b) (ht : t.val ∈ Icc (x i) (x (i + 1))) :
    p920_l17 a b n x y t =
      y i + (t.val - x i) / (x (i + 1) - x i) * (y (i + 1) - y i) := by
  have hx : StrictMonoOn x (Iic n) := strictMonoOn_Iic_of_lt_succ hp.2.2.2
  have hpos (j) (hj : j < n) := sub_pos.mpr (hp.2.2.2 j hj)
  let d (j : ℕ) := ramp13 x j t.val * (y (j + 1) - y j)
  have hleft : ∑ j ∈ Finset.range i, d j = y i - y 0 := by
    rw [← Finset.sum_range_sub y i]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji := Finset.mem_range.mp hj
    have hle : x (j + 1) ≤ t.val :=
      (hx.monotoneOn ((Nat.succ_le_of_lt hji).trans hi.le) hi.le
        (Nat.succ_le_of_lt hji)).trans ht.1
    have h : 1 ≤ (t.val - x j) / (x (j + 1) - x j) :=
      (one_le_div (hpos j (hji.trans hi))).mpr (sub_le_sub_right hle _)
    simp only [d, ramp13, min_eq_left (h.trans (le_max_right (0 : ℝ) _)), one_mul]
  have hright : ∑ j ∈ Finset.Ico (i + 1) n, d j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hle, hjn⟩ := Finset.mem_Ico.mp hj
    have hle' := ht.2.trans (hx.monotoneOn hi hjn.le hle)
    have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle') (hpos j hjn).le
    simp [d, ramp13, max_eq_left h]
  have hl : 0 ≤ (t.val - x i) / (x (i + 1) - x i) :=
    div_nonneg (sub_nonneg.mpr ht.1) (hpos i hi).le
  have hr : (t.val - x i) / (x (i + 1) - x i) ≤ 1 :=
    (div_le_one (hpos i hi)).mpr (sub_le_sub_right ht.2 _)
  change y 0 + ∑ j ∈ Finset.range n, d j = _
  rw [← Finset.sum_range_add_sum_Ico d (Nat.succ_le_of_lt hi), hright, add_zero,
    Finset.sum_range_succ, hleft]
  simp only [d, ramp13, max_eq_right hl, min_eq_right hr]
  ring

abbrev PolygonRestrictsToChordOnEachCell := @p920_l17_cell

theorem p920_l17_node (hp : IntervalPartition a b n x) (y : ℕ → ℝ)
    {i : ℕ} (hi : i ≤ n) (t : Icc a b) (ht : t.val = x i) :
    p920_l17 a b n x y t = y i := by
  rcases hi.lt_or_eq with hi | hi
  · rw [p920_l17_cell hp y hi t (by rw [ht]; exact leftTags hp i hi), ht]
    simp
  · subst i
    have he : n - 1 + 1 = n := Nat.sub_add_cancel hp.1
    have hj : n - 1 < n := Nat.sub_lt hp.1 Nat.one_pos
    have hl : x (n - 1) < x n := by simpa only [he] using hp.2.2.2 (n - 1) hj
    have h : t.val ∈ Icc (x (n - 1)) (x (n - 1 + 1)) := by
      rw [ht, he]
      exact right_mem_Icc.mpr hl.le
    rw [p920_l17_cell hp y hj t h, ht, he, div_self (sub_pos.mpr hl).ne', one_mul,
      add_sub_cancel]

abbrev PolygonInterpolatesEveryNode := @p920_l17_node

def gridHeights13 {n M m : ℕ} (c : Fin (n + 1) → Fin (2 * M * m + 1)) (j : ℕ) : ℝ :=
  gridLevel13 M m (c ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩).val

abbrev AscoliGridHeights := @gridHeights13

def p920_l18 (a b : ℝ) (n M m : ℕ) (x : ℕ → ℝ) : Set C(Icc a b, ℝ) :=
  range fun c : Fin (n + 1) → Fin (2 * M * m + 1) =>
    p920_l17 a b n x (gridHeights13 (n := n) (M := M) (m := m) c)

abbrev AscoliGridPolygons := p920_l18

theorem p920_l19 (a b : ℝ) (n M m : ℕ) (x : ℕ → ℝ) :
    (p920_l18 a b n M m x).Finite := finite_range _

abbrev OnlyFinitelyManyGridPolygons := p920_l19

theorem p920_l20 (hab : a ≤ b) (x : ℕ → ℝ) (n : ℕ) (hm : 0 < m)
    (g : C(Icc a b, ℝ)) (hg : ∀ t, |g t| ≤ M) :
    ∃ y : ℕ → ℝ, p920_l17 a b n x y ∈ p920_l18 a b n M m x ∧
      ∀ j ≤ n, 0 ≤ g (projIcc a b hab (x j)) - y j ∧
        g (projIcc a b hab (x j)) - y j < 1 / (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let z (j : ℕ) := g (projIcc a b hab (x j))
  let u (j : ℕ) := (z j + M) * m
  have hz (j) : -(M : ℝ) ≤ z j ∧ z j ≤ M := abs_le.mp (hg _)
  have hu (j) : 0 ≤ u j := mul_nonneg (by linarith [(hz j).1]) hm'.le
  have top (j) : ⌊u j⌋₊ ≤ 2 * M * m := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(hz j).2]) hm'.le
  let c (j : Fin (n + 1)) : Fin (2 * M * m + 1) :=
    ⟨⌊u j.val⌋₊, Nat.lt_succ_of_le (top _)⟩
  let y := gridHeights13 (n := n) (M := M) (m := m) c
  refine ⟨y, ⟨c, rfl⟩, fun j hj => ?_⟩
  have hy : y j = -(M : ℝ) + (⌊u j⌋₊ : ℝ) / m := by
    simp only [y, gridHeights13, c, gridLevel13, min_eq_left hj]
  rw [hy]
  have h₁ : (⌊u j⌋₊ : ℝ) / m ≤ z j + M := (div_le_iff₀ hm').mpr (Nat.floor_le (hu j))
  have h₂ : z j + M < ((⌊u j⌋₊ : ℝ) + 1) / m :=
    (lt_div_iff₀ hm').mpr (Nat.lt_floor_add_one (u j))
  rw [add_div] at h₂
  change 0 ≤ z j - _ ∧ z j - _ < _
  constructor <;> linarith

abbrev DownwardGridRoundingAtAllNodes := @p920_l20

theorem p921_l07_counterexample :
    ∃ ε u v r s : ℝ, 0 < ε ∧ |u - v| < ε / 4 ∧ |u - r| < ε / 4 ∧
      |v - s| < ε / 4 ∧ ¬ |r - s| < ε / 2 :=
  ⟨4, -1 / 4, 1 / 4, -1, 1, by norm_num⟩

abbrev IndependentQuarterErrorsNeedNotGiveHalfTolerance := p921_l07_counterexample

theorem p921_l07_corrected {u v r s : ℝ} (huv : |u - v| < ε / 4)
    (hu : 0 ≤ u - r ∧ u - r < ε / 4) (hv : 0 ≤ v - s ∧ v - s < ε / 4) :
    |r - s| < ε / 2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp huv
  obtain ⟨hu₀, hu₁⟩ := hu
  obtain ⟨hv₀, hv₁⟩ := hv
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

abbrev ConsistentRoundingGivesHalfTolerance := @p921_l07_corrected

theorem p921_l09 (hp : IntervalPartition a b n x) (y : ℕ → ℝ) {i : ℕ} (hi : i < n)
    (t : Icc a b) (ht : t.val ∈ Icc (x i) (x (i + 1))) :
    |y i - p920_l17 a b n x y t| ≤ |y i - y (i + 1)| := by
  let w := (t.val - x i) / (x (i + 1) - x i)
  have h := sub_pos.mpr (hp.2.2.2 i hi)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr ht.1) h.le
  have hw' : w ≤ 1 := (div_le_one h).mpr (sub_le_sub_right ht.2 _)
  rw [p920_l17_cell hp y hi t ht]
  change |y i - (y i + w * (y (i + 1) - y i))| ≤ _
  rw [show y i - (y i + w * (y (i + 1) - y i)) = w * (y i - y (i + 1)) by ring,
    abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_left (abs_nonneg _) hw'

abbrev ChordOscillationBoundedByEndpointOscillation := @p921_l09

theorem p921_l15 (hab : a < b) (hb : definition_13_98 (ascoliFamily K))
    (he : UniformEquicontinuous (ascoliFamily K)) (hε : 0 < ε) :
    ∃ (n M m : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧
      (p920_l18 a b n M m x).Finite ∧ ∀ g ∈ K, ∃ f ∈ p920_l18 a b n M m x, dist g f < ε := by
  obtain ⟨M, hM, hm, δ, hd, hu⟩ := p919_l30 hb he hε
  obtain ⟨⟨n, x, hp, hmesh, _⟩, m, hpos, hstep, _⟩ := figure_13_7 hab hd hε hM
  refine ⟨n, M, m, x, hp, p920_l19 _ _ _ _ _ _, fun g hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := p920_l20 hab.le x n hpos g (hm g hg)
  refine ⟨_, hy, (ContinuousMap.dist_lt_iff hε).mpr fun t => ?_⟩
  have ht := Set.mem_of_mem_of_subset t.property (p268_l06 hp).1.subset
  obtain ⟨i, hi, hcell⟩ := mem_iUnion₂.mp ht
  let u : Icc a b := ⟨x i, cellSubset hp hi (leftTags hp i hi)⟩
  let v : Icc a b := ⟨x (i + 1), cellSubset hp hi (rightTags hp i hi)⟩
  have hu' : 0 ≤ g u - y i ∧ g u - y i < ε / 4 := by
    have h := hy' i hi.le
    rw [projIcc_of_mem hab.le u.property] at h
    exact ⟨h.1, h.2.trans hstep⟩
  have hv' : 0 ≤ g v - y (i + 1) ∧ g v - y (i + 1) < ε / 4 := by
    have h := hy' (i + 1) hi
    rw [projIcc_of_mem hab.le v.property] at h
    exact ⟨h.1, h.2.trans hstep⟩
  have huv : dist u v < δ := by
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
    change |x (i + 1) - x i| < δ
    rw [abs_of_pos (sub_pos.mpr (hp.2.2.2 i hi))]
    exact hmesh i hi
  have htu : dist t u < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |t.val - x i| < δ
    rw [abs_of_nonneg (sub_nonneg.mpr hcell.1)]
    exact (sub_le_sub_right hcell.2 _).trans_lt (hmesh i hi)
  have hj := p921_l07_corrected (hu u v huv g hg) hu' hv'
  have htj := (p921_l09 hp y hi t hcell).trans_lt hj
  have hj' : |g u - y i| < ε / 4 := by rw [abs_of_nonneg hu'.1]; exact hu'.2
  rw [Real.dist_eq]
  apply (abs_sub_le _ (y i) _).trans_lt
  linarith [abs_sub_le (g t) (g u) (y i), hu t u htu g hg]

abbrev AscoliFinitePolygonalEpsilonNet := @p921_l15

end Bruckner.ElementaryRealAnalysis.Chapter13
