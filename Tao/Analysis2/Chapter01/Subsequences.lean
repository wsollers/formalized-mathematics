import Tao.Analysis2.Chapter01.OpenClosed
import Tao.Analysis2.Chapter01.FiniteConvergence
import Mathlib.Topology.MetricSpace.Cauchy

/-! §1.4. Subsequences and limit points. As in Analysis I §6.6, offset k
from the first allowed index m labels the term at m + k. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology Set

variable {X : Type*} {d : X → X → ℝ} {u v : ℕ → X} {x y : X}

def definition_1_4_1 (v u : ℕ → X) := ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, v k = u (φ k)

abbrev Subsequence := @definition_1_4_1

theorem integerSelectorOffsets (m : ℤ) (a : ℕ → ℤ) :
    (m ≤ a 0 ∧ StrictMono a) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, a k = m + (φ k : ℤ) := by
  constructor
  · rintro ⟨hm, ha⟩
    have hs (i : ℕ) : m ≤ a i := hm.trans (ha.monotone (Nat.zero_le _))
    refine ⟨fun k => (a k - m).toNat, fun i j hij => ?_, fun k => ?_⟩
    · dsimp only
      have := ha hij
      have := hs i
      omega
    · dsimp only
      have := hs k
      omega
  · rintro ⟨φ, hφ, h⟩
    refine ⟨by rw [h]; omega, fun i j hij => ?_⟩
    rw [h, h]
    exact add_lt_add_right (by exact_mod_cast hφ hij) _

theorem example_1_4_2 :
    Subsequence (fun k => reciprocalPair ((k + 1) ^ 2)) (fun k => reciprocalPair (k + 1)) ∧
    Subsequence (fun _ => (1 : ℝ)) (fun k => if k % 2 = 0 then (1 : ℝ) else 0) := by
  constructor
  · refine ⟨fun k => (k + 1) ^ 2 - 1, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
    · have h : (k + 1) ^ 2 < (k + 1 + 1) ^ 2 := by nlinarith [Nat.zero_le k]
      have : 0 < (k + 1) ^ 2 := by positivity
      omega
    · dsimp only
      rw [Nat.sub_add_cancel (show 1 ≤ (k + 1) ^ 2 from Nat.one_le_iff_ne_zero.mpr (by positivity))]
  · exact ⟨fun k => 2 * k, fun _ _ h => by dsimp; omega, fun k => by simp⟩

abbrev SquaresAndAlternation := example_1_4_2

theorem lemma_1_4_3 (hu : ConvergesIn d 0 u x) (hv : Subsequence v u) :
    ConvergesIn d 0 v x := by
  obtain ⟨φ, hφ, h⟩ := hv
  intro ε hε
  obtain ⟨N, hm, hN⟩ := hu ε hε
  exact ⟨N, hm, fun n hn => by rw [h]; exact hN _ (hn.trans (hφ.id_le n))⟩

abbrev SubsequenceLimit := @lemma_1_4_3
abbrev exercise_1_4_1 := @lemma_1_4_3
abbrev VerifySubsequenceLimit := @exercise_1_4_1

theorem p030_l32 :
    (∃ v, Subsequence v (fun k => if k % 2 = 0 then (1 : ℝ) else 0) ∧
      ConvergesIn RealDistance 0 v 1) ∧
    ¬ ∃ x, ConvergesIn RealDistance 0 (fun k => if k % 2 = 0 then (1 : ℝ) else 0) x := by
  have hc (a : ℝ) : ConvergesIn RealDistance 0 (fun _ => a) a :=
    fun _ hε => ⟨0, by simp, fun _ _ => (example_1_1_4.self _).trans_le hε.le⟩
  refine ⟨⟨_, example_1_4_2.2, hc _⟩, ?_⟩
  rintro ⟨x, h⟩
  have hz : Subsequence (fun _ => (0 : ℝ)) (fun k => if k % 2 = 0 then (1 : ℝ) else 0) :=
    ⟨fun k => 2 * k + 1, fun _ _ h => by dsimp; omega, fun k => by dsimp only; rw [if_neg (by omega)]⟩
  have ho := proposition_1_1_20 example_1_1_4 (lemma_1_4_3 h example_1_4_2.2) (hc 1)
  have hzero := proposition_1_1_20 example_1_1_4 (lemma_1_4_3 h hz) (hc 0)
  exact one_ne_zero (ho.symm.trans hzero)

abbrev AlternatingDivergence := p030_l32

def definition_1_4_4 (d : X → X → ℝ) (u : ℕ → X) (x : X) :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n ≥ N, d (u n) x ≤ ε

abbrev LimitPoint := @definition_1_4_4

theorem proposition_1_4_5 :
    LimitPoint d u x ↔ ∃ v, Subsequence v u ∧ ConvergesIn d 0 v x := by
  constructor
  · intro h
    have hh : ∀ k : ℕ, ∃ᶠ n in atTop, d (u n) x ≤ 1 / ((k : ℝ) + 1) :=
      fun k => frequently_atTop.mpr fun N => h N _ (by positivity)
    obtain ⟨φ, hφ, hp⟩ := extraction_forall_of_frequently hh
    refine ⟨u ∘ φ, ⟨φ, hφ, fun _ => rfl⟩, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    exact ⟨N, by omega, fun n hn => (hp n).trans (hN n hn).le⟩
  · rintro ⟨v, ⟨φ, hφ, h⟩, hv⟩ N ε hε
    obtain ⟨M, _, hM⟩ := hv ε hε
    exact ⟨φ (max M N), (le_max_right _ _).trans (hφ.id_le _),
      by rw [← h]; exact hM _ (le_max_left ..)⟩

abbrev LimitPointBySubsequence := @proposition_1_4_5
abbrev exercise_1_4_2 := @proposition_1_4_5
abbrev VerifyLimitPointCriterion := @exercise_1_4_2

def definition_1_4_6 (d : X → X → ℝ) (u : ℕ → X) :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, d (u j) (u k) < ε

abbrev CauchyIn := @definition_1_4_6

theorem cauchyBridge [PseudoMetricSpace X] : CauchyIn dist u ↔ CauchySeq u :=
  Metric.cauchySeq_iff.symm

theorem lemma_1_4_7 (hd : MetricLaws d) (hx : ConvergesIn d 0 u x) : CauchyIn d u := by
  intro ε hε
  obtain ⟨N, _, hN⟩ := hx (ε / 3) (by positivity)
  refine ⟨N, fun j hj k hk => ?_⟩
  have h := hd.triangle (u j) x (u k)
  rw [hd.symm x (u k)] at h
  linarith [hN j hj, hN k hk]

abbrev ConvergentIsCauchy := @lemma_1_4_7
abbrev exercise_1_4_3 := @lemma_1_4_7
abbrev VerifyConvergentIsCauchy := @exercise_1_4_3

theorem p031_l06 (hu : CauchyIn d u) (hv : Subsequence v u) : CauchyIn d v := by
  obtain ⟨φ, hφ, h⟩ := hv
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun j hj k hk => ?_⟩
  rw [h, h]
  exact hN _ (hj.trans (hφ.id_le j)) _ (hk.trans (hφ.id_le k))

abbrev CauchySubsequence := @p031_l06

theorem lemma_1_4_9 (hd : MetricLaws d) (hu : CauchyIn d u) (hv : Subsequence v u)
    (hx : ConvergesIn d 0 v x) : ConvergesIn d 0 u x := by
  have hl := proposition_1_4_5.mpr ⟨v, hv, hx⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hu _ (half_pos hε)
  obtain ⟨j, hj, h⟩ := hl N _ (half_pos hε)
  exact ⟨N, by omega, fun k hk => (hd.triangle _ (u j) _).trans
    ((add_le_add (hN k hk j hj).le h).trans_eq (add_halves ε))⟩

abbrev CauchyWithConvergentSubsequence := @lemma_1_4_9
abbrev exercise_1_4_4 := @lemma_1_4_9
abbrev VerifyCauchySubsequenceLimit := @exercise_1_4_4

theorem exercise_1_4_5 (h : LimitPoint d u x) : x ∈ ClosureOf d (Set.range u) := by
  intro r hr
  obtain ⟨n, _, hn⟩ := h 0 _ (half_pos hr)
  exact ⟨_, hn.trans_lt (half_lt_self hr), mem_range_self n⟩

abbrev LimitPointAdherent := @exercise_1_4_5

theorem exercise_1_4_5_converse :
    ∃ u : ℕ → Bool, true ∈ ClosureOf discreteDistance (Set.range u) ∧
      ¬ LimitPoint discreteDistance u true := by
  let u := fun k : ℕ => decide (k = 0)
  refine ⟨u, fun r hr => ⟨u 0, ?_, mem_range_self 0⟩, ?_⟩
  · exact ((example_1_1_11 Bool).self true).trans_lt hr
  · intro h
    obtain ⟨k, hk, hb⟩ := h 1 (1/2) (by norm_num)
    norm_num [u, discreteDistance, show k ≠ 0 by omega] at hb

abbrev AdherenceDoesNotImplyLimitPoint := exercise_1_4_5_converse

theorem exercise_1_4_6 (hd : MetricLaws d) (hu : CauchyIn d u)
    (hx : LimitPoint d u x) (hy : LimitPoint d u y) : x = y := by
  obtain ⟨v, hv, hvx⟩ := proposition_1_4_5.mp hx
  obtain ⟨w, hw, hwy⟩ := proposition_1_4_5.mp hy
  exact proposition_1_1_20 hd (lemma_1_4_9 hd hu hv hvx) (lemma_1_4_9 hd hu hw hwy)

abbrev CauchyUniqueLimitPoint := @exercise_1_4_6

end
end Tao.Analysis2.Chapter01
