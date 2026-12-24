import Tao.Analysis2.Chapter01.Subsequences
import Tao.Analysis2.Chapter01.PiDecimals
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.LiminfLimsup

/-! §1.4. The decimal approximants to π, metric completeness, and subspaces. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology Set Real

variable {X : Type*} {d : X → X → ℝ}

theorem example_1_4_8 :
    ConvergesIn RealDistance 0 (fun n => (rationalPi n : ℝ)) π ∧
    CauchyIn dist rationalPi ∧ ¬ ∃ q : ℚ, ConvergesIn dist 0 rationalPi q := by
  have hl : ConvergesIn RealDistance 0 (fun n => (rationalPi n : ℝ)) π := by
    rw [remark_1_1_15]
    intro ε hε
    have hzero : Tendsto (fun n : ℕ => (1 / 10 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hzero.eventually (gt_mem_nhds hε))
    refine ⟨N, by omega, fun n hn => ?_⟩
    dsimp only
    rw [piDecimalCast]
    have hpos : 0 < (10 : ℝ) ^ n := by positivity
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (Int.floor_le _)))]
    refine le_trans ?_ (hN n hn).le
    rw [div_pow, one_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
    linarith [Int.lt_floor_add_one (π * 10 ^ n)]
  have hu := lemma_1_4_7 example_1_1_4 hl
  refine ⟨hl, hu, ?_⟩
  rintro ⟨q, hq⟩
  exact irrational_pi.ne_rat q (proposition_1_1_20 example_1_1_4 hl
    (show ConvergesIn RealDistance 0 (fun n => (rationalPi n : ℝ)) (q : ℝ) from hq))

abbrev RationalPiGap := example_1_4_8

def definition_1_4_10 (d : X → X → ℝ) :=
  ∀ u : ℕ → X, CauchyIn d u → ∃ x, ConvergesIn d 0 u x

abbrev CompleteIn := @definition_1_4_10

theorem completeBridge [MetricSpace X] : CompleteIn (dist : X → X → ℝ) ↔ CompleteSpace X := by
  constructor
  · intro h
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨x, hx⟩ := h u (cauchyBridge.mpr hu)
    exact ⟨x, convergenceBridge.mp hx⟩
  · intro h u hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchyBridge.mp hu)
    exact ⟨x, convergenceBridge.mpr hx⟩

theorem example_1_4_11 : CompleteIn RealDistance ∧ ¬ CompleteIn (dist : ℚ → ℚ → ℝ) := by
  constructor
  · intro u cauchy
    obtain ⟨N, tailClose⟩ := cauchy 1 zero_lt_one
    have tailBounds (n : ℕ) (late : N ≤ n) :
        u N - 1 ≤ u n ∧ u n ≤ u N + 1 := by
      have near : |u n - u N| < 1 := tailClose n late N le_rfl
      obtain ⟨lower, upper⟩ := abs_lt.mp near
      constructor <;> linarith
    have below : IsBoundedUnder (· ≥ ·) atTop u :=
      ⟨u N - 1, eventually_map.mpr <| eventually_atTop.mpr
        ⟨N, fun n late => (tailBounds n late).1⟩⟩
    have above : IsBoundedUnder (· ≤ ·) atTop u :=
      ⟨u N + 1, eventually_map.mpr <| eventually_atTop.mpr
        ⟨N, fun n late => (tailBounds n late).2⟩⟩
    obtain ⟨φ, increasing, converges⟩ :=
      (MapClusterPt.limsup below.isCoboundedUnder_le above).tendsto_subseq
    exact ⟨limsup u atTop, lemma_1_4_9 example_1_1_4 cauchy
      (v := u ∘ φ) ⟨φ, increasing, fun _ => rfl⟩ (convergenceBridge.mpr converges)⟩
  · intro complete
    exact RationalPiGap.2.2 (complete rationalPi RationalPiGap.2.1)

abbrev RealCompleteRationalIncomplete := example_1_4_11

theorem proposition_1_4_12_a (hd : MetricLaws d) (Y : Set X)
    (hY : CompleteIn (fun x y : Y => d x y)) : ClosedIn d Y := by
  apply (proposition_1_2_15_b hd Y).1.mpr
  intro x hx
  obtain ⟨u, hu, hx⟩ := (proposition_1_2_10 hd Y x).2.mp hx
  let v : ℕ → Y := fun n => ⟨u (n + 1), hu _ (by omega)⟩
  have hv : ConvergesIn d 0 (fun n => (v n).val) x := by
    intro ε hε
    obtain ⟨N, _, hN⟩ := hx ε hε
    exact ⟨N, by omega, fun n hn => hN (n + 1) (by omega)⟩
  have hvc := lemma_1_4_7 hd hv
  obtain ⟨y, hy⟩ := hY v hvc
  have heq : x = y.val := proposition_1_1_20 hd hv hy
  exact heq.symm ▸ y.property

abbrev CompleteSubspaceClosed := @proposition_1_4_12_a

theorem proposition_1_4_12_b (hd : MetricLaws d) (hc : CompleteIn d)
    (Y : Set X) (hY : ClosedIn d Y) : CompleteIn (fun x y : Y => d x y) := by
  intro u hu
  obtain ⟨x, hx⟩ := hc (fun n => (u n).val) hu
  have hm : x ∈ Y := (proposition_1_2_15_b hd Y).2.mp hY 0 _ x (fun n _ => (u n).property) hx
  exact ⟨⟨x, hm⟩, hx⟩

abbrev ClosedSubspaceComplete := @proposition_1_4_12_b
abbrev exercise_1_4_7_a := @proposition_1_4_12_a
abbrev VerifyCompleteSubspaceClosed := @exercise_1_4_7_a
abbrev exercise_1_4_7_b := @proposition_1_4_12_b
abbrev VerifyClosedSubspaceComplete := @exercise_1_4_7_b

theorem p031_l41 :
    ClosedIn (dist : ℚ → ℚ → ℝ) univ ∧
    ¬ ClosedIn RealDistance (Set.range ((↑) : ℚ → ℝ)) := by
  refine ⟨(remark_1_2_14 (distLaws ℚ)).2.1.2.2, fun h => ?_⟩
  have hp := (proposition_1_2_15_b example_1_1_4 _).2.mp h 0 _ π
    (fun n _ => mem_range_self (rationalPi n)) example_1_4_8.1
  exact irrational_pi hp

abbrev RationalClosednessDependsOnAmbient := p031_l41

end
end Tao.Analysis2.Chapter01
