import Tao.Analysis2.Chapter01.Metrics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Basic

/-! §1.1. Convergence for a specified metric (PDF 19–24). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology
open scoped Classical

variable {X : Type*} {d : X → X → ℝ} {u v : ℕ → X} {m : ℤ} {x y : X}

def definition_1_1_14 (d : X → X → ℝ) (m : ℤ) (u : ℕ → X) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, m ≤ N ∧ ∀ n ≥ N, d (u n) x ≤ ε

abbrev ConvergesIn := @definition_1_1_14

theorem p020_l06 (hd : MetricLaws d) :
    ConvergesIn d m u x ↔ Tendsto (fun n => d (u n) x) atTop (𝓝 0) := by
  rw [← realConvergence_iff m]
  simp only [ConvergesIn, definition_1_1_14, RealConvergence, p016_l05, zero_sub,
    abs_neg, abs_of_nonneg (hd.nonneg _ _)]

abbrev DistanceLimitCriterion := @p020_l06

theorem convergenceBridge [PseudoMetricSpace X] :
    ConvergesIn dist m u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, _, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn => (hN n hn).trans_lt (half_lt_self hε)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨max N m.toNat, by omega, fun n hn => (hN n (by omega)).le⟩

theorem remark_1_1_15 (m : ℤ) (u : ℕ → ℝ) (x : ℝ) :
    ConvergesIn RealDistance m u x ↔ RealConvergence m u x := by
  rw [p020_l06 example_1_1_4, ← realConvergence_iff m, ← lemma_1_1_1]

abbrev RealConvergenceAgreement := remark_1_1_15

theorem remark_1_1_16 {m' : ℤ} (hm : m ≤ m') (h : ConvergesIn d m u x) :
    ConvergesIn d m' u x := by
  intro ε hε
  obtain ⟨N, hN, hbound⟩ := h ε hε
  refine ⟨N + (m' - m).toNat, ?_, fun n hn => hbound n (by omega)⟩
  rw [Nat.cast_add, Int.toNat_of_nonneg (sub_nonneg.mpr hm)]
  omega

abbrev MoveStartingPoint := @remark_1_1_16

theorem proposition_1_1_19 :
    ConvergesIn discreteDistance m u x ↔ ∃ N : ℕ, m ≤ N ∧ ∀ n ≥ N, u n = x := by
  constructor
  · intro h
    obtain ⟨N, hm, hN⟩ := h (1 / 2) (by norm_num)
    refine ⟨N, hm, fun n hn => ?_⟩
    by_contra hne
    have := hN n hn
    norm_num [discreteDistance, hne] at this
  · rintro ⟨N, hm, hN⟩ ε hε
    exact ⟨N, hm, fun n hn => by rw [hN n hn, (example_1_1_11 X).self]; exact hε.le⟩

abbrev DiscreteLimitCriterion := @proposition_1_1_19
abbrev exercise_1_1_13 := @proposition_1_1_19
abbrev VerifyDiscreteLimit := @exercise_1_1_13

theorem proposition_1_1_20 (hd : MetricLaws d) (hx : ConvergesIn d m u x)
    (hy : ConvergesIn d m u y) : x = y := by
  by_contra hne
  have hpos := hd.pos _ _ hne
  obtain ⟨N, _, hN⟩ := hx (d x y / 3) (by linarith)
  obtain ⟨M, _, hM⟩ := hy (d x y / 3) (by linarith)
  have h := hd.triangle x (u (max N M)) y
  rw [hd.symm x (u (max N M))] at h
  linarith [hN _ (le_max_left N M), hM _ (le_max_right N M)]

abbrev UniqueLimit := @proposition_1_1_20
abbrev exercise_1_1_14 := @proposition_1_1_20
abbrev VerifyUniqueLimit := @exercise_1_1_14

theorem exercise_1_1_16 (hd : MetricLaws d) (hx : ConvergesIn d 1 u x)
    (hy : ConvergesIn d 1 v y) :
    Tendsto (fun n => d (u n) (v n)) atTop (𝓝 (d x y)) := by
  rw [← realConvergence_iff 1]
  intro ε hε
  obtain ⟨N, hm, hN⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨M, _, hM⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max N M, by omega, fun n hn => ?_⟩
  have hu := hN n (by omega)
  have hv := hM n (by omega)
  have h₁ := hd.triangle x (u n) y
  have h₂ := hd.triangle (u n) x (v n)
  rw [hd.symm x (u n)] at h₁
  have h₃ := hd.triangle x y (v n)
  rw [hd.symm y (v n)] at h₃
  exact abs_le.mpr ⟨by linarith, by linarith [hd.triangle (u n) (v n) y]⟩

abbrev DistanceOfLimits := @exercise_1_1_16

abbrev UnitSegment := Set.Icc (0 : ℝ) 1
def leftEnd : UnitSegment := ⟨0, le_rfl, zero_le_one⟩
def rightEnd : UnitSegment := ⟨1, zero_le_one, le_rfl⟩

def reciprocalPoint (n : ℕ) : UnitSegment :=
  ⟨1 / (n : ℝ), by
    by_cases hn : n = 0
    · simp [hn]
    exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_one
      (show (1 : ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) |>.trans (by norm_num)⟩⟩

def swapEndpoints : Equiv.Perm UnitSegment := Equiv.swap leftEnd rightEnd

def swappedDistance (x y : UnitSegment) := RealDistance (swapEndpoints x) (swapEndpoints y)

theorem remark_1_1_21 :
    MetricLaws swappedDistance ∧
    ConvergesIn (fun x y : UnitSegment => RealDistance x y) 1 reciprocalPoint leftEnd ∧
    ConvergesIn swappedDistance 1 reciprocalPoint rightEnd ∧ leftEnd ≠ rightEnd := by
  have hd := example_1_1_5 example_1_1_4 (Set.Icc 0 1)
  have hs : MetricLaws swappedDistance := pullbackLaws hd swapEndpoints swapEndpoints.injective
  have hzero : ConvergesIn (fun x y : UnitSegment => RealDistance x y) 1
      reciprocalPoint leftEnd :=
    (remark_1_1_15 1 (fun n : ℕ => 1 / (n : ℝ)) 0).mpr
      ((realConvergence_iff ..).mpr tendsto_one_div_atTop_nhds_zero_nat)
  refine ⟨hs, hzero, ?_, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  intro ε hε
  obtain ⟨N, _, hN⟩ := hzero ε hε
  refine ⟨max N 2, by omega, fun n hn => ?_⟩
  have hlarge : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hleft : reciprocalPoint n ≠ leftEnd := by
    intro h
    have hp : 0 < 1 / (n : ℝ) := by positivity
    exact hp.ne' (congrArg Subtype.val h)
  have hright : reciprocalPoint n ≠ rightEnd := by
    intro h
    have hl : 1 / (n : ℝ) < 1 := (div_lt_one (by positivity)).mpr hlarge
    exact hl.ne (congrArg Subtype.val h)
  unfold swappedDistance swapEndpoints
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hleft hright]
  exact hN n (by omega)

abbrev LimitsAfterEndpointSwap := remark_1_1_21

end
end Tao.Analysis2.Chapter01
