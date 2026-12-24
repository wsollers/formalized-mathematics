import Tao.Analysis2.Chapter02.SliceEnvelopes
import Tao.Analysis1.Chapter01.IteratedLimits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exercise 2.2.9. Iterated limits, upper and lower limits (PDF 42–43).
The radii in the printed supremum and infimum include the center.
Ordinary limits below use punctured neighborhoods. -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Filter Topology
open scoped Classical

variable {a b L : ℝ} {F : Coordinates 2 → ℝ}

def IteratedLimit (f : ℝ → ℝ → ℝ) (a b L : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ x in 𝓝[≠] a, Tendsto (f x) (𝓝[≠] b) (𝓝 (g x))) ∧
    Tendsto g (𝓝[≠] a) (𝓝 L)

theorem iteratedLimit_eq {f : ℝ → ℝ → ℝ} {l : ℝ}
    (h : Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (𝓝 a ×ˢ 𝓝 b) (𝓝 L))
    (hl : IteratedLimit f a b l) : l = L := by
  obtain ⟨g, hg, hlim⟩ := hl
  have ht := h.mono_left (prod_mono (nhdsWithin_le_nhds (s := {a}ᶜ))
    (nhdsWithin_le_nhds (s := {b}ᶜ)))
  apply tendsto_nhds_unique hlim
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨m, hcm, hm⟩ := exists_between hc
    filter_upwards [hg, (ht.eventually (lt_mem_nhds hm)).curry] with x hx hbound
    exact hcm.trans_le (ge_of_tendsto hx (hbound.mono fun _ hk => hk.le))
  · intro c hc
    obtain ⟨m, hm, hmc⟩ := exists_between hc
    filter_upwards [hg, (ht.eventually (gt_mem_nhds hm)).curry] with x hx hbound
    exact (le_of_tendsto hx (hbound.mono fun _ hk => hk.le)).trans_lt hmc

theorem exercise_2_2_9_limits {l r : ℝ}
    (h : ContinuousAtIn euclideanDistance RealDistance F ![a,b])
    (hl : IteratedLimit (fun x y => F ![x,y]) a b l)
    (hr : IteratedLimit (fun y x => F ![x,y]) b a r) : l = r := by
  have he := iteratedLimit_eq (planeLimit h) hl
  exact he.trans (iteratedLimit_eq (L := F ![a,b]) ((planeLimit h).comp tendsto_prod_swap) hr).symm

abbrev EqualIteratedLimits := @exercise_2_2_9_limits

open Tao.Analysis1.Chapter01 in
theorem exercise_2_2_9_comparison :
    ¬ ContinuousAtIn euclideanDistance RealDistance
      (fun z : Coordinates 2 => example_1_2_7_ratio (z 0) (z 1)) ![0,0] := by
  intro h
  apply one_ne_zero (α := ℝ)
  apply exercise_2_2_9_limits h
  · exact ⟨fun _ => 1, (eventually_mem_nhdsWithin).mono
      (fun x hx => (example_1_2_7_along_axes x hx).1), tendsto_const_nhds⟩
  · exact ⟨fun _ => 0, (eventually_mem_nhdsWithin).mono
      (fun y hy => (example_1_2_7_along_axes y hy).2), tendsto_const_nhds⟩

abbrev UnequalLimitsPrecludeContinuity := exercise_2_2_9_comparison

open Real

/-- Totalized real division already gives the prescribed value on the axes. -/
def oscillatingSlice (x y : ℝ) : ℝ := y * sin (1 / x)

theorem oscillatingSlice_eq (x y : ℝ) :
    oscillatingSlice x y = if x * y ≠ 0 then y * sin (1 / x) else 0 := by
  by_cases h : x * y = 0
  · rcases mul_eq_zero.mp h with rfl | rfl <;> simp [oscillatingSlice]
  · simp [oscillatingSlice, h]

theorem oscillatingSlice_limit {y l : ℝ}
    (h : Tendsto (fun x => oscillatingSlice x y) (𝓝[≠] 0) (𝓝 l)) : y = 0 := by
  have he (c : ℝ) : l = y * sin c := by
    have ht : Tendsto (fun n : ℕ => c + n * (2 * π)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    have hu : Tendsto (fun n : ℕ => (c + n * (2 * π))⁻¹) atTop (𝓝[≠] 0) :=
      (tendsto_inv_atTop_nhdsGT_zero.comp ht).mono_right (nhdsGT_le_nhdsNE _)
    apply tendsto_nhds_unique (h.comp hu)
    simp only [Function.comp_def, oscillatingSlice, one_div, inv_inv, sin_add_nat_mul_two_pi]
    exact tendsto_const_nhds
  have := (he (π / 2)).symm.trans (he 0)
  simpa using this

theorem exercise_2_2_9_oscillation :
    ContinuousAtIn euclideanDistance RealDistance
        (fun z : Coordinates 2 => oscillatingSlice (z 0) (z 1)) ![0,0] ∧
      IteratedLimit oscillatingSlice 0 0 0 ∧
      ¬ ∃ l, IteratedLimit (fun y x => oscillatingSlice x y) 0 0 l := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨ε, hε, fun z hz => ?_⟩
    have hy := (coordinate_le_euclidean z ![0,0] 1).trans_lt hz
    have ht : |z 1| < ε := by simpa using hy
    change |oscillatingSlice (z 0) (z 1) - oscillatingSlice 0 0| < ε
    simp only [oscillatingSlice, zero_mul, sub_zero, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans_lt ht
  · refine ⟨fun _ => 0, Eventually.of_forall (fun x => ?_), tendsto_const_nhds⟩
    have ht : Tendsto (fun y : ℝ => y) (𝓝[≠] 0) (𝓝 0) := continuousWithinAt_id.tendsto
    change Tendsto (fun y => y * sin (1 / x)) (𝓝[≠] 0) (𝓝 0)
    simpa only [zero_mul] using ht.mul_const (sin (1 / x))
  · rintro ⟨l, g, hg, _⟩
    obtain ⟨y, hy, h⟩ := (eventually_mem_nhdsWithin.and hg).exists
    exact hy (oscillatingSlice_limit h)

abbrev MissingIteratedLimit := exercise_2_2_9_oscillation

end

end Tao.Analysis2.Chapter02
