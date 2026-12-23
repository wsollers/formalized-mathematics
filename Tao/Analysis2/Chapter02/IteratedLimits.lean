import Tao.Analysis2.Chapter02.Arithmetic
import Tao.Analysis1.Chapter01.IteratedLimits
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exercise 2.2.9. Iterated limits, upper and lower limits (PDF 42–43).
The radii in the printed supremum and infimum include the center.
Ordinary limits below use punctured neighborhoods. -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Filter Topology
open scoped Classical

def p043_l14 (f : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨅ r > (0 : ℝ), ⨆ y : ℝ, ⨆ _ : |y - x| < r, (f y : EReal)
abbrev UpperAt := p043_l14

def p043_l16 (f : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨆ r > (0 : ℝ), ⨅ y : ℝ, ⨅ _ : |y - x| < r, (f y : EReal)
abbrev LowerAt := p043_l16

theorem upperAt_eq (f : ℝ → ℝ) (x : ℝ) :
    UpperAt f x = limsup (fun y => (f y : EReal)) (𝓝 x) := by
  rw [Metric.nhds_basis_ball.limsup_eq_iInf_iSup]
  simp only [UpperAt, p043_l14, Metric.mem_ball, Real.dist_eq]

theorem lowerAt_eq (f : ℝ → ℝ) (x : ℝ) :
    LowerAt f x = liminf (fun y => (f y : EReal)) (𝓝 x) := by
  rw [Metric.nhds_basis_ball.liminf_eq_iSup_iInf]
  simp only [LowerAt, p043_l16, Metric.mem_ball, Real.dist_eq]

variable {a b L : ℝ} {F : Coordinates 2 → ℝ}

theorem planeLimit (h : ContinuousAtIn euclideanDistance RealDistance F ![a,b]) :
    Tendsto (fun p : ℝ × ℝ => F ![p.1,p.2]) (𝓝 a ×ˢ 𝓝 b) (𝓝 (F ![a,b])) := by
  rw [← nhds_prod_eq]
  have hp := (lemma_2_2_1_a (distLaws (ℝ × ℝ)) Prod.fst Prod.snd (a,b)).mp
    ⟨continuousAtBridge.mpr continuous_fst.continuousAt,
      continuousAtBridge.mpr continuous_snd.continuousAt⟩
  exact continuousAtBridge.mp (corollary_2_1_7_a (distLaws (ℝ × ℝ))
    (example_1_1_6 _) example_1_1_4 hp h)

theorem sliceEnvelopes {f : ℝ → ℝ → ℝ}
    (h : Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (𝓝 a ×ˢ 𝓝 b) (𝓝 L)) :
    Tendsto (fun x => UpperAt (f x) b) (𝓝 a) (𝓝 (L : EReal)) ∧
    Tendsto (fun x => LowerAt (f x) b) (𝓝 a) (𝓝 (L : EReal)) := by
  have ht : Tendsto (fun p : ℝ × ℝ => (f p.1 p.2 : EReal))
      (𝓝 a ×ˢ 𝓝 b) (𝓝 (L : EReal)) := (continuous_coe_real_ereal.tendsto _).comp h
  have hle (x : ℝ) : LowerAt (f x) b ≤ UpperAt (f x) b := by
    rw [upperAt_eq, lowerAt_eq]
    exact liminf_le_limsup
  have hlo : ∀ c : EReal, c < L → ∀ᶠ x in 𝓝 a, c < LowerAt (f x) b := by
    intro c hc
    obtain ⟨m, hcm, hm⟩ := exists_between hc
    filter_upwards [(ht.eventually (lt_mem_nhds hm)).curry] with x hx
    rw [lowerAt_eq]
    exact hcm.trans_le (le_liminf_of_le (h := hx.mono (fun _ hk => hk.le)))
  have hhi : ∀ c : EReal, L < c → ∀ᶠ x in 𝓝 a, UpperAt (f x) b < c := by
    intro c hc
    obtain ⟨m, hm, hmc⟩ := exists_between hc
    filter_upwards [(ht.eventually (gt_mem_nhds hm)).curry] with x hx
    rw [upperAt_eq]
    exact (limsup_le_of_le (h := hx.mono (fun _ hk => hk.le))).trans_lt hmc
  exact ⟨tendsto_order.mpr ⟨fun c hc => (hlo c hc).mono fun x hx => hx.trans_le (hle x), hhi⟩,
    tendsto_order.mpr ⟨hlo, fun c hc => (hhi c hc).mono fun x hx => (hle x).trans_lt hx⟩⟩

theorem exercise_2_2_9 (h : ContinuousAtIn euclideanDistance RealDistance F ![a,b]) :
    Tendsto (fun x => UpperAt (fun y => F ![x,y]) b) (𝓝 a) (𝓝 (F ![a,b] : EReal)) ∧
    Tendsto (fun y => UpperAt (fun x => F ![x,y]) a) (𝓝 b) (𝓝 (F ![a,b] : EReal)) ∧
    Tendsto (fun x => LowerAt (fun y => F ![x,y]) b) (𝓝 a) (𝓝 (F ![a,b] : EReal)) ∧
    Tendsto (fun y => LowerAt (fun x => F ![x,y]) a) (𝓝 b) (𝓝 (F ![a,b] : EReal)) := by
  have hs := sliceEnvelopes (f := fun x y => F ![x,y]) (planeLimit h)
  have ht := sliceEnvelopes (a := b) (b := a) (L := F ![a,b]) (f := fun y x => F ![x,y])
    ((planeLimit h).comp tendsto_prod_swap)
  exact ⟨hs.1, ht.1, hs.2, ht.2⟩

abbrev IteratedUpperLowerLimits := @exercise_2_2_9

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
