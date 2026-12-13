import Bruckner.ElementaryRealAnalysis.Chapter13.PeanoEuler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! PDF 924:23–25. Nonuniqueness alone would not prove that the complete
Euler sequence can fail to converge. The first positive node below selects
a sign by parity. Thereafter the polygon stays outside the transition band
`4 |y| < x²`, where the field is simply `±x`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter04 Filter Set Topology

namespace Peano

private def clip (p : ℝ × ℝ) : ℝ := min 1 (max (-1) (4 * p.2 / p.1 ^ 2))

private def switch (p : ℝ × ℝ) : ℝ :=
  p.1 * (clip p + (1 - |clip p|) * Real.cos (p.1⁻¹ * Real.pi))

private theorem switch_bound (p : ℝ × ℝ) : |switch p| ≤ |p.1| := by
  have hm : |clip p| ≤ 1 := abs_le.mpr
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  unfold switch
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hm)]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hm)
    (Real.abs_cos_le_one (p.1⁻¹ * Real.pi))]

private theorem switch_continuous : Continuous switch := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p.1 = 0
  · have hz : switch p = 0 := by simp [switch, hp]
    refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun q hq => ?_⟩
    rw [hz, Real.dist_eq, sub_zero]
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, hp, sub_zero] at hq
    exact (switch_bound q).trans_lt hq.1
  · have hc : ContinuousAt clip p :=
      continuousAt_const.inf (continuousAt_const.sup
        ((continuousAt_const.mul continuous_snd.continuousAt).div
          (continuous_fst.continuousAt.pow 2) (pow_ne_zero 2 hp)))
    have hcos : ContinuousAt (fun z : ℝ × ℝ => Real.cos (z.1⁻¹ * Real.pi)) p :=
      Real.continuous_cos.continuousAt.comp
        ((continuous_fst.continuousAt.inv₀ hp).mul (continuousAt_const (y := Real.pi)))
    exact continuous_fst.continuousAt.mul (hc.add ((continuousAt_const.sub hc.abs).mul hcos))

private theorem switch_axis (n : ℕ) : switch (1 / (n : ℝ), 0) = 1 / (n : ℝ) * (-1) ^ n := by
  have hc : clip (1 / (n : ℝ), 0) = 0 := by norm_num [clip]
  simp [switch, clip, Real.cos_nat_mul_pi]

private theorem switch_saturated {t z σ : ℝ} (ht : 0 < t) (hs : σ ^ 2 = 1)
    (hz : t ^ 2 ≤ 4 * (σ * z)) : switch (t, z) = t * σ := by
  have hc : clip (t, z) = σ := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · have h : 1 ≤ 4 * z / t ^ 2 := (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)
      exact min_eq_left (h.trans (le_max_right _ _))
    · have h : 4 * z / t ^ 2 ≤ -1 := (div_le_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)
      exact (congrArg (min (1 : ℝ)) (max_eq_left h)).trans (min_eq_right (by norm_num))
  have ha : |σ| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  simp [switch, hc, ha]

private def mesh (n j : ℕ) : ℝ := (j : ℝ) * (1 / n)

private theorem mesh_partition {n : ℕ} (hn : 0 < n) : IntervalPartition 0 1 n (mesh n) := by
  change IntervalPartition 0 1 n (fun j => (j : ℝ) * (1 / n))
  simpa only [sub_zero, zero_add] using (p924_l09 zero_lt_one hn).1

private theorem endpoint {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ 4 * ((-1 : ℝ) ^ n * EulerPolygon switch 0 (mesh n) n 1) := by
  let d := 1 / (n : ℝ)
  let σ := (-1 : ℝ) ^ n
  let u := mesh n
  let k := EulerPolygon switch 0 u n
  have hd : 0 < d := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs : σ ^ 2 = 1 := by
    unfold σ
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  have hp : IntervalPartition 0 1 n u := mesh_partition (by omega)
  have width (i : ℕ) : u (i + 1) - u i = d := by
    simp only [u, mesh, d, Nat.cast_add, Nat.cast_one]
    ring
  have step (i : ℕ) (hi : i < n) : k (u (i + 1)) = k (u i) + switch (u i, k (u i)) * d := by
    rw [← width i]
    exact p924_l13 hp switch 0 hi
  have h₀ : k 0 = 0 := (p924_l17 hp switch 0).2.1
  have h₁ : k (u 1) = 0 := by
    have he := step 0 (by omega)
    rw [hp.2.1, h₀] at he
    simpa [switch] using he
  have h₁' : u 1 = d := by simp [u, mesh, d]
  have h₂ : k (u 2) = d * σ * d := by
    have he := step 1 (by omega)
    rw [h₁, h₁', zero_add] at he
    exact he.trans (congrArg (fun x => x * d) (switch_axis n))
  have lower (i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) : u i ^ 2 ≤ 4 * (σ * k (u i)) := by
    induction i, hi using Nat.le_induction with
    | base =>
      have hu : u 2 = 2 * d := by norm_num [u, mesh, d]
      rw [h₂, hu]
      exact le_of_eq (by
        calc
          (2 * d) ^ 2 = 4 * (1 * d ^ 2) := by ring
          _ = 4 * (σ ^ 2 * d ^ 2) := by rw [hs]
          _ = _ := by ring)
    | succ i hi ih =>
      have hprev := ih (by omega)
      have hu : d ≤ u i := by
        change d ≤ (i : ℝ) * d
        exact le_mul_of_one_le_left hd.le (by exact_mod_cast (show 1 ≤ i by omega))
      have hnext : u (i + 1) = u i + d := by linarith [width i]
      have hmul : σ * (u i * σ * d) = u i * d := by
        calc
          _ = σ ^ 2 * u i * d := by ring
          _ = _ := by rw [hs, one_mul]
      rw [step i hin, switch_saturated (hd.trans_le hu) hs hprev, hnext, mul_add σ, hmul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) hd.le, sq_nonneg d]
  have he := lower n hn le_rfl
  rw [hp.2.2.1, one_pow] at he
  exact he

end Peano

open Peano in
theorem p924_l24 :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧
      ¬ ∃ k : ℝ → ℝ, TendstoUniformlyOn
        (fun n : ℕ => EulerPolygon F 0 (fun j => (j : ℝ) * (1 / ↑(n + 1))) (n + 1))
        k atTop (Icc 0 1) := by
  refine ⟨switch, switch_continuous, ?_⟩
  rintro ⟨k, hk⟩
  let K := fun n => EulerPolygon switch 0 (mesh n) n
  have hv : Tendsto (fun n => K (n + 1) 1) atTop (𝓝 (k 1)) :=
    hk.tendsto_at (right_mem_Icc.mpr zero_le_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hv (1 / 4) (by norm_num))
  let m := 2 * (N + 1)
  have hm : 2 ≤ m := by unfold m; omega
  have he : (-1 : ℝ) ^ m = 1 := by unfold m; rw [pow_mul, neg_one_sq, one_pow]
  have hodd : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, he, one_mul]
  have h₁ := hN (m - 1) (by unfold m; omega)
  have h₂ := hN m (by unfold m; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Real.dist_eq, abs_lt] at h₁
  rw [Real.dist_eq, abs_lt] at h₂
  have h₃ : 1 ≤ 4 * ((-1 : ℝ) ^ m * K m 1) := endpoint hm
  have h₄ : 1 ≤ 4 * ((-1 : ℝ) ^ (m + 1) * K (m + 1) 1) := endpoint (by omega)
  rw [he] at h₃
  rw [hodd] at h₄
  linarith [h₁.2, h₂.1]

abbrev ContinuousFieldCanHaveDivergentEulerPolygons := p924_l24

end Bruckner.ElementaryRealAnalysis.Chapter13
