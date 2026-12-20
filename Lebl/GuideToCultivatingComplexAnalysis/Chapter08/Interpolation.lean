import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Plane

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Complex Chapter02 Chapter03
open scoped Topology

abbrev p202_l58 := @tendsto_pow_atTop_nhds_zero_of_norm_lt_one
abbrev SmallPowersVanish := @p202_l58

theorem p202_l56 {S : Set ℂ} (s : sparse univ S) {p c : ℂ} (v : p ∉ S)
    {r ε : ℝ} (q : 0 ≤ r) (b : r < ‖p‖) (e : 0 < ε) :
    ∃ F, Differentiable ℂ F ∧ F p = c ∧ (∀ z ∈ S, F z = 0) ∧
      ∀ z ∈ closedBall (0:ℂ) r, ‖F z‖ < ε := by
  classical
  let μ := fun z => if z ∈ S then 1 else 0
  have t : divisorData univ μ := fun z hz => (s z hz).mono fun x hx => by simp [μ,hx]
  obtain ⟨a,_,_,_,D⟩ := p201_l03 t
  let G := canonical a id (μ 0)
  have n : G p ≠ 0 := by rw [Ne,D.zero isOpen_univ trivial]; simp [μ,v]
  let H := fun z => (c/G p)*G z
  have d : Differentiable ℂ H := fun z => (D.1 z trivial).const_mul _
  obtain ⟨M,j⟩ := ((isCompact_closedBall 0 r).image d.continuous).isBounded.exists_norm_le
  have y := q.trans_lt b
  have l : Tendsto (fun N : ℕ => M * (r/‖p‖)^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg q y.le)
      ((div_lt_one y).mpr b)).const_mul M
  obtain ⟨N,w⟩ := (l.eventually (gt_mem_nhds e)).exists
  refine ⟨fun z => H z * (z/p)^N,d.mul ((differentiable_id.div_const _).pow _),
    by simp [H,div_self (norm_pos_iff.mp y),n],fun z hz => ?_,fun z hz => ?_⟩
  · have B : G z = 0 := (D.zero isOpen_univ trivial).mpr (by simp [μ,hz])
    simp [H,B]
  rw [norm_mul,norm_pow,norm_div]
  have m := j _ (mem_image_of_mem H hz)
  exact lt_of_le_of_lt (mul_le_mul m (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by simpa [mem_closedBall] using hz) y.le) N)
    (by positivity) ((norm_nonneg _).trans m)) w
abbrev SmallDiscSelector := @p202_l56

theorem exercise_8_2_5 {a : ℕ → ℂ} (j : Function.Injective a) (s : sparse univ (range a))
    (c : ℕ → ℂ) : ∃ f, Differentiable ℂ f ∧ ∀ i, f (a i) = c i := by
  classical
  have E (i) : ∃ F, Differentiable ℂ F ∧ F (a i) = c i ∧
      (∀ n, n ≠ i → F (a n) = 0) ∧ (a i ≠ 0 →
      ∀ z ∈ closedBall (0:ℂ) (‖a i‖/2), ‖F z‖ ≤ (1/2 : ℝ)^(i+1)) := by
    let S := range a \ {a i}
    have h : sparse univ S := fun z hz => (s z hz).mono fun _ b k => b k.1
    have m n (l : n ≠ i) : a n ∈ S := ⟨mem_range_self n,fun h => l (j h)⟩
    by_cases t : a i = 0
    · let μ := fun z => if z ∈ S then 1 else 0
      have u : divisorData univ μ := fun z hz => (h z hz).mono fun x hx => by simp [μ,hx]
      obtain ⟨b,_,_,_,d⟩ := p201_l03 u
      let G := canonical b id (μ 0)
      have v : G (a i) ≠ 0 := by rw [Ne,d.zero isOpen_univ trivial]; simp [μ,S]
      refine ⟨fun z => c i/G (a i)*G z,fun z => (d.1 z trivial).const_mul _,
        div_mul_cancel₀ _ v,fun n l => ?_,fun w => (w t).elim⟩
      have : G (a n) = 0 := (d.zero isOpen_univ trivial).mpr (by simp [μ,m n l])
      simp only [this,mul_zero]
    obtain ⟨F,D,w,k,b⟩ := p202_l56 h (p := a i) (c := c i) (ε := (1/2 : ℝ)^(i+1))
      (by simp [S]) (div_nonneg (norm_nonneg _) zero_le_two) (half_lt_self (norm_pos_iff.mpr t)) (by positivity)
    exact ⟨F,D,w,fun n l => k _ (m n l),fun _ z hz => (b z hz).le⟩
  choose F D v b t using E
  let f := fun z => ∑' i, F i z
  have L : CompactLimit (fun n z => ∑ i ∈ Finset.range n, F i z) f univ := by
    intro K _ k
    obtain ⟨r,p,q⟩ := k.isBounded.subset_ball_lt 0 0
    have M := finiteCompact s (subset_univ _) (isCompact_closedBall 0 (2*r))
    apply p044_l47
    apply tailMajorant halfSeries
    filter_upwards [eventuallyOutside (M.preimage j.injOn)] with i hi
    have w : 2*r < ‖a i‖ := lt_of_not_ge fun l =>
      hi ⟨by simpa [mem_closedBall] using l,mem_range_self i⟩
    intro z hz
    apply t i (norm_pos_iff.mp (by linarith)) z
    have u : ‖z‖ < r := by simpa using mem_ball.mp (q hz)
    rw [mem_closedBall,dist_zero_right]; linarith
  have A := (theorem_3_4_5 isOpen_univ L fun n =>
    (Differentiable.fun_sum fun i _ => D i).differentiableOn).1
  exact ⟨f,differentiableOn_univ.mp A,fun i =>
    (tsum_eq_single i (fun n l => b n i l.symm)).trans (v i)⟩
abbrev EntireInterpolation := @exercise_8_2_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
