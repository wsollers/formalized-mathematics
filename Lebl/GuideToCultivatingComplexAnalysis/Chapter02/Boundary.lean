import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Radius
import Mathlib.Analysis.PSeries

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric FormalMultilinearSeries
open scoped Topology ENNReal NNReal

variable {a b c : ℕ → ℂ} {z p w : ℂ} {R : ℝ≥0∞}

def p044_l04 {α : Type*} (F : ℕ → α → ℂ) (K : Set α) :=
  (∀ x ∈ K, Summable fun n => ‖F n x‖) ∧
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, ‖F n x‖)
      (fun x => ∑' n, ‖F n x‖) atTop K
abbrev UniformAbsolute {α : Type*} := @p044_l04 α

theorem exercise_2_3_8 {α : Type*} (F : ℕ → α → ℂ) (K : Set α) {M : ℕ → ℝ}
    (h : Summable M) (e : ∀ n x, x ∈ K → ‖F n x‖ ≤ M n) : p044_l04 F K :=
  ⟨fun x hx => .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => e n _ hx) h,
    tendstoUniformlyOn_tsum_nat h (fun n x hx => by simpa using e n x hx)⟩
abbrev WeierstrassTest := @exercise_2_3_8

theorem p044_l07 (h : Absolute a) (N : ℕ) :
    ‖(∑' n, a n) - ∑ n ∈ Finset.range N, a n‖ ≤
      (∑' n, ‖a n‖) - ∑ n ∈ Finset.range N, ‖a n‖ := by
  rw [← h.of_norm.sum_add_tsum_nat_add N,← h.sum_add_tsum_nat_add N,
    add_sub_cancel_left,add_sub_cancel_left]
  exact norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr h)
abbrev AbsoluteTailDominates := @p044_l07

theorem p044_l47 {α : Type*} {F : ℕ → α → ℂ} {K : Set α} (h : p044_l04 F K) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, F n x)
      (fun x => ∑' n, F n x) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.2 ε he] with n hn
  intro x hx
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (p044_l07 (a := fun i => F i x) (h.1 x hx) n)
  simpa [Real.dist_eq] using (abs_lt.mp (show
    |(∑' i, ‖F i x‖) - ∑ i ∈ Finset.range n, ‖F i x‖| < ε by
      simpa [Real.dist_eq] using hn x hx)).2
abbrev UniformAbsoluteImpliesUniform := @p044_l47

theorem p044_l57 {r : ℝ≥0} (h : (r:ℝ≥0∞) < Radius c)
    (hz : z ∈ closedBall p r) (N : ℕ) :
    |(∑' n, ‖Term c p z n‖) - ∑ n ∈ Finset.range N, ‖Term c p z n‖| ≤
      ∑' j, ‖c (j+N)‖ * (r:ℝ)^(j+N) := by
  have s : Summable (fun n => ‖c n‖*(r:ℝ)^n) := by
    simpa [ofScalars_norm] using (ofScalars ℂ c).summable_norm_mul_pow (r := r) h
  have b (n : ℕ) : ‖Term c p z n‖ ≤ ‖c n‖ * (r:ℝ)^n := by
    rw [mem_closedBall,dist_eq_norm] at hz
    rw [Term,p041_l06,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)
  have k := Summable.of_nonneg_of_le (fun n => norm_nonneg _) b s
  rw [← k.sum_add_tsum_nat_add N,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact ((summable_nat_add_iff N).mpr k).tsum_le_tsum
    (fun j => b (j+N)) ((summable_nat_add_iff N).mpr s)
abbrev DiscTailMajorant := @p044_l57

lemma uniformBall (c : ℕ → ℂ) (p : ℂ) (r : ℝ≥0)
    (h : Summable fun n => ‖c n‖*(r:ℝ)^n) :
    p044_l04 (fun n z => Term c p z n) (closedBall p r) := by
  apply exercise_2_3_8 _ _ h
  intro n z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  rw [Term,p041_l06,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)

theorem p044_l84 {K : Set ℂ} (h : IsCompact K) (e : K ⊆ Disk p R) (r : 0 < R) :
    ∃ s : ℝ≥0, 0 < s ∧ (s:ℝ≥0∞) < R ∧ K ⊆ ball p s := by
  rcases K.eq_empty_or_nonempty with u|u
  · obtain ⟨s,a,b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp r
    exact ⟨s,ENNReal.coe_pos.mp a,b,by simp [u]⟩
  obtain ⟨w,hw,t⟩ := h.exists_isMaxOn u (show ContinuousOn (fun x => ‖x-p‖) K by fun_prop)
  obtain ⟨s,a,b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (show ‖w-p‖ₑ < R from e hw)
  have d : ‖w-p‖₊ < s := ENNReal.coe_lt_coe.mp a
  refine ⟨s,lt_of_le_of_lt bot_le d,b,fun x hx => ?_⟩
  rw [mem_ball,dist_eq_norm]
  exact (t hx).trans_lt (show ‖w-p‖ < (s:ℝ) from d)
abbrev CompactDiscBound := @p044_l84

theorem proposition_2_3_4 (c : ℕ → ℂ) (p : ℂ) (r : 0 < Radius c) :
    (∀ s : ℝ≥0, (s:ℝ≥0∞) < Radius c →
      p044_l04 (fun n z => Term c p z n) (closedBall p s)) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ Disk p (Radius c) →
      p044_l04 (fun n z => Term c p z n) K) := by
  have H (s : ℝ≥0) (h : (s:ℝ≥0∞) < Radius c) :=
    uniformBall c p s (by simpa [ofScalars_norm] using (ofScalars ℂ c).summable_norm_mul_pow h)
  refine ⟨H,fun K k e => ?_⟩
  obtain ⟨s,_,a,t⟩ := p044_l84 k e r
  have b := t.trans ball_subset_closedBall
  exact ⟨fun x hx => (H s a).1 x (b hx),(H s a).2.mono b⟩
abbrev CompactUniformAbsolute := proposition_2_3_4

lemma radiusBound {r : ℝ≥0} (h : ¬Tendsto (fun n => ‖c n‖ * (r:ℝ)^n) atTop (𝓝 0)) :
    Radius c ≤ r := by
  by_contra! k
  apply h
  simpa [ofScalars_norm] using ((ofScalars ℂ c).summable_norm_mul_pow (r := r) k).tendsto_atTop_zero

lemma radiusByTests (h : ∀ r : ℝ≥0, (r:ℝ≥0∞) < R →
    Tendsto (fun n => ‖c n‖*(r:ℝ)^n) atTop (𝓝 0)) : R ≤ Radius c := by
  by_contra! e
  obtain ⟨r,a,b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp e
  apply a.not_ge
  apply (ofScalars ℂ c).le_radius_of_tendsto (r := r) (l := 0)
  simpa [ofScalars_norm] using h r b

theorem p043_l17 :
    Radius (fun _ => 1) = 1 ∧ Radius (fun n => (n:ℂ)) = 1 ∧
    (∀ n : ℕ, ‖(1:ℂ)‖ * (1:ℝ)^n ≤ 1) ∧ (∀ M : ℝ, ∃ n : ℕ, M < ‖(n:ℂ)‖) ∧
    ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ M : ℝ, ∀ n : ℕ, n*r^n ≤ M := by
  have t (r : ℝ) (a : 0 ≤ r) (b : r < 1) :
      Tendsto (fun n : ℕ => (n:ℝ)*r^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 a b
  refine ⟨le_antisymm ?_ (radiusByTests ?_),le_antisymm ?_ (radiusByTests ?_),
    by simp,fun M => ?_,fun r a b => ?_⟩
  · rw [← ENNReal.coe_one]; apply radiusBound; simp
  · intro r hr; simpa using tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (show (r:ℝ) < 1 by exact_mod_cast hr)
  · rw [← ENNReal.coe_one]; apply radiusBound; intro h
    have e : Tendsto (fun n : ℕ => (n:ℝ)) atTop (𝓝 0) := by simpa using h
    exact not_tendsto_atTop_of_tendsto_nhds e tendsto_natCast_atTop_atTop
  · intro r hr; simpa using t r r.coe_nonneg (by exact_mod_cast hr)
  · obtain ⟨n,hn⟩ := exists_nat_gt M; exact ⟨n,by simpa using hn⟩
  · obtain ⟨M,hM⟩ := (t r a b).bddAbove_range
    exact ⟨M,fun n => hM (mem_range_self n)⟩
abbrev EndpointCoefficientContrast := p043_l17

def inverseSquares (n : ℕ) : ℂ := 1/(n:ℂ)^2

theorem exercise_2_3_5 :
    Radius inverseSquares = 1 ∧ (∀ z : ℂ, ‖z‖ = 1 → Absolute (Term inverseSquares 0 z)) ∧
    p044_l04 (fun n z => Term inverseSquares 0 z n) (closedBall 0 1) ∧
    TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, Term inverseSquares 0 z n)
      (fun z => ∑' n, Term inverseSquares 0 z n) atTop (closedBall 0 1) := by
  have h : Summable fun n => ‖inverseSquares n‖ * ((1:ℝ≥0):ℝ)^n := by
    simpa [inverseSquares,norm_div,norm_pow] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  have u := uniformBall inverseSquares 0 1 h
  refine ⟨le_antisymm ?_ ?_,fun z hz => u.1 z (by simp [hz]),u,p044_l47 u⟩
  · by_contra! k
    obtain ⟨r,a,b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp k
    have e : Tendsto (fun n => ‖inverseSquares n‖ * (r:ℝ)^n) atTop (𝓝 0) := by
      simpa [ofScalars_norm] using ((ofScalars ℂ inverseSquares).summable_norm_mul_pow b).tendsto_atTop_zero
    have hr : 1 < (r:ℝ) := by exact_mod_cast a
    have v := (tendsto_pow_const_div_const_pow_of_one_lt 2 hr).mul e
    rw [zero_mul] at v
    have bad : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
      apply v.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [inverseSquares,norm_div,norm_pow]; field_simp
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds bad)
  · rw [← ENNReal.coe_one]
    apply (ofScalars ℂ inverseSquares).le_radius_of_summable
    simpa [ofScalars_norm] using h
abbrev AbsoluteUnitBoundary := exercise_2_3_5

-- The printed index starts at one, so the sparse exponent never uses 0^0.
def jump (n : ℕ) := (n+1)^(n+1)

open scoped Classical in
def sparseCoeff (k : ℕ) : ℂ := if k ∈ range jump then k else 0

theorem exercise_2_3_6 (z : ℂ) :
    Radius sparseCoeff = 1 ∧
    ((∃ w, OrderedSum (fun n => (jump n:ℂ)*z^(jump n)) w) ↔ ‖z‖ < 1) ∧
    (z ≠ 0 → ¬∃ w, OrderedSum (fun n => (jump n:ℂ)*z^(n+1)) w) := by
  have jp (n) : 1 ≤ jump n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero n))
  have m : StrictMono jump := strictMono_nat_of_lt_succ (fun n => by
    unfold jump
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ _) _)
      (pow_lt_pow_right₀ (by omega) (Nat.lt_succ_self _)))
  have b (n) : 1 ≤ (jump n:ℝ) := by exact_mod_cast jp n
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · rw [← ENNReal.coe_one]
    apply radiusBound
    intro e
    obtain ⟨n,h⟩ := ((e.comp m.tendsto_atTop).eventually (gt_mem_nhds zero_lt_one)).exists
    exact (b n).not_gt (by simpa [Function.comp_def,sparseCoeff] using h)
  · apply radiusByTests
    intro r hr
    have d := tendsto_pow_const_mul_const_pow_of_lt_one 1 r.coe_nonneg
      (by exact_mod_cast hr)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) d
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold sparseCoeff
    split <;> simp
  constructor
  · constructor
    · rintro ⟨w,h⟩
      by_contra! e
      have l := (termsZero h).norm; rw [norm_zero] at l
      obtain ⟨n,k⟩ := (l.eventually (gt_mem_nhds zero_lt_one)).exists
      exact (one_le_mul_of_one_le_of_one_le (b n) (one_le_pow₀ e (n := jump n))).not_gt
        (by simpa [norm_mul,norm_pow] using k)
    · intro h
      have s : Summable (fun n : ℕ => (n:ℂ)*z^n) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1 h
      exact ⟨_,(s.comp_injective m.injective).hasSum.tendsto_sum_nat⟩
  · rintro hz ⟨w,h⟩
    have l := (termsZero h).norm; rw [norm_zero] at l
    have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      by simpa [Function.comp_def] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    obtain ⟨n,k,hk⟩ := ((l.eventually (gt_mem_nhds zero_lt_one)).and
      (t.eventually (eventually_ge_atTop ‖z‖⁻¹))).exists
    have e := one_le_pow₀ ((inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hz)).mp hk) (n := n+1)
    apply e.not_gt
    have e' : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
      simpa using (Complex.norm_natCast (n+1))
    simpa [jump,mul_pow,norm_mul,norm_pow,mul_comm,e'] using k
abbrev LacunaryVersusDense := exercise_2_3_6

theorem exercise_2_3_7 (h : OrderedSum (Term c 0 1) w) (k : ¬Absolute (Term c 0 1)) :
    Radius c = 1 := by
  apply le_antisymm
  · by_contra! e; exact k (absoluteInside (by simpa using e))
  · simpa using radiusLower h
abbrev ConditionalBoundaryForcesRadius := @exercise_2_3_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
