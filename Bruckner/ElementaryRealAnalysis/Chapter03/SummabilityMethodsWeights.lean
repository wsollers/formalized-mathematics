import Bruckner.ElementaryRealAnalysis.Chapter03.SummabilityMethodsAbel

/-! The error estimate on PDF 217 also works with the weights for Exercise 3.9.5. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology
noncomputable section

namespace SummationMethods

theorem weightedEstimate {s w : ℕ → ℝ} {F A δ : ℝ} (N : ℕ)
    (h0 : ∀ i, 0 ≤ w i) (hw : HasSum w 1) (hs : HasSum (fun i => s i * w i) F)
    (hd : 0 ≤ δ) (ht : ∀ i > N, |s i - A| < δ) :
    |F - A| ≤ (∑ i ∈ range (N + 1), |s i - A| * w i) + δ := by
  have hl := (hs.sub (hw.mul_left A)).tendsto_sum_nat
  simp only [mul_one, ← sub_mul] at hl
  refine le_of_tendsto (hl.abs.comp (tendsto_add_atTop_nat (N + 1)))
    (Eventually.of_forall fun m => ?_)
  have hmass : (∑ i ∈ range m, w (N + 1 + i)) ≤ 1 := by
    have hu := hw.summable.sum_le_tsum (range (N + 1 + m)) (fun i _ => h0 i)
    rw [hw.tsum_eq, sum_range_add] at hu
    exact (le_add_of_nonneg_left (sum_nonneg fun i _ => h0 i)).trans hu
  simp only [Function.comp_apply]
  rw [Nat.add_comm m (N + 1), sum_range_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (h0 i)])
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range m, δ * w (N + 1 + i) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (h0 _)]
        exact mul_le_mul_of_nonneg_right (ht _ (by omega)).le (h0 _)
      _ ≤ δ := by rw [← mul_sum]; exact mul_le_of_le_one_right hd hmass

theorem weightedLimit {s : ℕ → ℝ} {w : ℝ → ℕ → ℝ} {F : ℝ → ℝ} {A : ℝ}
    (hs : Tendsto s atTop (𝓝 A))
    (hz : ∀ i, Tendsto (fun x => w x i) (𝓝[<] 1) (𝓝 0))
    (h : ∀ x ∈ Set.Ico (0 : ℝ) 1, (∀ i, 0 ≤ w x i) ∧ HasSum (w x) 1 ∧
      HasSum (fun i => s i * w x i) (F x)) :
    Tendsto F (𝓝[<] 1) (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := half_pos hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hs (ε / 2) he)
  have hhead : Tendsto (fun x => ∑ i ∈ range (N + 1), |s i - A| * w x i)
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero, sum_const_zero] using
      tendsto_finsetSum (range (N + 1)) (fun i _ => (hz i).const_mul |s i - A|)
  filter_upwards [eventuallyInterior, hhead.eventually (gt_mem_nhds he)] with x hx hsmall
  obtain ⟨h0, hw, hF⟩ := h x hx
  have ht (i : ℕ) (hi : i > N) : |s i - A| < ε / 2 := by
    simpa only [Real.dist_eq] using hN i hi.le
  rw [Real.dist_eq]
  exact (weightedEstimate N h0 hw hF he.le ht).trans_lt
    ((add_lt_add_of_lt_of_le hsmall le_rfl).trans_eq (add_halves ε))

end SummationMethods

open SummationMethods

theorem p217_l05 {a : ℕ → ℝ} {A ε x : ℝ} {N : ℕ} (ha : OrderedSum a A)
    (hε : 0 < ε) (hN : ∀ k > N, |InclusivePrefix a k - A| < ε / 2)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |AbelTransform a x - A| ≤
      (1 - x) * (∑ k ∈ range (N + 1), |InclusivePrefix a k - A| * x ^ k) + ε / 2 := by
  have hn := sub_pos.mpr hx.2
  let w (k : ℕ) := (1 - x) * x ^ k
  have h0 (k : ℕ) : 0 ≤ w k := mul_nonneg hn.le (pow_nonneg hx.1 k)
  have hw : HasSum w 1 := by
    simpa only [w, mul_inv_cancel₀ hn.ne'] using
      (hasSum_geometric_of_lt_one hx.1 hx.2).mul_left (1 - x)
  have hs : HasSum (fun k => InclusivePrefix a k * w k) (AbelTransform a x) := by
    have h := (p216_l20 ha hx).mul_left (1 - x)
    rw [mul_div_cancel₀ _ hn.ne'] at h
    exact h.congr_fun fun k => by unfold w; ring
  refine (weightedEstimate N h0 hw hs (half_pos hε).le hN).trans ?_
  rw [mul_sum]
  refine add_le_add (sum_le_sum fun k _ => ?_) le_rfl
  unfold w
  exact le_of_eq (by ring)

abbrev AbelErrorBoundByFiniteHead := @p217_l05

theorem p217_l11 (s : ℕ → ℝ) (N : ℕ) :
    Tendsto (fun x : ℝ => (1 - x) * ∑ k ∈ range (N + 1), s k * x ^ k)
      (𝓝[<] 1) (𝓝 0) := by
  have hs := tendsto_finsetSum (range (N + 1)) (fun k _ => (fromLeft.pow k).const_mul (s k))
  have h : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub fromLeft
  simpa only [sub_self, zero_mul] using h.mul hs

abbrev VanishingFiniteAbelHead := p217_l11

namespace SummationMethods

theorem linearGeometric {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) (1 / (1 - x) ^ 2) := by
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hx

theorem dropPrefix {a : ℕ → ℝ} {x L : ℝ}
    (hs : HasSum (fun n => InclusivePrefix a n * x ^ n) L) :
    HasSum (fun n => a n * x ^ n) ((1 - x) * L) := by
  let v (n : ℕ) := (∑ i ∈ range n, a i) * x ^ n
  have ht : HasSum (fun n => v (n + 1)) (L * x) := by
    apply (hs.mul_right x).congr_fun
    intro n
    unfold v InclusivePrefix p211_l28
    rw [pow_succ, mul_assoc]
  have hv : HasSum v (L * x) := by
    have h := (hasSum_nat_add_iff (f := v) 1).mp ht
    simpa only [sum_range_one, show v 0 = 0 by simp [v], add_zero] using h
  rw [show (1 - x) * L = L - L * x by ring]
  apply (hs.sub hv).congr_fun
  intro n
  unfold v InclusivePrefix p211_l28
  rw [sum_range_succ, add_mul, add_sub_cancel_left]

theorem cesaroToAbel {a : ℕ → ℝ} {A : ℝ} (ha : CesaroSum a A) : AbelSum a A := by
  change Tendsto (CesaroMean a) atTop (𝓝 A) at ha
  obtain ⟨C, hC⟩ := ha.norm.bddAbove_range
  let w (x : ℝ) (n : ℕ) := (1 - x) ^ 2 * ((↑n + 1) * x ^ n)
  let t := InclusivePrefix (InclusivePrefix a)
  have ht (n : ℕ) : t n = CesaroMean a n * (↑n + 1) := by
    change t n = t n / (↑n + 1) * (↑n + 1)
    rw [div_mul_cancel₀ _ (by positivity)]
  have hseries (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
      Summable (fun n => t n * x ^ n) := by
    refine Summable.of_norm_bounded ((realNorms (linearGeometric (normInterior hx)).summable).mul_left C)
      (fun n => ?_)
    rw [ht, mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self n)) (norm_nonneg _)
  have hprod (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
      HasSum (fun n => a n * x ^ n) ((1 - x) * ((1 - x) * AbelTransform t x)) :=
    dropPrefix (a := a) (dropPrefix (a := InclusivePrefix a) (hseries x hx).hasSum)
  refine ⟨fun x hx => (hprod x hx).summable, weightedLimit (w := w) ha ?_ ?_⟩
  · intro i
    have h : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub fromLeft
    simpa only [w, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (h.pow 2).mul ((fromLeft.pow i).const_mul ((i : ℝ) + 1))
  · intro x hx
    have hx0 := hx.1
    have hn := (sub_pos.mpr hx.2).ne'
    refine ⟨fun i => by unfold w; positivity, ?_, ?_⟩
    · have h := (linearGeometric (normInterior hx)).mul_left ((1 - x) ^ 2)
      rw [mul_one_div, div_self (pow_ne_zero 2 hn)] at h
      exact h
    · change HasSum _ (∑' n, a n * x ^ n)
      rw [(hprod x hx).tsum_eq, ← mul_assoc (1 - x) (1 - x), ← sq (1 - x)]
      apply ((hseries x hx).hasSum.mul_left ((1 - x) ^ 2)).congr_fun
      intro n
      rw [ht]
      unfold w
      ring

end SummationMethods

end
end Bruckner.ElementaryRealAnalysis.Chapter03
