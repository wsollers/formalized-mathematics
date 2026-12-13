import Bruckner.ElementaryRealAnalysis.Chapter10.Fourier
import Bruckner.ElementaryRealAnalysis.Chapter10.Fejer
import Bruckner.ElementaryRealAnalysis.Chapter10.Weierstrass
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-! §10.8, Exercise 16 and Note 261. Oddness removes the cosine terms,
but does not itself identify the endpoints of the period. Multiplication
by `sin t` makes the endpoint values agree before applying Fejér's theorem. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set Real Chapter08 MeasureTheory
open scoped Topology

private theorem oddRescaling {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc (-π) π) ∧
      (∀ t ∈ Icc 0 π, G t = f (t / π)) ∧ Function.Odd G := by
  let G (t : ℝ) := if 0 ≤ t then f (t / π) else -f (-t / π)
  have hp (t : ℝ) (ht : 0 ≤ t) : G t = f (t / π) := if_pos ht
  have hn (t : ℝ) (ht : t ≤ 0) : G t = -f (-t / π) := by
    rcases lt_or_eq_of_le ht with h | rfl
    · exact if_neg h.not_ge
    · simp [G, h0]
  have ho : Function.Odd G := by
    intro t
    rcases le_total 0 t with h | h
    · rw [hn (-t) (neg_nonpos.mpr h), neg_neg, hp t h]
    · rw [hp (-t) (neg_nonneg.mpr h), hn t h, neg_neg]
  have hc : ContinuousOn (fun t => f (t / π)) (Icc 0 π) :=
    hf.comp' (continuousOn_id.div_const π) fun _ ht =>
      ⟨div_nonneg ht.1 pi_pos.le, (div_le_one pi_pos).mpr ht.2⟩
  have hr : ContinuousOn G (Icc 0 π) := hc.congr (fun t ht => hp t ht.1)
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-π) 0) (Icc 0 π) := by
    intro t ht
    exact ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩
  have hl : ContinuousOn G (Icc (-π) 0) := by
    apply (hr.comp' continuousOn_id.neg hm).neg.congr
    intro t _
    change G t = -G (-t)
    rw [ho t, neg_neg]
  refine ⟨G, ?_, fun t ht => hp t ht.1, ho⟩
  rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr pi_pos.le) pi_pos.le]
  exact hl.union_of_isClosed hr isClosed_Icc isClosed_Icc

private theorem oddCosineCoefficient {G : ℝ → ℝ} (ho : Function.Odd G) (n : ℕ) :
    CosineCoeff G n = 0 := by
  let u (t : ℝ) := G t * cos (n * t)
  have hu : (fun t => u (-t)) = fun t => -u t := by
    funext t
    simp only [u, ho t, mul_neg, cos_neg, neg_mul]
  have hi := intervalIntegral.integral_comp_neg (a := -π) (b := π) u
  rw [hu, intervalIntegral.integral_neg, neg_neg] at hi
  have hz : (∫ t in -π..π, u t) = 0 := by linarith
  change (1 / π) * (∫ t in -π..π, u t) = 0
  rw [hz, mul_zero]

private theorem rescaledSineMoment {f G : ℝ → ℝ}
    (hc : ContinuousOn G (Icc (-π) π)) (hr : ∀ t ∈ Icc 0 π, G t = f (t / π))
    (ho : Function.Odd G)
    (hm : ∀ n : ℕ, 0 < n → (∫ x in (0 : ℝ)..1, f x * sin (π * n * x)) = 0)
    (n : ℕ) : (∫ t in -π..π, G t * sin (n * t)) = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  let u (t : ℝ) := G t * sin (n * t)
  let v (x : ℝ) := f x * sin (π * n * x)
  have hhalf : (∫ t in (0 : ℝ)..π, u t) = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..π, v (t / π) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le pi_pos.le]
        intro t ht
        have he : π * n * (t / π) = n * t := by
          rw [mul_comm π, mul_assoc, mul_div_cancel₀ _ pi_ne_zero]
        simp only [u, v, hr t ht, he]
      _ = 0 := by
        rw [intervalIntegral.integral_comp_div v pi_ne_zero, zero_div, div_self pi_ne_zero]
        have hv : (∫ x in (0 : ℝ)..1, v x) = 0 := hm n (Nat.pos_of_ne_zero hn)
        rw [hv, smul_zero]
  have hu : (fun t => u (-t)) = u := by
    funext t
    change G (-t) * sin (n * -t) = G t * sin (n * t)
    rw [ho t, mul_neg, sin_neg, neg_mul_neg]
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := π) u
  rw [hu, neg_zero, hhalf] at hneg
  have hs : Continuous (fun t : ℝ => (n : ℝ) * t) := continuous_const.mul continuous_id
  have hc' : ContinuousOn u (Icc (-π) π) := hc.mul (Real.continuous_sin.comp hs).continuousOn
  have hl : IntervalIntegrable u volume (-π) 0 :=
    (hc'.mono (Icc_subset_Icc le_rfl pi_pos.le)).intervalIntegrable_of_Icc
      (neg_nonpos.mpr pi_pos.le)
  have hi : IntervalIntegrable u volume 0 π :=
    (hc'.mono (Icc_subset_Icc (neg_nonpos.mpr pi_pos.le) le_rfl)).intervalIntegrable_of_Icc
      pi_pos.le
  change (∫ t in -π..π, u t) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hi, ← hneg, hhalf, add_zero]

private theorem weightedCosineCoefficient {G : ℝ → ℝ}
    (hc : ContinuousOn G (Icc (-π) π))
    (hs : ∀ n : ℕ, (∫ t in -π..π, G t * sin (n * t)) = 0) (j : ℕ) :
    CosineCoeff (fun t => G t * sin t) j = 0 := by
  have hi (n : ℕ) : IntervalIntegrable (fun t => G t * sin (n * t)) volume (-π) π := by
    have h : Continuous (fun t : ℝ => (n : ℝ) * t) := continuous_const.mul continuous_id
    exact (hc.mul (Real.continuous_sin.comp h).continuousOn).intervalIntegrable_of_Icc (neg_lt_self pi_pos).le
  change (1 / π) * (∫ t in -π..π, G t * sin t * cos (j * t)) = 0
  apply mul_eq_zero_of_right
  cases j with
  | zero => simpa using hs 1
  | succ n =>
    calc
      _ = ∫ t in -π..π, (G t * sin ((n.succ.succ : ℝ) * t) -
            G t * sin ((n : ℝ) * t)) / 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        have h₁ : ((n.succ.succ : ℝ) * t - (n : ℝ) * t) / 2 = t := by
          simp only [Nat.cast_succ]; ring
        have h₂ : ((n.succ.succ : ℝ) * t + (n : ℝ) * t) / 2 = (n.succ : ℝ) * t := by
          simp only [Nat.cast_succ]; ring
        dsimp only
        rw [← mul_sub, sin_sub_sin, h₁, h₂]
        ring
      _ = 0 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hi n.succ.succ) (hi n),
          hs, hs, sub_zero, zero_div]

private theorem fejerZeroOfCoefficients {H : ℝ → ℝ}
    (hc : ContinuousOn H (Icc (-π) π)) (he : H (-π) = H π)
    (ha : ∀ n, CosineCoeff H n = 0) (hb : ∀ n, SineCoeff H n = 0) :
    EqOn H (fun _ => 0) (Icc (-π) π) := by
  intro t ht
  have hp (n : ℕ) : FourierPartial H n t = 0 := by
    simp [FourierPartial, definition_10_35, TrigPartial, p652_l07, ha, hb]
  have hz (n : ℕ) : FejerMean H n t = 0 := by
    change (∑ k ∈ Finset.range (n + 1), FourierPartial H k t) / ((n : ℝ) + 1) = 0
    simp [hp]
  have htend : Tendsto (fun n => FejerMean H n t) atTop (𝓝 0) := by
    simp only [hz]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ((theorem_10_36 hc he).tendsto_at ht) htend

theorem note_261 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0)
    (hm : ∀ n : ℕ, 0 < n → (∫ x in (0 : ℝ)..1, f x * sin (π * n * x)) = 0) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc (-π) π) ∧
      (∀ t ∈ Icc 0 π, G t = f (t / π)) ∧ Function.Odd G ∧
      (∀ n, CosineCoeff G n = 0) ∧ (∀ n, SineCoeff G n = 0) ∧
      G (-π) = G π ∧ EqOn f (fun _ => 0) (Icc 0 1) := by
  obtain ⟨G, hc, hr, ho⟩ := oddRescaling hf h0
  have hs := rescaledSineMoment hc hr ho hm
  have hb (n : ℕ) : SineCoeff G n = 0 := by
    rw [SineCoeff, p652_l26, hs, mul_zero]
  -- The unweighted endpoint condition would already require f(1) = 0.
  let H (t : ℝ) := G t * sin t
  have hH : ContinuousOn H (Icc (-π) π) := hc.mul continuous_sin.continuousOn
  have he : H (-π) = H π := by simp [H]
  have hev : Function.Even H := by
    intro t
    simp only [H, ho t, sin_neg, neg_mul_neg]
  have hz : EqOn H (fun _ => 0) (Icc (-π) π) :=
    fejerZeroOfCoefficients hH he (weightedCosineCoefficient hc hs) (p661_l04 hev)
  have hinner : EqOn G (fun _ => 0) (Ioo 0 π) := by
    intro t ht
    have ht' : t ∈ Icc (-π) π := ⟨(neg_nonpos.mpr pi_pos.le).trans ht.1.le, ht.2.le⟩
    exact (mul_eq_zero_iff_right (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne').mp (hz ht')
  have hclosed : EqOn G (fun _ => 0) (Icc 0 π) :=
    hinner.of_subset_closure (hc.mono (Icc_subset_Icc (neg_nonpos.mpr pi_pos.le) le_rfl))
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo pi_pos.ne).ge
  refine ⟨G, hc, hr, ho, oddCosineCoefficient ho, hb, ?_, ?_⟩
  · have hπ : G π = 0 := hclosed (right_mem_Icc.mpr pi_pos.le)
    rw [ho π, hπ, neg_zero]
  · intro x hx
    have ht : π * x ∈ Icc 0 π :=
      ⟨mul_nonneg pi_pos.le hx.1, mul_le_of_le_one_right pi_pos.le hx.2⟩
    have h : G (π * x) = 0 := hclosed ht
    rw [hr _ ht, mul_div_cancel_left₀ _ pi_ne_zero] at h
    exact h

abbrev OddRescalingAndWeightedFejerRecoverZeroFromSineMoments := @note_261

theorem exercise_10_8_16 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0)
    (hm : ∀ n : ℕ, 0 < n →
      HasRiemannIntegral (fun x => f x * sin (π * n * x)) 0 1 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  obtain ⟨_, _, _, _, _, _, _, hz⟩ := note_261 hf h0
    (fun n hn => (theorem_8_17_value (hm n hn)).2.symm)
  exact fun _ hx => hz hx

abbrev VanishingSineMomentsDetermineTheZeroFunction := @exercise_10_8_16

end Bruckner.ElementaryRealAnalysis.Chapter10
