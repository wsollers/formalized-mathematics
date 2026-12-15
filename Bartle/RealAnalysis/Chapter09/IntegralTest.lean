import Bartle.RealAnalysis.Chapter09.Tests
import Bartle.RealAnalysis.Chapter07.Classes
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Chapter07 Filter Topology MeasureTheory Set Real
variable {f : ℝ → ℝ} {s : ℝ} {n : ℕ}

-- 271:7-11 ImproperRiemannIntegral
def p271_l07 (f : ℝ → ℝ) (a s : ℝ) :=
  (∀ b > a, R f a b) ∧ Tendsto (J f a) atTop (𝓝 s)
abbrev Improper := p271_l07

section
variable (p : ∀ x ≥ 1, 0 < f x) (m : AntitoneOn f (Ici 1))
include p m
theorem improperBridge (hn : 1 ≤ n) :
    (∃ s, Improper f n s) ↔ IntegrableOn f (Ioi (n:ℝ)) := by
  have a : AntitoneOn f (Ici (n:ℝ)) := m.mono (Ici_subset_Ici.mpr (by exact_mod_cast hn))
  constructor
  · rintro ⟨s,_,t⟩
    apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto s (n:ℝ)
      (b := fun b : ℝ => b) _ tendsto_id
    · apply t.congr'
      filter_upwards [eventually_gt_atTop (n:ℝ)] with b hb
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb.le]
      intro x hx
      dsimp only; rw [Real.norm_eq_abs,abs_of_pos (p _ (le_trans (by exact_mod_cast hn) hx.1))]
    · intro b
      exact ((a.mono (show Icc (n:ℝ) b ⊆ Ici (n:ℝ) from fun _ hi => hi.1)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · intro h
    exact ⟨_,fun b e => theorem_7_2_7 e (.inr (a.mono Icc_subset_Ici_self)),
      intervalIntegral_tendsto_integral_Ioi n h tendsto_id⟩

-- 271:13-20 IntegralCriterion
theorem theorem_9_2_6 : ordered (sample f) ↔ ∃ s, Improper f 1 s := by
  have g : AntitoneOn f (Ici ((1:ℕ):ℝ)) := by simpa using m
  have q : ∀ t ∈ Ioi ((1:ℕ):ℝ), 0 ≤ f t := fun t ht => (p t (by simpa using (mem_Ioi.mp ht).le)).le
  rw [orderedNonneg (x := Chapter03.sample f) (fun n hn => (p n (by exact_mod_cast hn)).le)]
  have e := improperBridge p m (n := 1) le_rfl
  rw [Nat.cast_one] at e
  rw [e]
  constructor
  · intro h; simpa using g.integrableOn_Ioi_of_summable_comp_add ((summable_nat_add_iff 1).mpr h) q
  · intro h; exact g.summable_of_integrableOn_Ioi (by simpa using h) q

-- 271:26-55 IntegralRectangles
theorem p271_l26 (hn : 1 ≤ n) {k : ℕ} (hk : n ≤ k) :
    (∑ i ∈ Finset.Ico n k, f ↑(i+1)) ≤ J f n k ∧
    J f n k ≤ ∑ i ∈ Finset.Ico n k, f i := by
  have a : AntitoneOn f (Icc (n:ℝ) k) := m.mono (fun _ e =>
    le_trans (by exact_mod_cast hn : (1:ℝ) ≤ n) e.1)
  exact ⟨a.sum_le_integral_Ico hk,a.integral_le_sum_Ico hk⟩

theorem improperTail (h : sumsTo (sample f) s) (hn : 1 ≤ n) :
    Improper f n (∫ t in Ioi (n:ℝ), f t) := by
  have g := (orderedNonneg (x := sample f) (fun i hi => (p _ (by exact_mod_cast hi)).le)).mp ⟨_,h⟩
  have a := m.mono (Ici_subset_Ici.mpr (by exact_mod_cast hn : (1:ℝ) ≤ n))
  have i := a.integrableOn_Ioi_of_summable_comp_add ((summable_nat_add_iff n).mpr g)
    (fun t ht => (p _ (le_trans (by exact_mod_cast hn) ((mem_Ioi.mp ht).le))).le)
  exact ⟨fun b e => theorem_7_2_7 e (.inr (a.mono Icc_subset_Ici_self)),
    intervalIntegral_tendsto_integral_Ioi n i tendsto_id⟩

-- 271:20-25 IntegralTailSandwich
theorem theorem_9_2_6_remainder (h : sumsTo (sample f) s) (hn : 1 ≤ n) :
    ∃ L U, Improper f (↑(n+1 : ℕ)) L ∧ Improper f n U ∧
      L ≤ s-ps (sample f) n ∧ s-ps (sample f) n ≤ U := by
  have g := (orderedNonneg (x := sample f) (fun i hi => (p _ (by exact_mod_cast hi)).le)).mp ⟨_,h⟩
  have a (i : ℕ) (hi : n ≤ i) : AntitoneOn f (Ici (i:ℝ)) :=
    m.mono (Ici_subset_Ici.mpr (by exact_mod_cast hn.trans hi))
  have q (i : ℕ) (hi : n ≤ i) : ∀ t ∈ Ioi (i:ℝ), 0 ≤ f t :=
    fun t ht => (p _ (le_trans (by exact_mod_cast hn.trans hi) ((mem_Ioi.mp ht).le))).le
  have e : s-ps (sample f) n = ∑' i : ℕ, f ↑(i+n+1) := by
    have t := ((summable_nat_add_iff (n+1)).mpr g).hasSum.tendsto_sum_nat
    apply tendsto_nhds_unique (tailLimit h n)
    simpa only [Chapter03.sample,p103_l11,add_assoc,add_comm,add_left_comm] using t
  refine ⟨_,_,improperTail p m h (by omega),improperTail p m h hn,?_⟩
  rw [e]
  constructor
  · simpa only [add_assoc] using (a (n+1) (by omega)).integral_le_tsum_comp_add
      (n+1) g (q _ (by omega))
  · exact (a n le_rfl).tsum_comp_add_le_integral n
      ((improperBridge p m hn).mp ⟨_,improperTail p m h hn⟩) (q _ le_rfl)
end

-- 271:60-73 SquareTelescopingComparison
theorem example_9_2_7_a :
    Lim (fun n => |(1/(n:ℝ)^2)/(1/(n*(n+1)))|) 1 ∧ Absolute (fun n => 1/(n:ℝ)^2) := by
  refine ⟨?_,(p266_l03 fun n _ => by positivity).mpr example_3_7_6_c⟩
  have t := example_3_1_6_a.const_add 1
  rw [add_zero] at t
  apply t.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_of_nonneg (by positivity)]; field_simp <;> ring

-- 271:74-272:4 PowerRootLimit
theorem example_9_2_7_b (p : ℝ) : Lim (root (pTerm p)) 1 := by
  have h := example_3_1_11_d.rpow_const (p := -p) (Or.inl one_ne_zero)
  rw [one_rpow] at h
  apply h.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
  rw [root,pTerm,abs_of_nonneg (by positivity)]
  simp only [one_div]
  rw [← rpow_neg (by positivity),
    ← rpow_mul (by positivity),← rpow_mul (by positivity),mul_comm]

theorem pRatio (p : ℝ) (n : ℕ) (hn : 1 ≤ n) : ratio (pTerm p) n = (1+1/(n:ℝ))^(-p) := by
  unfold ratio pTerm; push_cast
  rw [abs_of_nonneg (by positivity),show (1:ℝ)+1/n = (n+1)/n by field_simp <;> ring,
    rpow_neg (by positivity),div_rpow (by positivity) (by positivity)]
  simp [div_eq_mul_inv,mul_comm]
-- 272:6-10 PowerRatioLimit
theorem example_9_2_7_c (p : ℝ) : Lim (ratio (pTerm p)) 1 := by
  have h := (example_3_1_6_a.const_add 1).rpow_const (p := -p) (Or.inl (by norm_num))
  simp only [add_zero,one_rpow] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun n e => (pRatio p n e).symm)

-- 270:14-15 RootBoundary
theorem p270_l14 : ∃ x y, Lim (root x) 1 ∧ Lim (root y) 1 ∧ Absolute x ∧ divergent y :=
  ⟨_,_,example_9_2_7_b 2,example_9_2_7_b 1,by rw [show pTerm 2 = fun n : ℕ => 1/(n:ℝ)^2 by funext n; norm_num [pTerm]]; exact example_9_2_7_a.2,
    by rw [show pTerm 1 = fun n : ℕ => 1/(n:ℝ) by funext n; simp [pTerm]]; exact example_3_7_6_b.2⟩
-- 270:87-88 RatioBoundary
theorem p270_l87 : ∃ x y, Lim (ratio x) 1 ∧ Lim (ratio y) 1 ∧ Absolute x ∧ divergent y :=
  ⟨_,_,example_9_2_7_c 2,example_9_2_7_c 1,by rw [show pTerm 2 = fun n : ℕ => 1/(n:ℝ)^2 by funext n; norm_num [pTerm]]; exact example_9_2_7_a.2,
    by rw [show pTerm 1 = fun n : ℕ => 1/(n:ℝ) by funext n; simp [pTerm]]; exact example_3_7_6_b.2⟩

-- 272:11-22 PowerIntegralTest
theorem example_9_2_7_d (p b : ℝ) (hp : 0 < p) (hb : 1 ≤ b) :
    J (fun t => 1/t) 1 b = log b-log 1 ∧
    (p ≠ 1 → J (fun t => 1/t^p) 1 b = 1/(1-p)*(1/b^(p-1)-1)) ∧
    ((∃ s, Improper (fun t => 1/t^p) 1 s) ↔ 1 < p) := by
  have g : 0 < b := by linarith
  refine ⟨by simpa using integral_one_div_of_pos one_pos g,?_,?_⟩
  · intro q
    have e : J (fun t => 1/t^p) 1 b = J (fun t => t^(-p)) 1 b := by
      apply intervalIntegral.integral_congr; rw [uIcc_of_le hb]
      intro t ht; dsimp only; rw [rpow_neg (by linarith [ht.1]),one_div]
    rw [e,J,integral_rpow (r := -p) (Or.inr ⟨by intro e; apply q; linarith,by rw [uIcc_of_le hb]; simp⟩),one_rpow,
      show -p+1 = -(p-1) by ring,rpow_neg g.le]; ring
  · have m : AntitoneOn (fun t : ℝ => 1/t^p) (Ici 1) := by
      intro a ha b hb e; change 1 ≤ a at ha; have : 0 < a := by linarith
      exact one_div_le_one_div_of_le (rpow_pos_of_pos this _) (rpow_le_rpow this.le e hp.le)
    rw [← theorem_9_2_6 (fun t ht => one_div_pos.mpr (rpow_pos_of_pos (zero_lt_one.trans_le ht) p)) m]
    exact exercise_3_7_13 hp

abbrev ImproperRiemannIntegral := @p271_l07
abbrev IntegralCriterion := @theorem_9_2_6
abbrev IntegralRectangles := @p271_l26
abbrev IntegralTailSandwich := @theorem_9_2_6_remainder
abbrev SquareTelescopingComparison := @example_9_2_7_a
abbrev PowerRootLimit := @example_9_2_7_b
abbrev PowerRatioLimit := @example_9_2_7_c
abbrev RootBoundary := @p270_l14
abbrev RatioBoundary := @p270_l87
abbrev PowerIntegralTest := @example_9_2_7_d

end
end Bartle.RealAnalysis.Chapter09
