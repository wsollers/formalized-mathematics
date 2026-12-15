import Bartle.RealAnalysis.Chapter10.EndpointTests
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical

theorem exercise_10_2_17 : (∀ n : ℕ, Leb (fun x => x^n) 0 1) ∧
    Tendsto (fun n : ℕ => mass (fun x => x^n) 0 1) atTop (𝓝 0) ∧
    InMean (fun (n : ℕ) x => x^n) (fun _ => 0) 0 1 := by
  have H (n : ℕ) := theorem_7_2_6 (f := fun x => x^n) zero_lt_one (by fun_prop)
  have T : Tendsto (fun n : ℕ => mass (fun x => x^n) 0 1) atTop (𝓝 0) := by
    apply tendsto_one_div_add_atTop_nhds_zero_nat.congr; intro n
    have A := ((ofR zero_lt_one (H n)).congr (g := fun x => |x^n|) (fun x i =>
      (abs_of_nonneg (pow_nonneg i.1 n)).symm)).val zero_le_one
    simpa [mass,J,integral_pow] using A.symm
  exact ⟨fun n => exercise_10_2_8 zero_lt_one (H n),T,fun e p => by
    simpa [gap] using eventually_atTop.mp (T.eventually (gt_mem_nhds p))⟩

def ramp (n : ℕ) (x : ℝ) := clip (-1) 1 (n*x)
theorem rampL (n) : Leb (ramp n) (-1) 1 := exercise_10_2_8 (by norm_num)
  (theorem_7_2_6 (by norm_num) (by unfold ramp clip; fun_prop))
theorem signL : Leb sign (-1) 1 := exercise_10_2_8 (by norm_num) (theorem_7_2_7 (by norm_num)
  (.inl (by intro x i y j k; simp only [sign]; split_ifs <;> linarith)))

theorem rampError (n : ℕ) (p : 0 < n) : gap (ramp n) sign (-1) 1 ≤ 1/n := by
  have m : (1:ℝ) ≤ n := by exact_mod_cast p
  let q (x : ℝ) := max (1-n*|x|) 0
  let F (x : ℝ) := if x ≤ 0 then q x^2/(2*n) else (2-q x^2)/(2*n)
  have C : Continuous q := by unfold q; fun_prop
  have D : Continuous F := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id' continuous_const
    intro x h; change x = 0 at h; norm_num [h,q]
  have B := theorem_10_1_9 (f := q) (F := F) (by norm_num : (-1:ℝ)<1)
    (show ({-(1/(n:ℝ)),0,1/(n:ℝ)} : Set ℝ).Countable by simp) D.continuousOn (by
      intro x _ i; simp at i; have a : (0:ℝ) < n := by positivity
      have r : 1-(n:ℝ)*|x| ≠ 0 := by
        intro h; rcases le_total x 0 with k|k
        · apply i.1; rw [abs_of_nonpos k] at h; field_simp; linarith
        apply i.2.2; rw [abs_of_nonneg k] at h; field_simp; linarith
      apply HasDerivAt.hasDerivWithinAt
      have U : ∀ᶠ (t : ℝ) in 𝓝 x, (t ≤ 0 ↔ x ≤ 0) ∧ (1-(n:ℝ)*|t| ≤ 0 ↔ 1-(n:ℝ)*|x| ≤ 0) := by
        have A : Continuous (fun t : ℝ => 1-n*|t|) := by fun_prop
        exact ((lt_or_gt_of_ne i.2.1).elim (fun h => (gt_mem_nhds h).mono fun _ z => iff_of_true z.le h.le)
          (fun h => (lt_mem_nhds h).mono fun _ z => iff_of_false z.not_ge h.not_ge)).and
          ((lt_or_gt_of_ne r).elim (fun h => (A.continuousAt.eventually (gt_mem_nhds h)).mono fun _ z => iff_of_true z.le h.le)
          (fun h => (A.continuousAt.eventually (lt_mem_nhds h)).mono fun _ z => iff_of_false z.not_ge h.not_ge))
      have V : F =ᶠ[𝓝 x] (fun t => if x ≤ 0 then (if 1-n*|x| ≤ 0 then 0 else 1+n*t)^2/(2*n)
        else (2-(if 1-n*|x| ≤ 0 then 0 else 1-n*t)^2)/(2*n)) := by
        filter_upwards [U] with t u; unfold F q; rw [max_def,if_congr u.2 rfl rfl]; split_ifs <;>
          simp_all [abs_of_nonpos,abs_of_pos] <;> ring
      apply HasDerivAt.congr_of_eventuallyEq _ V
      unfold q; rw [max_def]; split_ifs with h k k
      · exact hasDerivAt_const ..
      · rw [abs_of_nonpos h]; convert! (((((hasDerivAt_id' x).const_mul (n:ℝ)).const_add 1).pow 2).div_const (2*n)) using 1; field_simp; ring
      · exact hasDerivAt_const ..
      rw [abs_of_pos (not_le.mp h)]; convert! (((((hasDerivAt_id' x).const_mul (n:ℝ)).const_sub 1).pow 2).const_sub 2).div_const (2*n) using 1
      field_simp; ring)
  have E : F 1-F (-1) = 1/n := by norm_num [F,q,max_eq_right (sub_nonpos.mpr m)] <;> field_simp <;> ring
  rw [← E]; apply theorem_10_1_5_c (by norm_num) (((rampL n).sub signL (by norm_num)).2.val (by norm_num)) B
  intro x i; dsimp only; unfold ramp clip q; rw [abs_le]; rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [sign_of_neg hx,abs_of_neg hx]; have bound := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hx.le; simp only [min_def,max_def]; split_ifs <;> constructor <;> nlinarith
  · simp [hx]
  rw [sign_of_pos hx,abs_of_pos hx]; have bound := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.le; simp only [min_def,max_def]; split_ifs <;> constructor <;> nlinarith

theorem hint_10_2_18 {m n : ℕ} (i : 0 < n) (j : n < m) : gap (ramp m) (ramp n) (-1) 1 ≤ 1/n+1/m := by
  have B := theorem_10_2_11_jv (by norm_num) (rampL m) signL (rampL n)
  rw [theorem_10_2_11_jjj sign] at B; linarith [rampError n i,rampError m (i.trans j)]

theorem exercise_10_2_18 : MeanCauchy ramp (-1) 1 ∧ Leb sign (-1) 1 ∧ InMean ramp sign (-1) 1 := by
  have T : InMean ramp sign (-1) 1 := by
    intro e p; apply eventually_atTop.mp
    filter_upwards [eventually_gt_atTop 0,tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds p)] with n h i
    exact (rampError n h).trans_lt i
  exact ⟨exercise_10_2_16 (by norm_num) rampL signL T,signL,T⟩

def pulse (n k : ℕ) (x : ℝ) := n*elementary (Ioo 0 (1/(n:ℝ)^k)) x

theorem pulseArea (n k : ℕ) : HasG (pulse n k) 0 1 (n*(1/(n:ℝ)^k)) ∧ Leb (pulse n k) 0 1 := by
  have B : 1/(n:ℝ)^k ≤ 1 := by
    rcases n.eq_zero_or_pos with rfl|h
    · cases k <;> simp
    exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by exact_mod_cast h : (1:ℝ) ≤ n)) |>.trans_eq (by norm_num)
  have H : HasG (pulse n k) 0 1 (n*(1/(n:ℝ)^k)) := by
    unfold pulse; simpa using (theorem_10_1_3 zero_lt_one (lemma_7_2_4 le_rfl (by positivity) B Subset.rfl Ioo_subset_Icc_self)).scale (n:ℝ)
  exact ⟨H,p302_l40 ⟨_,H⟩ (by intro x i; unfold pulse elementary; simp only [Set.indicator]; split_ifs <;> positivity)⟩

theorem exercise_10_2_19 : ¬ ∃ h, Leb h 0 1 ∧ InMean (fun n => pulse n 1) h 0 1 := by
  rintro ⟨h,k,T⟩; obtain ⟨N,H⟩ := exercise_10_2_16 zero_lt_one (fun n => (pulseArea n 1).2) k T (1/2) (by norm_num)
  let n := N+1; let m := 2*n; let c := 1/(m:ℝ)
  have p : 0 < n := Nat.succ_pos _; have q : 0 < m := by unfold m; positivity
  have A : c ≤ 1/(n:ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n ≤ m by unfold m; omega))
  have B : 1/(n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast p)
  have Z := (theorem_10_1_3 zero_lt_one (lemma_7_2_4 (by unfold c; positivity) A B Subset.rfl Ioo_subset_Icc_self)).scale (n:ℝ)
  have hc : (0:ℝ) < (m:ℝ)⁻¹ := by positivity
  have X := theorem_10_1_5_c zero_le_one Z ((((pulseArea n 1).2.sub (pulseArea m 1).2 zero_lt_one).2).val zero_le_one)
    (by
      intro t _
      by_cases ht : t ∈ Ioo c (1/(n:ℝ))
      · have hn : t ∈ Ioo (0:ℝ) (1/(n:ℝ)) := ⟨(show 0 < c by unfold c; positivity).trans ht.1,ht.2⟩
        have hm : t ∉ Ioo (0:ℝ) (1/(m:ℝ)) := fun j => ht.1.not_ge j.2.le
        simp only [pulse,elementary,pow_one,indicator_of_mem ht,indicator_of_mem hn,indicator_of_notMem hm,mul_one,mul_zero,sub_zero]; exact le_abs_self _
      simp only [elementary,indicator_of_notMem ht,mul_zero]; exact abs_nonneg _)
  have W : (n:ℝ)*(1/n-c) = 1/2 := by unfold c m; push_cast; field_simp; ring
  exact (H n (by unfold n; omega) m (by unfold m n; omega)).not_ge (W ▸ X)

theorem exercise_10_2_20 : Leb (fun _ => 0) 0 1 ∧ InMean (fun n => pulse n 2) (fun _ => 0) 0 1 := by
  refine ⟨zeroL zero_lt_one,fun e he => eventually_atTop.mp ?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n i j
  have H := (pulseArea n 2).1.congr (g := fun x => |pulse n 2 x-0|) fun x _ => by
    dsimp only; rw [sub_zero,abs_of_nonneg]; unfold pulse elementary; simp only [Set.indicator]; split_ifs <;> positivity
  rw [gap,mass,H.val zero_le_one,show (n:ℝ)*(1/n^2) = 1/n by field_simp]; exact j

abbrev PowersInMean := @exercise_10_2_17
abbrev RampsInMean := @exercise_10_2_18
abbrev UnitMassPulses := @exercise_10_2_19
abbrev VanishingMassPulses := @exercise_10_2_20
abbrev RampDistanceEstimate := @hint_10_2_18

end
end Bartle.RealAnalysis.Chapter10
