import Bridger.RealAnalysisConstructive.Chapter05.Tests
import Bridger.RealAnalysisConstructive.Chapter03.Comparison
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology MeasureTheory Chapter03 Chapter04

variable {a b : ℝ} {f : ℝ → ℝ}

lemma upperOfIntegrable (h : LocalUC f (Ici a)) (k : IntegrableOn f (Ioi a)) :
    Upper f a (∫ x in Ioi a, f x) := by
  apply (intervalIntegral_tendsto_integral_Ioi a k tendsto_id).congr'
  filter_upwards [eventually_ge_atTop a] with b o
  exact (areaEq o (ucCont (h (mem_Ici.mpr le_rfl) o))).symm

lemma wholeOfIntegrable (h : LocalUC f univ) (k : Integrable f) : ∃ L, Whole f L := by
  have t : Lower f 0 (∫ x in Iic 0, f x) := by
    apply (intervalIntegral_tendsto_integral_Iic 0 k.integrableOn tendsto_id).congr'
    filter_upwards [eventually_le_atBot 0] with a r
    exact (areaEq r (ucCont (h (mem_univ _) (mem_univ _)))).symm
  exact ⟨_,h,0,_,_,t,upperOfIntegrable (localRestrict h (subset_univ _)) k.integrableOn,rfl⟩

lemma absOfIntegrable (h : Continuous f) (k : Integrable f) : AbsolutelyIntegrable f := by
  have u := localOfCont ordConnected_univ h.continuousOn
  exact ⟨u,wholeOfIntegrable (localAbs u) k.abs⟩

lemma positiveBridge (h : LocalUC f (Ici a)) (p : ∀ x ∈ Ici a, 0 ≤ f x) :
    AtRight f a ↔ IntegrableOn f (Ioi a) := by
  refine ⟨?_,fun t => ⟨_,upperOfIntegrable h t⟩⟩
  rintro ⟨L,t⟩
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto L a ?_ tendsto_id ?_
  · intro x
    rcases le_total a x with o|o
    · exact ((ucCont (h (mem_Ici.mpr le_rfl) o)).intervalIntegrable_of_Icc o).1
    · simp [Ioc_eq_empty_of_le o]
  · apply t.congr'
    filter_upwards [eventually_ge_atTop a] with b o
    rw [areaEq o (ucCont (h (mem_Ici.mpr le_rfl) o))]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le o]
    intro x i; exact (Real.norm_of_nonneg (p x i.1)).symm

theorem p198_l48 (h : LocalUC f univ) (t : Antitone f) (k : ℕ) :
    area f k ((k:ℝ)+1) ∈ Icc (f (k+1)) (f k) := by
  have m := summary_5_1_13_1 (show (k:ℝ) ≤ k+1 by linarith)
    (h (mem_univ _) (mem_univ _)) (L := f (k+1)) (U := f k)
    (fun _ j => ⟨t j.2,t j.1⟩)
  simpa using m
abbrev UnitCellComparison := @p198_l48

theorem p198_l51 (h : LocalUC f univ) (t : Antitone f) {m n : ℕ} (o : m ≤ n) :
    area f m (↑(n+1 : ℕ)) ∈ Icc (∑ k ∈ Finset.Ico m (n+1), f ↑(k+1))
      (∑ k ∈ Finset.Ico m (n+1), f k) := by
  have q := o.trans (Nat.le_succ n)
  rw [areaEq (by exact_mod_cast q) (ucCont (h (mem_univ _) (mem_univ _)))]
  exact ⟨(t.antitoneOn _).sum_le_integral_Ico q,(t.antitoneOn _).integral_le_sum_Ico q⟩
abbrev IntegralBetweenTailSums := @p198_l51

theorem p198_l42 (h : LocalUC f (Ici 0)) (t : AntitoneOn f (Ici 0))
    (p : ∀ x ∈ Ici 0, 0 ≤ f x) : Conv (fun k => f k) ↔ AtRight f 0 := by
  rw [positiveSum (fun k => p k (mem_Ici.mpr (Nat.cast_nonneg k))),positiveBridge h p]
  exact ⟨fun z => t.integrableOn_Ioi_zero_of_summable z (fun x j => p x (mem_Ici.mpr (le_of_lt j))),
    fun z => t.summable_of_integrableOn_Ioi_zero z (fun x j => p x (mem_Ici.mpr (le_of_lt j)))⟩
abbrev RayIntegralTest := @p198_l42

theorem theorem_5_3_27 (h : ∀ a b, ContinuousOn f (Icc a b)) (t : Antitone f)
    (p : ∀ x, 0 ≤ f x) : Conv (fun k => f k) ↔ AtRight f 0 :=
  p198_l42 (fun _ _ _ _ => contUC (h _ _)) (t.antitoneOn _) (fun x _ => p x)
abbrev DecreasingIntegralTest := @theorem_5_3_27

theorem p198_l63 (h : LocalUC f (Ici 0)) (t : AntitoneOn f (Ici 0))
    (p : ∀ x ∈ Ici 0, 0 ≤ f x) :
    (∀ e > 0, ∃ M : ℕ, ∀ m > M, ∀ n > m, |∑ i ∈ Finset.Ico (m+1) (n+1), f i| < e) ↔
      CauchyAtInfinity f 0 :=
  (proposition_3_3_12 (s := fun i => f i)).symm.trans
    ((p198_l42 h t p).trans (smallIff.symm.trans topCauchy.symm))
abbrev IntegralSeriesCauchy := @p198_l63

theorem p199_l03 (h : LocalUC f (Ici 0)) (t : AntitoneOn f (Ici 0))
    (p : ∀ x ∈ Ici 0, 0 ≤ f x) (K : ℕ) :
    Conv (tail (fun k => f k) K) ↔ AtRight f K :=
  (proposition_3_3_11_1 _ _).symm.trans
    ((p198_l42 h t p).trans (lemma_5_3_12 h (Nat.cast_nonneg K)).1.symm)
abbrev ShiftedIntegralTest := @p199_l03

def invSq (x : ℝ) := 1/x^2

lemma invSqLocal (p : 0 < a) : LocalUC invSq (Ici a) :=
  localOfCont ordConnected_Ici
    (continuousOn_const.div (continuousOn_id.pow 2) fun _ i => pow_ne_zero _ (p.trans_le i).ne')

theorem example_5_3_11 (p : 0 < a) (o : a < b) : area invSq a b = 1/a-1/b := by
  have t := exercise_5_1_6 p o (-2) (by decide)
  have e : invSq = fun x : ℝ => x^(-2:ℤ) := by
    funext x; rw [invSq,zpow_neg,zpow_ofNat,one_div]
  rw [e,t,show (-2:ℤ)+1 = -1 by decide,zpow_neg_one,zpow_neg_one]
  norm_num [one_div] <;> ring
abbrev InverseSquareFinite := @example_5_3_11

theorem p195_l67 (p : 0 < a) : Upper invSq a (1/a) := by
  have t : Tendsto (fun x : ℝ => 1/a-1/x) atTop (𝓝 (1/a)) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub (1/a)
  exact t.congr' ((eventually_gt_atTop a).mono fun _ i => (example_5_3_11 p i).symm)
abbrev InverseSquareTail := @p195_l67

theorem p194_l32 : area invSq 2 10 = 2/5 ∧ Upper invSq 2 (1/2) :=
  ⟨by rw [example_5_3_11 (by norm_num) (by norm_num)]; norm_num,p195_l67 (by norm_num)⟩
abbrev ExtendInverseSquare := @p194_l32

theorem exercise_5_3_5 : AtRight invSq 1 := by
  let F : ℝ → ℝ := fun x => invSq (x+1)
  have h : LocalUC F (Ici 0) :=
    localOfCont ordConnected_Ici (continuousOn_const.div
      ((continuousOn_id.add continuousOn_const).pow 2)
      fun x i => pow_ne_zero _ (by change 0 ≤ x at i; linarith))
  have t : AntitoneOn F (Ici 0) := by
    intro x i y j o
    change 0 ≤ x at i
    unfold F invSq
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have k := (p198_l42 h t (fun x _ => by unfold F invSq; positivity)).mp
    (by simpa [F,invSq,ps,Real.rpow_two] using (show Conv (fun k => ps 2 k) from remark_3_3_20.2))
  obtain ⟨L,r⟩ := k
  have w : Tendsto (fun x : ℝ => x-1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  refine ⟨L,(r.comp w).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x i
  change area F 0 (x-1) = area invSq 1 x
  have p := sub_nonneg.mpr i
  rw [areaEq p (ucCont (h (mem_Ici.mpr le_rfl) p)),areaEq i (ucCont (invSqLocal one_pos (mem_Ici.mpr le_rfl) i))]
  simpa [F] using intervalIntegral.integral_comp_add_right invSq 1 (a := 0) (b := x-1)
abbrev InverseSquareFromSeries := @exercise_5_3_5

theorem p194_l43 : Starts (fun t => 1/Real.sqrt t) 0 1 2 := by
  have t : Tendsto (fun x : ℝ => 2*(1-Real.sqrt x)) (𝓝[>] 0) (𝓝 2) := by
    have h : Continuous (fun x : ℝ => 2*(1-Real.sqrt x)) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x i
  have c : ContinuousOn (fun t : ℝ => 1/Real.sqrt t) (Icc x 1) :=
    continuousOn_const.div continuousOn_id.sqrt fun _ j => (Real.sqrt_pos.2 (i.1.trans_le j.1)).ne'
  rw [areaEq i.2.le c]
  have e : EqOn (fun t : ℝ => 1/Real.sqrt t) (fun t => t^(-(1/2:ℝ))) (uIcc x 1) := by
    rw [uIcc_of_le i.2.le]
    intro t j; dsimp only; rw [one_div,Real.sqrt_eq_rpow,Real.rpow_neg (i.1.le.trans j.1)]
  rw [intervalIntegral.integral_congr e,
    integral_rpow (.inl (by norm_num : (-1:ℝ) < -(1/2))),
    show -(1/2:ℝ)+1 = 1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  norm_num; ring
abbrev ImproperSquareRoot := @p194_l43

end
end Bridger.RealAnalysisConstructive.Chapter05
