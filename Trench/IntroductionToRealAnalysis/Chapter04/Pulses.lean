import Trench.IntroductionToRealAnalysis.Chapter04.LocalLimits
import Trench.IntroductionToRealAnalysis.Chapter04.Integrals

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Set Real MeasureTheory Filter Lebl.BasicAnalysis1.Chapter02
open scoped Topology Interval

def pulse (n : ℕ) (x : ℝ) : ℝ :=
  let m := (n:ℝ)+2
  m^4 * max 0 (1/m^3-|x-m|)

lemma pulsePos (n : ℕ) (x : ℝ) : 0 ≤ pulse n x := by unfold pulse; positivity
lemma pulseCont (n : ℕ) : Continuous (pulse n) := by unfold pulse; fun_prop
lemma pulseCut {n : ℕ} {x : ℝ} (h : 1/((n:ℝ)+2)^3 ≤ |x-(n+2)|) : pulse n x = 0 := by
  simp only [pulse,max_eq_left (sub_nonpos.mpr h),mul_zero]

lemma pulseBudget (n : ℕ) {b : ℝ} (p : 0 ≤ b) :
    (∫ x in (0:ℝ)..b, pulse n x) ≤ 2*(1/idx n^2) := by
  let m := (n:ℝ)+2
  let d := 1/m^3
  have y : 1 < m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]
  have q : 0 < m := one_pos.trans y
  have r : 0 < d := by unfold d; positivity
  have u : d ≤ 1 := one_div_le_one_div_of_le one_pos (one_le_pow₀ y.le) |>.trans (by norm_num)
  have a : 0 ≤ m-d := by linarith
  have e : m-d ≤ m+d := by linarith
  let z := max b (m+d)
  have t : m+d ≤ z := le_max_right _ _
  have i := fun c f => (pulseCont n).intervalIntegrable c f (μ := volume)
  have l : (∫ x in (0:ℝ)..m-d, pulse n x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
      rw [uIcc_of_le a]
      intro x hx
      apply pulseCut; change d ≤ |x-m|
      exact (show d ≤ -(x-m) by linarith [hx.2]).trans (neg_le_abs _))]
    simp
  have w : (∫ x in m+d..z, pulse n x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
      rw [uIcc_of_le t]
      intro x hx
      apply pulseCut; change d ≤ |x-m|
      exact (show d ≤ x-m by linarith [hx.1]).trans (le_abs_self _))]
    simp
  refine (intervalIntegral.integral_mono_interval le_rfl p (le_max_left b (m+d))
    (Eventually.of_forall (pulsePos n)) (i _ _)).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (m+d)) (i _ z),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (m-d)) (i _ (m+d)),l,w,zero_add,add_zero]
  refine (intervalIntegral.integral_mono_on e (i _ _) (g := fun _ => m)
    intervalIntegrable_const ?_).trans ?_
  · intro x _
    change m^4 * max 0 (d-|x-m|) ≤ m
    exact (mul_le_mul_of_nonneg_left (max_le r.le (sub_le_self _ (abs_nonneg _)))
      (pow_nonneg q.le 4)).trans_eq (by unfold d; field_simp)
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show (m+d-(m-d))*m = 2*(1/m^2) by unfold d; field_simp; ring]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sq_pos_of_pos (idxPos _))
    (pow_le_pow_left₀ (idxPos n).le (by unfold idx m; linarith) 2)) (by norm_num)

def train (x : ℝ) := ∑' n, pulse n x
def truncTrain (N : ℕ) (x : ℝ) := ∑ n ∈ Finset.range N, pulse n x

lemma pulseLocal {x : ℝ} {N : ℕ} (h : x ≤ (N:ℝ)) :
    train x = truncTrain N x ∧ OrderedSum (fun n => pulse n x) (train x) := by
  have k (n) (hn : N ≤ n) : pulse n x = 0 := by
    apply pulseCut
    have a := h.trans (Nat.cast_le.mpr hn)
    have t : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have d : 1/((n:ℝ)+2)^3 ≤ 1 := by
      simpa using one_div_le_one_div_of_le one_pos (one_le_pow₀ t (n := 3))
    exact d.trans (le_trans (by linarith : 1 ≤ -(x-(n+2))) (neg_le_abs _))
  have e : train x = truncTrain N x := tsum_eq_sum (fun i hi => k _ (by simpa using hi))
  exact ⟨e,e.symm ▸ p212_l03 N k⟩

lemma trainCont : Continuous train := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt x
  have e : truncTrain N =ᶠ[𝓝 x] train :=
    (gt_mem_nhds hN).mono fun _ h => (pulseLocal h.le).1.symm
  exact (show Continuous (truncTrain N) from continuous_finsetSum _ fun n _ =>
    pulseCont n).continuousAt.congr e

lemma trainBound (b : ℝ) (p : 0 ≤ b) :
    (∫ x in (0:ℝ)..b, train x) ≤ ∑' i, 2*(1/idx i^2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt b
  have v (j : ℕ) : (∫ x in (0:ℝ)..b, truncTrain j x) ≤
      ∑ i ∈ Finset.range j, 2*(1/idx i^2) := by
    induction j with
    | zero => simp [truncTrain]
    | succ j ih =>
      have t : Continuous (truncTrain j) := continuous_finsetSum _ fun n _ => pulseCont n
      rw [show truncTrain (j+1) = fun x => truncTrain j x + pulse j x from
        funext fun x => Finset.sum_range_succ _ _,Finset.sum_range_succ,
        intervalIntegral.integral_add (t.intervalIntegrable _ _) ((pulseCont j).intervalIntegrable _ _)]
      exact add_le_add ih (pulseBudget _ p)
  rw [intervalIntegral.integral_congr (g := truncTrain N) (by
    rw [uIcc_of_le p]; exact fun x hx => (pulseLocal (hx.2.trans hN.le)).1)]
  exact (v N).trans ((shiftedSquares.mul_left 2).sum_le_tsum _ (fun _ _ => by positivity))

-- @266:71-89 IntegrableContinuousTrainWithGrowingPeaks
theorem exercise_4_4_31 :
    (∀ x, OrderedSum (fun n => pulse n x) (train x)) ∧ Continuous train ∧
    (∃ L : ℝ, Tendsto (fun b => ∫ x in (0:ℝ)..b, |train x|) atTop (𝓝 L)) ∧
    ¬ Tendsto train atTop (𝓝 0) := by
  have p (x) : 0 ≤ train x := tsum_nonneg (fun n => pulsePos n x)
  refine ⟨fun x => ?_,trainCont,?_,?_⟩
  · obtain ⟨N,h⟩ := exists_nat_gt x
    exact (pulseLocal h.le).2
  · let A := fun b : ℝ => ∫ x in (0:ℝ)..max b 0, train x
    have k : Monotone A := fun x y e => intervalIntegral.integral_mono_interval le_rfl
      (le_max_right x 0) (max_le_max e le_rfl) (Eventually.of_forall p)
        (trainCont.intervalIntegrable _ _)
    have t := tendsto_atTop_ciSup k (show BddAbove (range A) from
      ⟨_,by rintro _ ⟨b,rfl⟩; exact trainBound _ (le_max_right b 0)⟩)
    refine ⟨_,t.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    simp [A,max_eq_left hb,abs_of_nonneg (p _)]
  intro l
  obtain ⟨B,k⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds one_pos))
  obtain ⟨n,h⟩ := exists_nat_gt B
  let x : ℝ := n+2
  obtain ⟨N,q⟩ := exists_nat_gt x
  have e : (n:ℝ) < N := by unfold x at q; linarith
  have m : x ≤ train x := by
    rw [(pulseLocal q.le).1]
    apply le_trans _ (Finset.single_le_sum (f := fun i => pulse i x) (fun i _ => pulsePos _ _)
      (Finset.mem_range.mpr (show n < N by exact_mod_cast e)))
    simp only [pulse,x,sub_self,abs_zero,sub_zero,max_eq_right (by positivity : 0 ≤ 1/((n:ℝ)+2)^3)]
    field_simp <;> exact le_rfl
  have v := m.trans_lt (k x (by unfold x; linarith))
  unfold x at v
  linarith [Nat.cast_nonneg (α := ℝ) n]

abbrev IntegrableContinuousTrainWithGrowingPeaks := @exercise_4_4_31 -- 266:71-89

end Trench.IntroductionToRealAnalysis.Chapter04
