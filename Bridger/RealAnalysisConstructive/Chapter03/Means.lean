import Bridger.RealAnalysisConstructive.Chapter03.SequenceOrder
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset
open scoped Topology
variable {a : SeqR} {r : ℝ}

theorem exercise_3_1_10 : Lim (fun n =>
    ((n:ℝ)^3+6*n^2+11*n+5)/((n+3).factorial:ℝ)) 0 := by
  have f : Lim (fun n => (n.factorial:ℝ)⁻¹) 0 :=
    (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).inv_tendsto_atTop
  have k := f.sub ((tendsto_add_atTop_iff_nat 3).mpr f)
  rw [sub_zero] at k
  apply k.congr
  intro n
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have p : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp; ring

abbrev exercise_3_1_11 := @proposition_3_1_13
theorem exercise_3_1_11_example :
    ∃ a : SeqR, ∃ N, Mod a 0 N ∧ (∀ e > 0, 0 < N e) ∧ ¬PairMod a N := by
  let s : SeqR := fun i => if i = 1 then 1 else if i = 2 then -1 else 0
  let N : ℝ → ℕ := fun e => if 1 ≤ e then 1 else 3
  refine ⟨s,N,?_,fun e _ => by unfold N; split <;> decide,?_⟩
  · intro e p i l
    unfold N at l; unfold s
    split_ifs at * <;> norm_num at * <;> first | linarith | omega
  · intro h
    have u := (h 1 one_pos).2 1 (by simp [N]) 2 (by simp [N])
    norm_num [s] at u

theorem exercise_3_1_12 (h : CauchySeq a) : ∃ B : ℝ, ∀ i, |a i| < B := by
  obtain ⟨N,k⟩ := Metric.cauchySeq_iff.mp h 1 one_pos
  refine ⟨1+|a N|+∑ j ∈ range N, |a j|,fun i => ?_⟩
  have p := abs_nonneg (a N)
  rcases lt_or_ge i N with l|l
  · linarith [single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (mem_range.mpr l)]
  · have t := k i l N le_rfl
    rw [Real.dist_eq] at t
    linarith [abs_sub_abs_le_abs_sub (a i) (a N),
      show 0 ≤ ∑ j ∈ range N, |a j| from sum_nonneg fun _ _ => abs_nonneg _]

theorem exercise_3_1_13_a (h : Lim (fun n => |a (n+1)/a n|) r)
    (p : ∀ᶠ n in atTop, a n ≠ 0) (q : r < 1) : Lim a 0 :=
  (summable_of_ratio_test_tendsto_lt_one q p (by simpa [Real.norm_eq_abs,abs_div] using h)).tendsto_atTop_zero

theorem exercise_3_1_13_b_counterexample :
    ∃ a : SeqR, (∀ n, a n ≠ 0) ∧ Lim (fun n => |a (n+1)/a n|) 2 ∧
      ¬ Tendsto a atTop atTop := by
  refine ⟨fun n => -(2:ℝ)^n,fun _ => by simp,?_,?_⟩
  · apply tendsto_const_nhds.congr
    intro n
    rw [neg_div_neg_eq,pow_succ,mul_div_cancel_left₀ _ (by positivity)]
    norm_num
  · intro t
    obtain ⟨n,k⟩ := (t.eventually (eventually_gt_atTop 0)).exists
    exact (not_lt_of_ge (neg_nonpos.mpr (by positivity))) k

theorem exercise_3_1_13_b_corrected (h : Lim (fun n => |a (n+1)/a n|) r)
    (q : 1 < r) : Tendsto (fun n => |a n|) atTop atTop := by
  obtain ⟨c,p,t⟩ := exists_between q
  obtain ⟨N,k⟩ := eventually_atTop.mp (h.eventually_const_le t)
  have u : a N ≠ 0 := by
    intro v; have w := k N le_rfl; rw [v,div_zero,abs_zero] at w; linarith
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_atTop_of_geom_le (by simpa using abs_pos.mpr u) p
  intro n
  have l := k (n+N) (Nat.le_add_left _ _)
  rw [abs_div] at l
  by_cases w : a (n+N) = 0
  · simp [w]
  · rw [show n+1+N = n+N+1 by omega]; exact (le_div_iff₀ (abs_pos.mpr w)).mp l

def weighted (n : ℕ) := ((n:ℝ)+1)/2^(n+1) * ∑ i ∈ range n, (2:ℝ)^(i+1)/((i:ℝ)+1)
theorem p124_l26 (n : ℕ) (l : 4 ≤ n) : |weighted n - 1| ≤ 8/((n:ℝ)+1) := by
  induction n,l using Nat.le_induction with
  | base => norm_num [weighted,sum_range_succ]
  | succ n l ih =>
    have p : (4:ℝ) ≤ n := by exact_mod_cast l
    have id : weighted (n+1)-1 =
        ((n:ℝ)+2)/(2*(n+1))*(weighted n-1)+1/(n+1) := by
      unfold weighted
      rw [sum_range_succ,Nat.cast_succ,pow_succ (2:ℝ) (n+1)]
      field_simp; ring
    rw [id,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ ((n:ℝ)+2)/(2*(n+1))*(8/(n+1))+1/(n+1) := by
        rw [abs_mul,abs_of_pos (by positivity : 0 < ((n:ℝ)+2)/(2*(n+1))),
          abs_of_pos (by positivity : 0 < 1/((n:ℝ)+1))]
        gcongr
      _ ≤ _ := by field_simp; nlinarith [sq_nonneg ((n:ℝ)-4)]

theorem exercise_3_1_14 : Lim weighted 1 := by
  apply Metric.tendsto_atTop.mpr
  intro e p
  obtain ⟨N,k⟩ := exists_nat_gt (8/e)
  refine ⟨max 4 N,fun i l => ?_⟩
  rw [Real.dist_eq]
  apply (p124_l26 i (le_of_max_le_left l)).trans_lt
  rw [div_lt_iff₀ (by positivity)]
  have t : (N:ℝ) ≤ i := by exact_mod_cast (le_of_max_le_right l)
  nlinarith [(div_lt_iff₀ p).mp k]

def fibRule (a : SeqR) (w : ℝ) := ∀ n, a (n+2) = w * (a (n+1) + a n)
lemma fibUnique {b : SeqR} {w : ℝ} (h : fibRule a w) (k : fibRule b w)
    (u : a 0 = b 0) (v : a 1 = b 1) : a = b := by
  funext n
  suffices ∀ i, a i = b i ∧ a (i+1) = b (i+1) from (this n).1
  intro i
  induction i with
  | zero => exact ⟨u,v⟩
  | succ i ih => exact ⟨ih.2,by rw [h i,k i,ih.1,ih.2]⟩

def beta := (1-Real.sqrt 5)/2
lemma betaFacts : beta^2 = beta+1 ∧ |beta| < 1 := by
  unfold beta
  have p := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have q := Real.sqrt_nonneg 5
  rw [abs_lt]; constructor
  · nlinarith
  · constructor <;> nlinarith

theorem exercise_3_1_15_a_counterexample :
    fibRule (fun n => beta^n) 1 ∧ (beta^0 ≠ 0) ∧ CauchySeq (fun n => beta^n) := by
  refine ⟨fun n => ?_,by simp,(tendsto_pow_atTop_nhds_zero_of_abs_lt_one betaFacts.2).cauchySeq⟩
  dsimp only; rw [pow_add,betaFacts.1,pow_succ]; ring

theorem exercise_3_1_15_a_corrected (h : fibRule a 1) :
    CauchySeq a ↔ a 1 = beta*a 0 := by
  constructor
  · intro t
    obtain ⟨x,l⟩ := p120_l63.mp t
    let d := fun n => a (n+1)-beta*a n
    have k : Lim d (x-beta*x) :=
      ((tendsto_add_atTop_iff_nat 1).mpr l).sub (l.const_mul _)
    have r (n : ℕ) : d (n+1) = (1-beta)*d n := by
      unfold d; rw [h n]; nlinarith [congrArg (· * a n) betaFacts.1]
    by_contra t
    apply not_tendsto_atTop_of_tendsto_nhds k.abs
    have s : 1 < 1-beta := by
      unfold beta; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
    apply tendsto_atTop_of_geom_le (abs_pos.mpr (sub_ne_zero.mpr t)) s
    intro n
    rw [r,abs_mul,abs_of_pos (by linarith : 0 < 1-beta)]
  · intro t
    have k : fibRule (fun n => a 0 * beta^n) 1 := by
      intro n; dsimp only; rw [pow_add,betaFacts.1,pow_succ]; ring
    have eq := fibUnique h k (by simp) (by simp [t,mul_comm])
    exact (((tendsto_pow_atTop_nhds_zero_of_abs_lt_one betaFacts.2).const_mul
      (a 0)).congr (congrFun eq.symm)).cauchySeq

theorem exercise_3_1_15_b (h : fibRule a (1/2)) :
    (∀ n, a n = (a 0+2*a 1)/3+2*(a 0-a 1)/3*(-1/2)^n) ∧
    Lim a ((a 0+2*a 1)/3) ∧ CauchySeq a := by
  let L := (a 0+2*a 1)/3
  let C := 2*(a 0-a 1)/3
  have k : fibRule (fun n => L+C*(-1/2)^n) (1/2) := by
    intro n; dsimp only; rw [pow_add,pow_succ]; ring
  have eq := fibUnique h k (by unfold L C; ring) (by unfold L C; ring)
  have t : Lim a L := by
    have u := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(-1/2:ℝ)| < 1)).const_mul C).const_add L
    rw [mul_zero,add_zero] at u
    exact u.congr fun n => congrFun eq.symm n
  exact ⟨congrFun eq,t,t.cauchySeq⟩

theorem exercise_3_1_15_c (h : Lim a r) :
    Lim (fun n => (∑ i ∈ range n, a (i+1))/(n:ℝ)) r := by
  simpa [div_eq_mul_inv,mul_comm] using ((tendsto_add_atTop_iff_nat 1).mpr h).cesaro

theorem exercise_3_1_15_d {p : ℕ} (q : 0 < p) (v : Fin p → ℝ) (t : ∀ i, 0 < v i) :
    ∃ j, (∀ i, v i ≤ v j) ∧
      Lim (fun n => ((∑ i, v i ^ n)/(p:ℝ)) ^ (n⁻¹ : ℝ)) (v j) := by
  letI : NeZero p := ⟨q.ne'⟩
  obtain ⟨j,_,k⟩ := exists_max_image univ v univ_nonempty
  have l (i) := k i (mem_univ i)
  refine ⟨j,l,?_⟩
  have h : Lim (fun n => (1/(p:ℝ)) ^ (n⁻¹ : ℝ) * v j) (v j) := by
    simpa using (exercise_3_1_3 (by positivity : (0:ℝ) < 1/p)).mul_const (v j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have u := single_le_sum (s := univ) (f := fun i => v i ^ n)
      (fun i _ => pow_nonneg (t i).le n) (mem_univ j)
    have w : 1/(p:ℝ)*v j^n ≤ (∑ i, v i^n)/p := by
      rw [one_div,inv_mul_eq_div]; gcongr
    simpa only [Real.mul_rpow (by positivity : (0:ℝ) ≤ 1/p) (pow_nonneg (t j).le n),
      Real.pow_rpow_inv_natCast (t j).le hn.ne'] using
      Real.rpow_le_rpow (by have := t j; positivity) w (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have u : (∑ i, v i^n)/(p:ℝ) ≤ v j^n := by
      rw [div_le_iff₀ (by positivity)]
      simpa [mul_comm] using sum_le_sum (s := univ)
        (fun i _ => pow_le_pow_left₀ (t i).le (l i) n)
    have s : 0 ≤ ∑ i, v i^n := sum_nonneg fun i _ => pow_nonneg (t i).le _
    simpa [Real.pow_rpow_inv_natCast (t j).le hn.ne'] using
      Real.rpow_le_rpow (by positivity) u (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)

abbrev p121_l46 := exercise_3_1_11_example
abbrev LimitModulusObstruction := @p121_l46
abbrev FactorialQuotient := @exercise_3_1_10
abbrev ConvergentCauchy := @exercise_3_1_11
abbrev BadModulus := @exercise_3_1_11_example
abbrev BoundedCauchy := @exercise_3_1_12
abbrev ShrinkingRatios := @exercise_3_1_13_a
abbrev NegativeGrowth := @exercise_3_1_13_b_counterexample
abbrev EscapingMagnitudes := @exercise_3_1_13_b_corrected
abbrev WeightedReciprocals := @exercise_3_1_14
abbrev WeightedError := @p124_l26
abbrev FibonacciRule := @fibRule
abbrev DecayingFibonacci := @exercise_3_1_15_a_counterexample
abbrev StableFibonacci := @exercise_3_1_15_a_corrected
abbrev AveragingRecurrence := @exercise_3_1_15_b
abbrev ArithmeticMeans := @exercise_3_1_15_c
abbrev PowerMeans := @exercise_3_1_15_d

end
end Bridger.RealAnalysisConstructive.Chapter03
