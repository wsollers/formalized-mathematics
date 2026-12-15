import Bridger.RealAnalysisConstructive.Chapter07.Endpoints
import Bridger.RealAnalysisConstructive.Chapter03.Means

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03
variable {s : SeqR} {f : ℝ → ℝ} {u L e : ℝ} {n : ℕ}

theorem remark_7_3_37 : SumTo definition_3_3_35 (log 2) := by
  obtain ⟨z,h⟩ := corollary_3_3_36.1
  obtain ⟨F,k,l⟩ := p267_l27 h
  have w := l.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ))))
  have c : ContinuousAt (fun x : ℝ => log (1+x)) 1 := by fun_prop (disch := norm_num)
  have v : Tendsto (fun x => log (1+x)) (𝓝[<] 1) (𝓝 (z*1)) := by
    apply w.congr'
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x i
    have a := (k x i).mul_const x
    apply tendsto_nhds_unique a
    have H := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x)
      (by rw [abs_neg,abs_of_nonneg i.1]; exact i.2)).neg
    have H' := ofSum H
    change Tendsto (fun n => pref _ n) atTop _ at H'
    simpa [SumTo,Lim,pref,terms,term,definition_3_3_35,signed,logWeight,harm,Finset.sum_mul,Finset.mul_sum,
      pow_succ,neg_pow x,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using H'
  have j := tendsto_nhds_unique v (c.continuousWithinAt (s := Iio 1))
  norm_num at j; rwa [← j]

def p268_l03 (P : SeqR → ℝ → Prop) := ∀ s L, SumTo s L → P s L
def p268_l06 (P : SeqR → ℝ → Prop) (Q : SeqR → Prop) := ∀ s L, P s L → Q s → SumTo s L

theorem exercise_7_3_15_1 (p : 0 ≤ u) (k : ℕ) : 1-u^k ≤ k*(1-u) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right h p,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (1-u))]

abbrev exercise_7_3_15_2 := @exercise_3_1_15_c

def radial (n : ℕ) : ℝ := 1-1/(n:ℝ)
lemma radialMem (p : 0 < n) : radial n ∈ Ico (0:ℝ) 1 := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast p
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr t),sub_lt_self _ (by positivity)⟩

theorem exercise_7_3_15_a (h : Abel s L) : Inside s 1 := by
  obtain ⟨g,k,_⟩ := h
  intro x i; obtain ⟨r,j,l⟩ := exists_between i
  exact (diskAt ⟨_,k r ⟨(abs_nonneg _).trans j.le,l⟩⟩ (j.trans_le (le_abs_self _))).1

theorem exercise_7_3_15_hint (s : SeqR) (n : ℕ) (w L : ℝ) :
    |pref s (n+1)-L| ≤ |pref s (n+1)-pref (terms s (radial n)) (n+1)|+
      |pref (terms s (radial n)) (n+1)-w|+|w-L| := by
  exact (abs_sub_le _ w _).trans (add_le_add_left (abs_sub_le _ _ _) _)

theorem exercise_7_3_15_s1 (s : SeqR) (p : 0 < n) :
    |pref s (n+1)-pref (terms s (radial n)) (n+1)| ≤
      (∑ k ∈ Finset.range n, |((k+1:ℕ):ℝ)*s (k+1)|)/(n:ℝ) := by
  have i := radialMem p
  unfold pref
  rw [← Finset.sum_sub_distrib,Finset.sum_range_succ',show s 0-terms s (radial n) 0 = 0 by
    simp [terms,term],add_zero,Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans; apply Finset.sum_le_sum
  intro j _
  let k := j+1
  have t := exercise_7_3_15_1 i.1 k
  rw [radial,sub_sub_cancel] at t
  have w := mul_le_mul_of_nonneg_left t (abs_nonneg (s k))
  change |s k-s k*radial n^k| ≤ |(k:ℝ)*s k|/n
  rw [← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ i.1 i.2.le)),
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  exact w.trans_eq (by ring)

theorem exercise_7_3_15_s2 (p : 0 < n) (q : 0 < e) (h : SumTo (terms s (radial n)) L)
    (d : ∀ k > n, |(k:ℝ)*s k| ≤ e) : |pref (terms s (radial n)) (n+1)-L| ≤ e := by
  have i := radialMem p
  have G := hasSum_geometric_of_lt_one i.1 i.2
  apply le_of_tendsto ((tendsto_const_nhds.sub h).abs)
  filter_upwards [eventually_ge_atTop (n+1)] with m j
  rw [abs_sub_comm,p132_l49 _ j]
  calc
    _ ≤ ∑ k ∈ Finset.Ico (n+1) m, (e/n)*radial n^k := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans; apply Finset.sum_le_sum; intro k a
      have u : n < k := (Finset.mem_Ico.mp a).1
      have t := d k u
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at t
      rw [terms,term,abs_mul,abs_of_nonneg (pow_nonneg i.1 k)]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg i.1 _)
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast u.le) (abs_nonneg _)).trans t
    _ ≤ (e/n)*(1-radial n)⁻¹ := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_le_hasSum (Finset.Ico _ _) (fun k _ => pow_nonneg i.1 _) G) (by positivity)
    _ = e := by rw [radial,sub_sub_cancel,one_div,inv_inv]; field_simp

theorem exercise_7_3_15_s3 (h : Tendsto f (𝓝[<] 1) (𝓝 L)) : Lim (f ∘ radial) L := by
  apply h.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨by change Tendsto (fun n : ℕ => 1-1/(n:ℝ)) _ _; simpa using
    tendsto_one_div_atTop_nhds_zero_nat.const_sub (1:ℝ),
    (eventually_gt_atTop 0).mono fun _ i => (radialMem i).2⟩

theorem theorem_7_3_39 (h : Abel s L) (k : Lim (fun n => n*s n) 0) : SumTo s L := by
  obtain ⟨f,u,t⟩ := h
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply Metric.tendsto_nhds.mpr
  intro e p
  have q : 0 < e/3 := by linarith
  have a := exercise_7_3_15_2 k.abs
  obtain ⟨N,w⟩ := eventually_atTop.1 (k.abs.eventually (gt_mem_nhds (by simpa using q : |(0:ℝ)| < e/3)))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N,
    a.eventually (gt_mem_nhds (by simpa using q : |(0:ℝ)| < e/3)),
    Metric.tendsto_nhds.mp (exercise_7_3_15_s3 t) _ q] with n i j r l
  rw [Real.dist_eq] at l ⊢
  have H := exercise_7_3_15_s2 i q (u _ (radialMem i)) (fun k d => (w k (j.trans d.le)).le)
  apply (exercise_7_3_15_hint s n (f (radial n)) L).trans_lt
  simp only [Function.comp_apply] at l
  linarith [exercise_7_3_15_s1 s i]

abbrev exercise_7_3_15 := @theorem_7_3_39

abbrev AbelHarmonicValue := @remark_7_3_37
abbrev AbelianImplication := @p268_l03
abbrev TauberianImplication := @p268_l06
abbrev TauberBernoulli := @exercise_7_3_15_1
abbrev TauberCesaro := @exercise_7_3_15_2
abbrev TauberInterior := @exercise_7_3_15_a
abbrev ThreeTauberErrors := @exercise_7_3_15_hint
abbrev TauberFinitePart := @exercise_7_3_15_s1
abbrev TauberRadialTail := @exercise_7_3_15_s2
abbrev TauberRadialLimit := @exercise_7_3_15_s3
abbrev TauberConverse := @theorem_7_3_39
abbrev TauberExercise := @exercise_7_3_15

end
end Bridger.RealAnalysisConstructive.Chapter07
