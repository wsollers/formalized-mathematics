import Trench.IntroductionToRealAnalysis.Chapter04.PowerSums
import Mathlib.Analysis.Analytic.Binomial

/-! Behaviour of the binomial series at the two ends of its interval. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04.BinomialSums
open Filter Set Real Ordered PowerSums
open scoped Topology
variable {m : ℝ}

theorem chooseStep (m : ℝ) (n : ℕ) :
    Ring.choose m (n+1) = Ring.choose m n*(m-n)/index n := by
  have h := Ring.choose_smul_choose m (Nat.le_succ n)
  rw [Nat.succ_eq_add_one,Nat.choose_succ_self_right,Nat.add_sub_cancel_left,Ring.choose_one_right,
    nsmul_eq_mul] at h
  rw [eq_div_iff (indexPos n).ne',← h]
  simp only [index]; push_cast; ring

theorem inside (m : ℝ) {x : ℝ} (h : |x| < 1) : PowerAbsolutely (Ring.choose m) x :=
  within ((ENNReal.ofReal_lt_one.mpr h).trans_le (binomialSeries_radius_ge_one (𝔸 := ℝ) (a := m)))

theorem finite (m : ℕ) (x : ℝ) : (∀ k : ℕ, m < k → Ring.choose (m:ℝ) k = 0) ∧
    OrderedSum (PowerSeriesTerms (Ring.choose (m:ℝ)) x) ((1+x)^m) := by
  have z (k : ℕ) (h : m < k) : Ring.choose (m:ℝ) k = 0 := by
    rw [Ring.choose_natCast,Nat.choose_eq_zero_of_lt h,Nat.cast_zero]
  refine ⟨z,?_⟩
  have h := (hasSum_sum_of_ne_finset_zero (f := PowerSeriesTerms (Ring.choose (m:ℝ)) x)
    (s := Finset.range (m+1)) fun k hk => by
      rw [PowerSeriesTerms,z k (by simpa using hk),zero_mul]).tendsto_sum_nat
  rw [add_comm 1 x,add_pow]
  have e : ∑ k ∈ Finset.range (m+1), x^k*1^(m-k)*(m.choose k:ℝ) =
      ∑ k ∈ Finset.range (m+1), PowerSeriesTerms (Ring.choose (m:ℝ)) x k :=
    Finset.sum_congr rfl fun k _ => by
      simp only [PowerSeriesTerms]; rw [Ring.choose_natCast,one_pow,mul_one,mul_comm]
  rwa [e]

lemma prefixes (m : ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n+1), Ring.choose m k*(-1)^k =
    (-1)^n*Ring.choose (m-1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Ring.choose_succ_succ (m-1) n
    rw [sub_add_cancel] at h
    rw [Finset.sum_range_succ,ih,h,pow_succ]; ring

lemma late {n : ℕ} (h : m ≤ n) :
    |Ring.choose m (n+1)| * index n = |Ring.choose m n| * (n-m) := by
  rw [chooseStep,abs_div,abs_mul,abs_of_pos (indexPos n),div_mul_cancel₀ _ (indexPos n).ne',
    abs_of_nonpos (sub_nonpos.mpr h),neg_sub]

lemma falling (p : -1 < m) {n : ℕ} (h : m ≤ n) : |Ring.choose m (n+1)| ≤ |Ring.choose m n| := by
  refine le_of_mul_le_mul_right ?_ (indexPos n)
  rw [late h]
  exact mul_le_mul_of_nonneg_left (by simp only [index]; linarith) (abs_nonneg _)

/-- Sizes past `m` lose the fraction `(m+1)/(n+1)` at each step, so they cannot stay
above a positive number. -/
lemma decay (p : -1 < m) : Tendsto (fun n => |Ring.choose m n|) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := exists_nat_ge m
  have l (n : ℕ) : m ≤ ((n+N:ℕ):ℝ) := hN.trans (by exact_mod_cast Nat.le_add_left N n)
  let w := fun n => |Ring.choose m (n+N)|
  have mono : Antitone w := antitone_nat_of_succ_le fun n => by
    have := falling p (l n)
    simpa only [w,Nat.add_right_comm] using this
  have t := tendsto_atTop_ciInf mono ⟨0,by rintro _ ⟨n,rfl⟩; exact abs_nonneg _⟩
  set L := ⨅ n, w n
  have below (n : ℕ) : L ≤ w n := mono.le_of_tendsto t n
  have nn : 0 ≤ L := ge_of_tendsto' t fun _ => abs_nonneg _
  suffices L = 0 by
    rw [this] at t
    exact (tendsto_add_atTop_iff_nat N).mp t
  by_contra ne
  have pos := nn.lt_of_ne' ne
  have step (n : ℕ) : w n-w (n+1) = w n*((m+1)/index (n+N)) := by
    have := late (l n)
    have q := indexPos (n+N)
    rw [show w (n+1) = |Ring.choose m (n+N+1)| by simp only [w,Nat.add_right_comm]]
    rw [← eq_div_iff q.ne'] at this
    rw [this]; simp only [w]; field_simp; ring
  have s : Summable fun n => L*((m+1)/index (n+N)) := by
    refine summable_of_sum_range_le (c := w 0) (fun n => by
      have := indexPos (n+N); have : 0 < m+1 := by linarith
      positivity) fun n => ?_
    calc _ ≤ ∑ i ∈ Finset.range n, (w i-w (i+1)) := Finset.sum_le_sum fun i _ => by
          rw [step]
          have := indexPos (i+N); have : 0 < m+1 := by linarith
          exact mul_le_mul_of_nonneg_right (below i) (by positivity)
      _ = w 0-w n := Finset.sum_range_sub' w n
      _ ≤ w 0 := sub_le_self _ (abs_nonneg _)
  have c : L*(m+1) ≠ 0 := mul_ne_zero ne (by linarith)
  have u : Summable fun n => 1/index (n+N) := by
    refine (summable_mul_left_iff c).mp (s.congr fun n => by ring)
  exact harmonic ((nonneg fun n => (one_div_pos.mpr (indexPos n)).le).mpr
    ((summable_nat_add_iff N).mp u))

theorem positiveAtMinusOne (m : ℝ) (p : 0 < m) :
    OrderedSum (PowerSeriesTerms (Ring.choose m) (-1)) 0 := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  simp only [PowerSeriesTerms,prefixes]
  refine tendsto_zero_iff_abs_tendsto_zero _ |>.mpr ((decay (by linarith : -1 < m-1)).congr fun n => by
    change _ = |_|
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul])

lemma absoluteOne (h : 0 ≤ m) : Summable fun n => |Ring.choose m n| := by
  rcases h.eq_or_lt with rfl|p
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
      rw [Ring.choose_zero_pos ℝ (Nat.pos_of_ne_zero (by simpa using hn)),abs_zero]
  obtain ⟨N,hN⟩ := exists_nat_ge m
  let w := fun n => ((n+N:ℕ):ℝ)*|Ring.choose m (n+N)|
  have step (n : ℕ) : m*|Ring.choose m (n+N)| = w n-w (n+1) := by
    have := late (m := m) (n := n+N) (hN.trans (by exact_mod_cast Nat.le_add_left N n))
    simp only [w,show n+1+N = n+N+1 by omega]
    simp only [index] at this
    rw [show ((n+N+1:ℕ):ℝ) = ((n+N:ℕ):ℝ)+1 by push_cast; ring,mul_comm (_+1),this]; ring
  have s : Summable fun n => m*|Ring.choose m (n+N)| := by
    refine summable_of_sum_range_le (c := w 0) (fun n => by positivity) fun n => ?_
    rw [Finset.sum_congr rfl fun i _ => step i,Finset.sum_range_sub' w n]
    exact sub_le_self _ (by simp only [w]; positivity)
  exact (summable_nat_add_iff N).mp ((summable_mul_left_iff p.ne').mp s)

lemma unsummable (h : m < 0) : ¬Summable fun n => |Ring.choose m n| := by
  intro s
  have low (n : ℕ) : -m ≤ index n*|Ring.choose m (n+1)| := by
    induction n with
    | zero => simp [index,abs_of_neg h]
    | succ n ih =>
      have := late (m := m) (n := n+1) (h.le.trans (Nat.cast_nonneg _))
      rw [mul_comm,this]
      refine ih.trans ?_
      rw [mul_comm (index n)]
      exact mul_le_mul_of_nonneg_left (by simp only [index]; push_cast; linarith) (abs_nonneg _)
  have t : Summable fun n => -m*(1/index n) :=
    .of_nonneg_of_le (fun n => mul_nonneg (by linarith) (one_div_pos.mpr (indexPos n)).le)
      (fun n => by
        rw [mul_one_div,div_le_iff₀ (indexPos n),mul_comm]; exact low n)
      ((summable_nat_add_iff 1).mpr s)
  exact harmonic ((nonneg fun n => (one_div_pos.mpr (indexPos n)).le).mpr
    ((summable_mul_left_iff (by linarith : -m ≠ 0)).mp t))

lemma signs (h : m ≤ 0) (n : ℕ) : Ring.choose m n = (-1)^n*|Ring.choose m n| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have k : m ≤ n := h.trans (Nat.cast_nonneg _)
    rw [eq_div_iff (indexPos n).ne' |>.mpr (late k),chooseStep,ih]
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_abs]
    rw [pow_succ]; ring

theorem atOne (p : -1 < m) : Conv (Ring.choose m) := by
  rcases le_or_gt 0 m with h|h
  · exact ⟨_,(Summable.of_abs (absoluteOne h)).hasSum.tendsto_sum_nat⟩
  have t := leibniz (antitone_nat_of_succ_le fun n => falling p (h.le.trans (Nat.cast_nonneg n)))
    (decay p)
  obtain ⟨s,t,_⟩ := t
  refine ⟨s,?_⟩
  rwa [show Ring.choose m = alternating fun n => |Ring.choose m n| from funext (signs h.le)]

theorem threshold (h : m < 0) : Conv (Ring.choose m) ↔ -1 < m := by
  refine ⟨fun ⟨s,t⟩ => by_contra fun p => ?_,atOne⟩
  push Not at p
  have low (n : ℕ) : 1 ≤ |Ring.choose m n| := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (le_of_mul_le_mul_right ?_ (indexPos n))
      rw [late (h.le.trans (Nat.cast_nonneg n))]
      exact mul_le_mul_of_nonneg_left (by simp only [index]; linarith) (abs_nonneg _)
  have := ge_of_tendsto' (vanish t).abs low
  norm_num at this

end Trench.IntroductionToRealAnalysis.Chapter04.BinomialSums
