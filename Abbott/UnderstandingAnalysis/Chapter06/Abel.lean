import Abbott.UnderstandingAnalysis.Chapter06.Series
import Mathlib.Analysis.Complex.AbelLimit

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

noncomputable def powers (u : ℕ → ℝ) (n : ℕ) (x : ℝ) := u n*x^n
def Converges (u : ℕ → ℝ) (x : ℝ) := CauchySeq (fun n => partialSum (powers u) n x)
theorem convergesOfSum (h : Summable (fun n => u n*x^n)) : Converges u x :=
  h.hasSum.tendsto_sum_nat.cauchySeq

theorem theorem_6_5_1 (h : Converges u a) (p : |x| < |a|) : Summable (fun n => |u n*x^n|) :=
  (summable_powerSeries_of_norm_lt (f := u) (w := a) (z := x) h
    (by simpa [Real.norm_eq_abs] using p)).abs
abbrev InteriorAbsolute := @theorem_6_5_1

theorem theorem_6_5_2 (h : Summable (fun n => |u n*a^n|)) :
    UniformSeries (powers u) (fun y => ∑' n, u n*y^n) (Icc (-|a|) |a|) := by
  apply corollary_6_4_5 h
  intro n y hy
  rw [powers,abs_mul,abs_mul,abs_pow,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) _) (abs_nonneg _)
abbrev UniformAbsolute := @theorem_6_5_2

theorem exercise_6_5_3 (h : Summable (fun n => |u n*a^n|)) :
    ∃ F, UniformSeries (powers u) F (Icc (-|a|) |a|) := ⟨_,theorem_6_5_2 h⟩
abbrev PowerMajorant := @exercise_6_5_3

theorem abelTail {m n : ℕ} (hm : m ≤ n) (_hp : 0 ≤ b)
    (h : ∀ k ≥ m, |∑ i ∈ Finset.Ico m k, u i| ≤ b)
    (q : Antitone v) (p : ∀ i, 0 ≤ v i) :
    |∑ i ∈ Finset.Ico m n, u i*v i| ≤ b*v m := by
  have aux (j : ℕ) (hj : m ≤ j) :
      |(∑ i ∈ Finset.Ico m j, u i*v i)-(∑ i ∈ Finset.Ico m j, u i)*v j| ≤ b*(v m-v j) := by
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Ico_succ_top hj,Finset.sum_Ico_succ_top hj]
      let S := ∑ i ∈ Finset.Ico m j, u i
      let T := ∑ i ∈ Finset.Ico m j, u i*v i
      have e := h (j+1) (by omega)
      rw [Finset.sum_Ico_succ_top hj] at e
      change |T+u j*v j-(S+u j)*v (j+1)| ≤ _
      rw [show T+u j*v j-(S+u j)*v (j+1) = (T-S*v j)+(S+u j)*(v j-v (j+1)) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (q (Nat.le_succ j)))]
      exact (add_le_add ih (mul_le_mul_of_nonneg_right e
        (sub_nonneg.mpr (q (Nat.le_succ j))))).trans_eq (by ring)
  have w := add_le_add (aux n hm) (mul_le_mul_of_nonneg_right (h n hm) (p n))
  rw [show |∑ i ∈ Finset.Ico m n, u i| * v n = |(∑ i ∈ Finset.Ico m n, u i)*v n| by
    rw [abs_mul,abs_of_nonneg (p n)]] at w
  have t := (abs_add_le _ _).trans w
  rw [sub_add_cancel] at t
  exact t.trans_eq (by ring)

theorem theorem_6_5_3 (hb : 0 ≤ b) (h : ∀ k, |∑ i ∈ Finset.range k, u i| ≤ b) (q : Antitone v)
    (p : ∀ i, 0 ≤ v i) (n : ℕ) : |∑ i ∈ Finset.range n, u i*v i| ≤ b*v 0 := by
  simpa using abelTail (Nat.zero_le n) hb (u := u) (fun k _ => by simpa using h k) q p
abbrev AbelLemma := @theorem_6_5_3

theorem radialCauchy (h : Converges u r) (hr : r ≠ 0)
    (s : ∀ y ∈ A, y/r ∈ Icc (0:ℝ) 1) : ∃ F, UniformSeries (powers u) F A := by
  rw [theorem_6_4_4]
  intro ε he
  obtain ⟨N,k⟩ := Metric.cauchySeq_iff.mp h _ (half_pos he)
  refine ⟨N,fun m hm n hn y hy => ?_⟩
  have p := s y hy
  have w : ∀ j ≥ m, |∑ i ∈ Finset.Ico m j, u i*r^i| ≤ ε/2 := by
    intro j hj
    rw [Finset.sum_Ico_eq_sub _ hj,← Real.dist_eq]
    exact (k j (hm.trans hj) m hm).le
  have q : Antitone (fun i : ℕ => (y/r)^i) := fun _ _ l => pow_le_pow_of_le_one p.1 p.2 l
  have t := abelTail hn (half_pos he).le w q (fun i => pow_nonneg p.1 i)
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  refine le_trans ?_ (t.trans (mul_le_of_le_one_right (half_pos he).le (pow_le_one₀ p.1 p.2)))
  apply le_of_eq; congr 1; apply Finset.sum_congr rfl
  intro i _; rw [powers,div_pow]; field_simp

theorem theorem_6_5_4 (h : Converges u r) (p : 0 < r) : ∃ F, UniformSeries (powers u) F (Icc 0 r) :=
  radialCauchy h p.ne' fun _ hy => ⟨div_nonneg hy.1 p.le,(div_le_one p).mpr hy.2⟩
abbrev AbelUniform := @theorem_6_5_4

theorem theorem_6_5_4_left (h : Converges u r) (p : r < 0) : ∃ F, UniformSeries (powers u) F (Icc r 0) :=
  radialCauchy h p.ne fun _ hy => ⟨div_nonneg_of_nonpos hy.2 p.le,
    (div_le_iff_of_neg p).mpr (by simpa using hy.1)⟩
abbrev AbelNegative := @theorem_6_5_4_left

theorem theorem_6_5_5 (k : IsCompact A) (h : ∀ y ∈ A, Converges u y) : ∃ F, UniformSeries (powers u) F A := by
  unfold UniformSeries
  rw [theorem_6_2_5,Metric.uniformCauchySeqOn_iff]
  intro ε he
  by_cases ne : A.Nonempty
  · obtain ⟨l,hl,lo⟩ := k.exists_isMinOn ne continuousOn_id
    obtain ⟨z,hz,hi⟩ := k.exists_isMaxOn ne continuousOn_id
    have left : ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ y ∈ A, y ≤ 0 →
        dist (partialSum (powers u) m y) (partialSum (powers u) n y) < ε := by
      rcases lt_trichotomy l 0 with p|p|p
      · obtain ⟨N,t⟩ := Metric.uniformCauchySeqOn_iff.mp
          (theorem_6_2_5.mp (theorem_6_5_4_left (h l hl) p)) ε he
        exact ⟨N,fun m hm n hn y hy q => t m hm n hn y ⟨lo hy,q⟩⟩
      · obtain ⟨N,t⟩ := Metric.cauchySeq_iff.mp (h l hl) ε he
        exact ⟨N,fun m hm n hn y hy q => by rw [le_antisymm (q.trans p.ge) (lo hy)]; exact t m hm n hn⟩
      exact ⟨0,fun _ _ _ _ _ hy q => (p.not_ge ((show l ≤ _ from lo hy).trans q)).elim⟩
    obtain ⟨N,t⟩ := left
    by_cases p : 0 < z
    · obtain ⟨K,w⟩ := Metric.uniformCauchySeqOn_iff.mp (theorem_6_2_5.mp (theorem_6_5_4 (h z hz) p)) ε he
      refine ⟨max N K,fun m hm n hn y hy => ?_⟩
      obtain ⟨i,j⟩ := max_le_iff.mp hm
      obtain ⟨v,o⟩ := max_le_iff.mp hn
      exact (le_total y 0).elim (t m i n v y hy) fun q => w m j n o y ⟨q,hi hy⟩
    exact ⟨N,fun m hm n hn y hy => t m hm n hn y hy ((show y ≤ z from hi hy).trans (le_of_not_gt p))⟩
  exact ⟨0,fun _ _ _ _ y hy => (ne ⟨y,hy⟩).elim⟩
abbrev CompactPowerConvergence := @theorem_6_5_5

end Abbott.UnderstandingAnalysis.Chapter06
