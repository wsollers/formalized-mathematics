import Abbott.UnderstandingAnalysis.Chapter05.Variants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Module.Cardinality

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

open Real
variable {b : ℝ}

-- The sum goes to zero at each fixed translate of the rescaled argument.
def NullSeries (F : ℕ → ℝ → ℤ → ℝ) :=
  (∀ n t, Summable (F n t)) ∧ ∀ t, Tendsto (fun n => ∑' k, F n t k) atTop (𝓝 0)

variable {F H : ℕ → ℝ → ℤ → ℝ}
theorem nullSubMul (h : NullSeries F) (g : NullSeries H) (c : ℝ) :
    NullSeries (fun n t k => F n t k-c*H n t k) := by
  refine ⟨fun n t => (h.1 n t).sub ((g.1 n t).mul_left c),fun t => ?_⟩
  simp_rw [(h.1 _ _).tsum_sub ((g.1 _ _).mul_left c),tsum_mul_left]
  simpa using (h.2 t).sub ((g.2 t).const_mul c)

theorem nullShift (h : NullSeries F) (s : ℝ)
    (e : ∀ n t k, F n (t+s) k + F n (t-s) k = 2*cos (b^k*s)*F n t k) :
    NullSeries (fun n t k => (cos (b^k*s)-cos s)*F n t k) := by
  have u : NullSeries (fun n t k => cos (b^k*s)*F n t k) := by
    have r : (fun n t k => cos (b^k*s)*F n t k) =
        (fun n t k => (F n (t+s) k+F n (t-s) k)/2) := by
      funext n t k; rw [e]; ring
    rw [r]
    refine ⟨fun n t => ((h.1 n _).add (h.1 n _)).div_const _,fun t => ?_⟩
    simp_rw [tsum_div_const,(h.1 _ _).tsum_add (h.1 _ _)]
    simpa using ((h.2 (t+s)).add (h.2 (t-s))).div_const 2
  simpa only [sub_mul] using (nullSubMul u) h (cos s)

theorem separatingStep (hb : 1 < b) : ∃ s : ℝ, ∀ k : ℤ, k ≠ 0 → cos (b^k*s) ≠ cos s := by
  let bad := fun p : ℤ × ℤ => 2*p.2*π/(1-b^p.1)
  let more := fun p : ℤ × ℤ => 2*p.2*π/(1+b^p.1)
  obtain ⟨s,hs⟩ := (((countable_range bad).union (countable_range more)).dense_compl ℝ).nonempty
  refine ⟨s,fun k hk e => hs ?_⟩
  have hn : b^k ≠ 1 := by simpa using (zpow_right_strictMono₀ hb).injective.ne hk
  have h : 0 < b := by linarith
  obtain ⟨j,hj|hj⟩ := Real.cos_eq_cos_iff.mp e
  · exact Or.inl ⟨(k,j), (div_eq_iff (sub_ne_zero.mpr hn.symm)).mpr (by dsimp; linarith)⟩
  exact Or.inr ⟨(k,j), (div_eq_iff (by positivity : 1+b^k ≠ 0)).mpr (by dsimp; linarith)⟩

-- A polynomial in symmetric translations fixes the central frequency
-- and contracts every other frequency. Iterating isolates one term.
theorem isolateFrequency (hb : 1 < b) (h : NullSeries F)
    (e : ∀ s : ℝ, ∀ n t k, F n (t+s) k + F n (t-s) k = 2*cos (b^k*s)*F n t k)
    {M : ℤ → ℝ} (hm : Summable M) (bound : ∀ n t k, |F n t k| ≤ M k) (t : ℝ) :
    Tendsto (fun n => F n t 0) atTop (𝓝 0) := by
  obtain ⟨s,hs⟩ := separatingStep hb
  let v := fun k : ℤ => cos (b^k*s)-cos s
  let w := fun k : ℤ => 1-1/4*v k^2
  have hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1 := by
    intro k
    have p : -2 ≤ v k ∧ v k ≤ 2 := by
      unfold v; constructor <;> linarith [neg_one_le_cos (b^k*s),cos_le_one (b^k*s),
        neg_one_le_cos s,cos_le_one s]
    unfold w; constructor <;> nlinarith [p.1,p.2]
  have step (u : ℤ → ℝ) (hu : NullSeries (fun n t k => u k*F n t k)) :
      NullSeries (fun n t k => v k*(u k*F n t k)) := by
    apply nullShift (b := b) hu s
    intro n r k
    rw [← mul_add,e]; ring
  have it (j : ℕ) : NullSeries (fun n t k => w k^j*F n t k) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have a := step _ ih
      have d : NullSeries (fun n t k => (v k*w k^j)*F n t k) := by simpa only [mul_assoc] using a
      have z := (nullSubMul ih) (step _ d) (1/4)
      convert! z using 1
      funext n r k
      rw [pow_succ,show w k = 1-1/4*v k^2 from rfl]; ring
  let U := fun j : ℕ => fun k : ℤ => if k = 0 then 0 else w k^j*M k
  have su (j : ℕ) (k : ℤ) : ‖U j k‖ ≤ M k := by
    have m := (abs_nonneg _).trans (bound 0 t k)
    rw [Real.norm_eq_abs]; unfold U
    split
    · simpa using m
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (hw k).1 _) m)]
    exact mul_le_of_le_one_left m (pow_le_one₀ (hw k).1 (hw k).2)
  have lim : Tendsto (fun j => ∑' k, U j k) atTop (𝓝 0) := by
    have l (k : ℤ) : Tendsto (fun j => U j k) atTop (𝓝 0) := by
      by_cases p : k = 0
      · simp [p,U]
      have q : w k < 1 := sub_lt_self _ (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hs k p))))
      simpa [U,p] using (tendsto_pow_atTop_nhds_zero_of_lt_one (hw k).1 q).mul_const (M k)
    simpa using tendsto_tsum_of_dominated_convergence hm l (Eventually.of_forall su)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨j,hj⟩ := (lim.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [Metric.tendsto_nhds.mp ((it j).2 t) (ε/2) (half_pos he)] with n hn
  let G := fun k : ℤ => if k = 0 then F n t 0 else 0
  have sg : Summable G := summable_of_ne_finset_zero (s := {0}) (by simp [G]; aesop)
  have eq : ∑' k, G k = F n t 0 := by simp [G]
  have le : ‖(∑' k, (w k^j*F n t k))-F n t 0‖ ≤ ∑' k, U j k := by
    rw [← eq,← ((it j).1 n t).tsum_sub sg]
    have sm := (((it j).1 n t).sub sg).norm
    refine (norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_tsum ?_ (hm.of_norm_bounded (su j)))
    · intro k
      by_cases p : k = 0
      · simp [p,G,U,w,v]
      simp only [U,G,if_neg p,sub_zero,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (hw k).1 j)]
      exact mul_le_mul_of_nonneg_left (bound n t k) (pow_nonneg (hw k).1 _)
  rw [dist_zero_right] at hn ⊢
  rw [norm_sub_rev] at le
  exact (norm_le_norm_add_norm_sub' _ (∑' k, w k^j*F n t k)).trans_lt (by linarith)

end Abbott.UnderstandingAnalysis.Chapter05
