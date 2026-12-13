import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Selection

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

theorem helper_helly_local (M : ∀ n, Monotone (u n))
    (T : ∀ q : ℚ, Tendsto (fun n => u n q) atTop (𝓝 (f q))) (C : ContinuousAt f x)
    {ε : ℝ} (p : 0 < ε) :
    ∃ s ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ s, dist (f y) (u n y) < ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨δ,d,R⟩ := Metric.continuousAt_iff.mp C _ e
  obtain ⟨a,i,j⟩ := exists_rat_btwn (sub_lt_self x d)
  obtain ⟨b,k,l⟩ := exists_rat_btwn (lt_add_of_pos_right x d)
  have A := R (x := (a:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have B := R (x := (b:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  refine ⟨Ioo (a:ℝ) b,Ioo_mem_nhds j k,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (T a) _ e,Metric.tendsto_nhds.mp (T b) _ e] with n h g y hy
  have W := R (x := y) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2])
  rw [Real.dist_eq,abs_lt] at A B W h g ⊢
  constructor <;> linarith [M n hy.1.le,M n hy.2.le]
noncomputable abbrev LocalUniformControlAtHellyContinuityPoints := @helper_helly_local

theorem exercise_7_13 (M : ∀ n, Monotone (u n)) (B : ∀ n x, u n x ∈ Icc (0:ℝ) 1) :
    ∃ (k : ℕ → ℕ) (f : ℝ → ℝ), StrictMono k ∧ Monotone f ∧
      PointwiseLimit (fun n => u (k n)) f univ := by
  have H : PointwiseBounded u := fun x => ⟨2,fun n => by
    rw [Real.norm_eq_abs,abs_of_nonneg (B n x).1]; linarith [(B n x).2]⟩
  obtain ⟨k,K,T⟩ := countable_restriction H (countable_range ((↑) : ℚ → ℝ))
  let g := fun t => limsup (fun n => u (k n) t) atTop
  have A : Monotone g := by
    intro x y l
    have L : IsBoundedUnder (· ≥ ·) atTop (fun n => u (k n) x) :=
      ⟨0,show ∀ᶠ n in atTop, 0 ≤ u (k n) x from Eventually.of_forall fun n => (B (k n) x).1⟩
    exact limsup_le_limsup (Eventually.of_forall fun n => M (k n) l)
      L.isCoboundedUnder_le ⟨1,show ∀ᶠ n in atTop, u (k n) y ≤ 1 from Eventually.of_forall fun n => (B (k n) y).2⟩
  have P (q : ℚ) : Tendsto (fun n => u (k n) q) atTop (𝓝 (g q)) := by
    obtain ⟨z,Z⟩ := T q ⟨q,rfl⟩
    unfold g; rw [Z.limsup_eq]; exact Z
  obtain ⟨j,J,V⟩ := countable_restriction (u := fun n => u (k n))
    (fun x => ⟨2,fun n => by
      rw [Real.norm_eq_abs,abs_of_nonneg (B (k n) x).1]; linarith [(B (k n) x).2]⟩)
    A.countable_not_continuousAt
  have R (x : ℝ) : ∃ y, Tendsto (fun n => u (k (j n)) x) atTop (𝓝 y) := by
    by_cases C : ContinuousAt g x
    · refine ⟨g x,?_⟩
      have U : Tendsto (fun n => u (k n) x) atTop (𝓝 (g x)) := by
        apply Metric.tendsto_nhds.mpr
        intro ε he
        obtain ⟨s,hs,W⟩ := helper_helly_local (fun n => M (k n)) P C he
        exact W.mono fun n hn => (dist_comm _ _).trans_lt (hn x (mem_of_mem_nhds hs))
      exact U.comp J.tendsto_atTop
    exact V x C
  choose f F using R
  exact ⟨k ∘ j,f,K.comp J,fun x y h => le_of_tendsto_of_tendsto
    (F x) (F y) (Eventually.of_forall fun n => M _ h),fun x _ => F x⟩
noncomputable abbrev HellySelection := @exercise_7_13

theorem exercise_7_13_compact (M : ∀ n, Monotone (u n)) (C : Continuous f)
    (T : PointwiseLimit u f univ) {K : Set ℝ} (h : IsCompact K) :
    TendstoUniformlyOn u f atTop K := by
  have H : TendstoLocallyUniformly u f atTop :=
    Metric.tendstoLocallyUniformly_iff.mpr fun _ p _ =>
      helper_helly_local M (fun q => T q trivial) C.continuousAt p
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact h).mp
    (H.tendstoLocallyUniformlyOn)
noncomputable abbrev CompactUniformConvergenceForContinuousHellyLimit := @exercise_7_13_compact

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
