import Abbott.UnderstandingAnalysis.Chapter05.Uniform
import Mathlib.Topology.UniformSpace.Dini

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
def Pointwise (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (A : Set ℝ) :=
  ∀ x ∈ A, Tendsto (fun n => f n x) atTop (𝓝 (F x))

theorem definition_6_2_1 : Pointwise f F A ↔ ∀ x ∈ A, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := Iff.rfl
abbrev PointwiseLimit := @definition_6_2_1

theorem definition_6_2_1_B : Pointwise f F A ↔ ∀ x ∈ A, ∀ ε > 0, ∃ N, ∀ n ≥ N, |f n x-F x| < ε := by
  simp only [Pointwise,Metric.tendsto_atTop,Real.dist_eq]
abbrev PointwiseEpsilon := @definition_6_2_1_B

theorem definition_6_2_3 : TendstoUniformlyOn f F atTop A ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, |f n x-F x| < ε := by
  simp only [Metric.tendstoUniformlyOn_iff,eventually_atTop,Real.dist_eq,abs_sub_comm (F _)]
abbrev UniformLimit := @definition_6_2_3

theorem theorem_6_2_5 : (∃ G, TendstoUniformlyOn f G atTop A) ↔ UniformCauchySeqOn f atTop A := by
  refine ⟨fun ⟨_,h⟩ => h.uniformCauchySeqOn,fun h => ?_⟩
  have p : ∀ x, ∃ y, x ∈ A → Tendsto (fun n => f n x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq hx)
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun ha => (hx ha).elim⟩
  choose G hG using p
  exact ⟨G,h.tendstoUniformlyOn_of_tendsto hG⟩
abbrev UniformCauchy := @theorem_6_2_5

theorem theorem_6_2_6 (h : TendstoUniformlyOn f F atTop A) (hx : x ∈ A)
    (hc : ∀ᶠ n in atTop, ContinuousWithinAt (f n) A x) : ContinuousWithinAt F A x := by
  apply continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt hx
  intro u hu
  obtain ⟨n,hn,p⟩ := (hc.and (h u hu)).exists
  exact ⟨A,self_mem_nhdsWithin,f n,hn,p⟩
abbrev ContinuousLimit := @theorem_6_2_6

theorem exercise_6_2_4 (h : Chapter05.UniformDerivative F G A) : ContinuousOn G A :=
  (Chapter05.exercise_5_2_8_b h).continuousOn
abbrev UniformDerivativeLimit := @exercise_6_2_4

theorem exercise_6_2_5 : (∃ G, TendstoUniformlyOn f G atTop A) ↔
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ A, |f m x-f n x| < ε := by
  simp only [theorem_6_2_5,Metric.uniformCauchySeqOn_iff,Real.dist_eq]
abbrev UniformCauchyEpsilon := @exercise_6_2_5

theorem exercise_6_2_6_a (h : TendstoUniformlyOn f F atTop A) (u : ∀ n, UniformContinuousOn (f n) A) :
    UniformContinuousOn F A := h.uniformContinuousOn (Eventually.of_forall u).frequently
abbrev UniformContinuityPreserved := @exercise_6_2_6_a

theorem exercise_6_2_6_b (h : TendstoUniformlyOn f F atTop A) (u : ∀ n, ∃ M, ∀ x ∈ A, |f n x| ≤ M) :
    ∃ M, ∀ x ∈ A, |F x| ≤ M := by
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one).exists
  obtain ⟨M,hM⟩ := u n
  refine ⟨1+M,fun x hx => ?_⟩
  exact (show |F x| ≤ |F x-f n x|+|f n x| by simpa using abs_add_le (F x-f n x) (f n x)).trans
    (add_le_add (by simpa [Real.dist_eq] using (hn x hx).le) (hM x hx))
abbrev BoundednessPreserved := @exercise_6_2_6_b

theorem exercise_6_2_9_a (h : TendstoUniformlyOn f F atTop A) (k : TendstoUniformlyOn g G atTop A) :
    TendstoUniformlyOn (fun n x => f n x+g n x) (fun x => F x+G x) atTop A := h.add k
abbrev UniformSum := @exercise_6_2_9_a

theorem exercise_6_2_11_a (h : Pointwise f F A) (m : ∀ x ∈ A, Monotone (fun n => f n x))
    (u : ContinuousOn F A) (v : ∀ n, ContinuousOn (f n) A) :
    (∀ n, ContinuousOn (fun x => F x-f n x) A) ∧ ∀ x ∈ A,
      Antitone (fun n => F x-f n x) ∧ Tendsto (fun n => F x-f n x) atTop (𝓝 0) ∧
      ∀ n, 0 ≤ F x-f n x :=
  ⟨fun n => u.sub (v n),fun x hx => ⟨fun _ _ p => sub_le_sub_left (m x hx p) _,
    by simpa using (h x hx).const_sub (F x),fun n => sub_nonneg.mpr
      (ge_of_tendsto (h x hx) (eventually_atTop.2 ⟨n,fun _ hn => m x hx hn⟩))⟩⟩
abbrev DiniDifferences := @exercise_6_2_11_a

theorem exercise_6_2_11_b (hA : IsCompact A) (h : Pointwise f F A) (m : ∀ x ∈ A, Monotone (fun n => f n x))
    (u : ContinuousOn F A) (v : ∀ n, ContinuousOn (f n) A) : TendstoUniformlyOn f F atTop A :=
  Monotone.tendstoUniformlyOn_of_forall_tendsto hA v m u h
abbrev Dini := @exercise_6_2_11_b

theorem byMajorant {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ x ∈ A, |f n x-F x| ≤ u n) : TendstoUniformlyOn f F atTop A := by
  rw [definition_6_2_3]
  intro ε he
  apply eventually_atTop.mp
  filter_upwards [h,hu.eventually (gt_mem_nhds he)] with n hn p using fun x hx => (hn x hx).trans_lt p
theorem overNat (r : ℝ) : Tendsto (fun n : ℕ => r/n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end Abbott.UnderstandingAnalysis.Chapter06
