import Abbott.UnderstandingAnalysis.Chapter02.ShuffledSequences

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

abbrev DoubleLimit (a : ℕ+ → ℕ+ → ℝ) (L : ℝ) :=
  Tendsto (fun p : ℕ+ × ℕ+ => a p.1 p.2) atTop (𝓝 L)

theorem definition_P068L028 (a : ℕ+ → ℕ+ → ℝ) (L : ℝ) : DoubleLimit a L ↔
    ∀ ε>0, ∃ N : ℕ+, ∀ m≥N, ∀ n≥N, |a m n-L| < ε := by
  rw [DoubleLimit,Metric.tendsto_atTop]
  simp only [Real.dist_eq]
  constructor
  · intro h ε hε
    obtain ⟨⟨M,N⟩,hMN⟩ := h ε hε
    exact ⟨max M N,fun m hm n hn => hMN (m,n) ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩⟩
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨(N,N),fun p hp => hN p.1 hp.1 p.2 hp.2⟩
abbrev JointDoubleLimitEpsilonDefinition := definition_P068L028

theorem DoubleLimitAlong (a : ℕ+ → ℕ+ → ℝ) (L : ℝ) (h : DoubleLimit a L)
    (f g : ℕ+ → ℕ+) (hf : ∀ n, n ≤ f n) (hg : ∀ n, n ≤ g n) :
    Tendsto (fun n => a (f n) (g n)) atTop (𝓝 L) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_P068L028 _ _).1 h ε hε
  exact ⟨N,fun n hn => hN (f n) (hn.trans (hf n)) (g n) (hn.trans (hg n))⟩

theorem exercise_2_3_13_d (a : ℕ+ → ℕ+ → ℝ) (b : ℕ+ → ℝ) (L : ℝ)
    (h : DoubleLimit a L) (hb : ∀ m, Tendsto (a m) atTop (𝓝 (b m))) :
    Tendsto b atTop (𝓝 L) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_P068L028 _ _).1 h (ε/2) (by positivity)
  refine ⟨N,fun m hm => ?_⟩
  have ht : Tendsto (fun n => |a m n-L|) atTop (𝓝 |b m-L|) := ((hb m).sub_const L).abs
  have he : ∀ᶠ n in atTop, |a m n-L| ≤ ε/2 := eventually_atTop.2 ⟨N,fun n hn => (hN m hm n hn).le⟩
  have hl := le_of_tendsto ht he
  linarith
abbrev JointLimitAgreesWithLimitOfRowLimits := exercise_2_3_13_d

theorem DoubleLimitSwap (a : ℕ+ → ℕ+ → ℝ) (L : ℝ) (h : DoubleLimit a L) :
    DoubleLimit (fun m n => a n m) L := by
  rw [definition_P068L028] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  exact ⟨N,fun m hm n hn => hN n hn m hm⟩

theorem exercise_2_3_13_e (a : ℕ+ → ℕ+ → ℝ) (b c : ℕ+ → ℝ) (L B C : ℝ)
    (h : DoubleLimit a L) (hb : ∀ m, Tendsto (a m) atTop (𝓝 (b m)))
    (hc : ∀ n, Tendsto (fun m => a m n) atTop (𝓝 (c n)))
    (hB : Tendsto b atTop (𝓝 B)) (hC : Tendsto c atTop (𝓝 C)) : B=L ∧ C=L := by
  exact ⟨tendsto_nhds_unique hB (exercise_2_3_13_d a b L h hb),
    tendsto_nhds_unique hC (exercise_2_3_13_d (fun m n => a n m) c L (DoubleLimitSwap a L h) hc)⟩
abbrev ExistingJointAndIteratedLimitsAllAgree := exercise_2_3_13_e

theorem ReciprocalSumLimit (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ+ => 1/(c+(n:ℝ))) atTop (𝓝 0) := by
  have hf : (fun n : ℕ+ => 1/(c+(n:ℝ))) = (fun n : ℕ+ => (1/(n:ℝ))/(1+c*(1/(n:ℝ)))) := by
    funext n
    have hp : (0:ℝ)<n := by positivity
    field_simp
    ring
  rw [hf]
  convert PositiveReciprocalTendstoZero.div ((PositiveReciprocalTendstoZero.const_mul c).const_add 1) (by norm_num) using 1 <;> norm_num <;> rfl

theorem RatioNumeratorFixedLimit (m : ℕ+) :
    Tendsto (fun n : ℕ+ => (m:ℝ)/((m:ℝ)+(n:ℝ))) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,one_mul,mul_zero] using (ReciprocalSumLimit (m:ℝ) (by positivity)).const_mul (m:ℝ)

theorem RatioDenominatorFixedLimit (n : ℕ+) :
    Tendsto (fun m : ℕ+ => (m:ℝ)/((m:ℝ)+(n:ℝ))) atTop (𝓝 1) := by
  have hf : (fun m : ℕ+ => (m:ℝ)/((m:ℝ)+(n:ℝ))) =
      (fun m : ℕ+ => 1-(n:ℝ)/((n:ℝ)+(m:ℝ))) := by
    funext m
    have hp : (m:ℝ)+(n:ℝ)≠0 := by positivity
    field_simp
    ring
  rw [hf]
  simpa using (RatioNumeratorFixedLimit n).const_sub 1

theorem exercise_2_3_13_a :
    (∀ n : ℕ+, Tendsto (fun m : ℕ+ => (m:ℝ)/((m:ℝ)+(n:ℝ))) atTop (𝓝 1)) ∧
    Tendsto (fun _ : ℕ+ => (1:ℝ)) atTop (𝓝 1) ∧
    (∀ m : ℕ+, Tendsto (fun n : ℕ+ => (m:ℝ)/((m:ℝ)+(n:ℝ))) atTop (𝓝 0)) ∧
    Tendsto (fun _ : ℕ+ => (0:ℝ)) atTop (𝓝 0) :=
  ⟨RatioDenominatorFixedLimit,tendsto_const_nhds,RatioNumeratorFixedLimit,tendsto_const_nhds⟩
abbrev IteratedRatioLimitsDependOnOrder := exercise_2_3_13_a

theorem exercise_2_3_13_b_i : DoubleLimit (fun m n => 1/((m:ℝ)+(n:ℝ))) 0 ∧
    (∀ m : ℕ+, Tendsto (fun n : ℕ+ => 1/((m:ℝ)+(n:ℝ))) atTop (𝓝 0)) ∧
    (∀ n : ℕ+, Tendsto (fun m : ℕ+ => 1/((m:ℝ)+(n:ℝ))) atTop (𝓝 0)) ∧
    Tendsto (fun _ : ℕ+ => (0:ℝ)) atTop (𝓝 0) := by
  refine ⟨?_,fun m => ReciprocalSumLimit _ (by positivity),fun n => ?_,tendsto_const_nhds⟩
  · rw [definition_P068L028]
    intro ε hε
    obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 PositiveReciprocalTendstoZero ε hε
    refine ⟨N,fun m hm n _ => ?_⟩
    rw [sub_zero,abs_of_pos (by positivity)]
    apply (one_div_le_one_div_of_le (by positivity : (0:ℝ)<m) (le_add_of_nonneg_right (by positivity))).trans_lt
    simpa using hN m hm
  · simpa only [add_comm] using ReciprocalSumLimit (n:ℝ) (by positivity)
abbrev ReciprocalDoubleArrayHasEqualJointAndIteratedLimits := exercise_2_3_13_b_i

end Abbott.UnderstandingAnalysis.Chapter02
