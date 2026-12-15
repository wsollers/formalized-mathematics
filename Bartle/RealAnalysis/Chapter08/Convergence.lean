import Bartle.RealAnalysis.Chapter03.Subsequences
import Bartle.RealAnalysis.Chapter05.Extrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Chapter03
open scoped Classical

abbrev Family := ℕ → ℝ → ℝ
abbrev B := Chapter05.Bounded
variable {A D : Set ℝ} {F G : Family} {f g : ℝ → ℝ} {x e : ℝ}

abbrev p239_l35 (F : Family) (x : ℝ) : SeqR := fun n => F n x
abbrev EvaluationSequence := @p239_l35

def p239_l41 (A : Set ℝ) (F : Family) := {x ∈ A | ∃ y, Lim (p239_l35 F x) y}
abbrev ConvergenceSet := @p239_l41

def definition_8_1_1 (F : Family) (f : ℝ → ℝ) (D : Set ℝ) :=
  ∀ x ∈ D, Lim (p239_l35 F x) (f x)
abbrev Pointwise := @definition_8_1_1

theorem p239_l54 (F : Family) (A : Set ℝ) :
    ∃ f, Pointwise F f (ConvergenceSet A F) ∧
      ∀ D ⊆ A, ∀ g, Pointwise F g D → D ⊆ ConvergenceSet A F ∧ EqOn f g D := by
  have h : ∀ x ∈ ConvergenceSet A F, ∃ y, Lim (p239_l35 F x) y := fun _ hx => hx.2
  choose! f hf using h
  refine ⟨f,hf,fun D d g hg => ?_⟩
  have s : D ⊆ ConvergenceSet A F := fun x hx => ⟨d hx,_,hg x hx⟩
  exact ⟨s,fun x hx => tendsto_nhds_unique (hf x (s hx)) (hg x hx)⟩
abbrev MaximalPointwiseLimit := @p239_l54

theorem lemma_8_1_3 : Pointwise F f D ↔
    ∀ ε > 0, ∀ x ∈ D, ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K, |F n x - f x| < ε :=
  ⟨fun h ε p x hx => definition_3_1_3.mp (h x hx) ε p,
   fun h x hx => definition_3_1_3.mpr fun ε p => h ε p x hx⟩
abbrev PointDependentCutoff := @lemma_8_1_3

abbrev definition_8_1_4 (F : Family) (f : ℝ → ℝ) (D : Set ℝ) :=
  TendstoUniformlyOn F f atTop D
abbrev UniformLimit := @definition_8_1_4

theorem p241_l60 : UniformLimit F f D ↔
    ∀ ε > 0, ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K, ∀ x ∈ D, |F n x - f x| < ε := by
  unfold UniformLimit definition_8_1_4
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε p
    obtain ⟨k,hk⟩ := eventually_atTop.1 (h ε p)
    refine ⟨max k 1,le_max_right _ _,fun n hn x hx => ?_⟩
    rw [abs_sub_comm,← Real.dist_eq]
    exact hk n ((le_max_left _ _).trans hn) x hx
  · intro h ε p
    obtain ⟨k,_,hk⟩ := h ε p
    exact eventually_atTop.2 ⟨k,fun n hn x hx => by
      rw [Real.dist_eq,abs_sub_comm]; exact hk n hn x hx⟩
abbrev CommonCutoff := @p241_l60

theorem p242_l08 (h : UniformLimit F f D) : Pointwise F f D :=
  fun _ hx => h.tendsto_at hx
abbrev UniformImpliesPointwise := @p242_l08

theorem majorize {v : SeqR} (h : Lim v 0)
    (w : ∀ᶠ n in atTop, ∀ x ∈ D, |F n x - f x| ≤ v n) : UniformLimit F f D := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε p
  filter_upwards [w,h.eventually (gt_mem_nhds p)] with n hn l x hx
  rw [Real.dist_eq,abs_sub_comm]
  exact (hn x hx).trans_lt l

theorem lemma_8_1_5 : ¬ UniformLimit F f D ↔ ∃ ε > 0, ∃ u : ℕ → ℕ,
    StrictMono u ∧ ∃ y : SeqR, ∀ k ≥ 1, y k ∈ D ∧ ε ≤ |F (u k) (y k) - f (y k)| := by
  rw [p241_l60]
  constructor
  · intro h
    push Not at h
    obtain ⟨ε,p,q⟩ := h
    obtain ⟨u,m,r⟩ := Nat.exists_strictMono_subsequence
      (P := fun n => ∃ x ∈ D, ε ≤ |F n x - f x|) (fun k => q (k+1) (by omega))
    choose y hy using r
    exact ⟨ε,p,u,m,y,fun k _ => hy k⟩
  · rintro ⟨ε,p,u,m,y,h⟩ l
    obtain ⟨k,hk,r⟩ := l ε p
    exact (r _ (m.id_le k) _ (h k hk).1).not_ge (h k hk).2
abbrev MovingPointCriterion := @lemma_8_1_5

theorem moving (p : 0 < e) (y : SeqR)
    (h : ∀ n ≥ 1, y n ∈ D ∧ e ≤ |F n (y n) - f (y n)|) : ¬ UniformLimit F f D :=
  lemma_8_1_5.mpr ⟨e,p,id,strictMono_id,y,h⟩

theorem example_8_1_2_a : Pointwise (fun n x => x/n) (fun _ => 0) univ :=
  fun x _ => exercise_3_1_4 x
abbrev ShrinkingLines := @example_8_1_2_a

theorem figure_8_1_1 (x : ℝ) (h : 0 < x) :
    0 < x/3 ∧ x/3 < x/2 ∧ x/2 < x ∧ ∀ n : ℕ, -x/n = -(x/n) :=
  ⟨by linarith,by linarith,by linarith,fun _ => neg_div _ _⟩
abbrev ShrinkingLineOrder := @figure_8_1_1

def tip (x : ℝ) := if x = 1 then (1:ℝ) else 0
abbrev powers : Family := fun n x => x^n

theorem example_8_1_2_b : Pointwise powers tip (Ioc (-1) 1) ∧
    ConvergenceSet univ powers = Ioc (-1) 1 ∧
    ∀ x : ℝ, 1 < |x| → Tendsto (fun n : ℕ => |x^n|) atTop atTop := by
  have P : Pointwise powers tip (Ioc (-1) 1) := by
    intro x hx
    rcases hx.2.eq_or_lt with h|h
    · subst x
      change Tendsto (fun n : ℕ => (1:ℝ)^n) atTop (𝓝 (tip 1))
      simp [tip]
    rw [tip,if_neg h.ne]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨hx.1,h⟩)
  have E (x : ℝ) (h : 1 < |x|) : Tendsto (fun n : ℕ => |x^n|) atTop atTop := by
    simp_rw [abs_pow]; exact tendsto_pow_atTop_atTop_of_one_lt h
  refine ⟨P,Set.Subset.antisymm ?_ (fun x hx => ⟨mem_univ _,_,P x hx⟩),E⟩
  rintro x ⟨_,y,h⟩
  have l : |x| ≤ 1 := by
    by_contra! b
    obtain ⟨n,hn,hk⟩ := ((h.abs.eventually (gt_mem_nhds (show |y| < |y|+1 by linarith))).and
      ((E x b).eventually (eventually_ge_atTop (|y|+1)))).exists
    exact (show |x^n| < |y|+1 from hn).not_ge hk
  have a := abs_le.mp l
  refine ⟨lt_of_le_of_ne a.1 ?_,a.2⟩
  rintro rfl
  exact example_3_2_8_b.2 ⟨y,h⟩
abbrev ExactPowerDomain := @example_8_1_2_b

theorem figure_8_1_2 (h : x ∈ Ioo (0:ℝ) 1) :
    x^3 < x^2 ∧ x^2 < x ∧ (-x)^2 = x^2 ∧ (-x)^3 = -x^3 ∧ tip 1 = 1 := by
  have q : x^2 < x := by nlinarith [h.1,h.2]
  exact ⟨by nlinarith [mul_lt_mul_of_pos_right q h.1],q,by ring,by ring,by simp [tip]⟩
abbrev FirstPowerGraphs := @figure_8_1_2

abbrev parabola : Family := fun n x => (x^2+n*x)/n
theorem figure_8_1_3 (n : ℕ) (p : 1 ≤ n) (x : ℝ) :
    parabola n x = x+x^2/n ∧ parabola n (-(n:ℝ)) = 0 ∧ parabola n 0 = 0 ∧
      x ≤ parabola n x := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have t : parabola n x = x+x^2/n := by unfold parabola; field_simp; ring
  exact ⟨t,by simp [parabola] <;> ring <;> simp,by simp [parabola],by rw [t]; simp [show 0 ≤ x^2/n by positivity]⟩
abbrev ParabolaAboveTangent := @figure_8_1_3

theorem example_8_1_2_c : Pointwise parabola id univ := by
  intro x _
  have h := (exercise_3_1_4 (x^2)).const_add x
  rw [add_zero] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun n p => (figure_8_1_3 n p x).1.symm)
abbrev PointwiseParabolas := @example_8_1_2_c

abbrev wave : Family := fun n x => 1/(n:ℝ)*Real.sin (n*x+n)
theorem figure_8_1_4 (n : ℕ) (x : ℝ) : |wave n x| ≤ 1/n ∧ wave n (-1) = 0 := by
  unfold wave
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 1/(n:ℝ) by positivity)]
  exact ⟨mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _),by simp⟩
abbrev WaveEnvelope := @figure_8_1_4

theorem example_8_1_2_d : Pointwise wave (fun _ => 0) univ ∧ UniformLimit wave (fun _ => 0) univ := by
  suffices h : UniformLimit wave (fun _ => 0) univ from ⟨p242_l08 h,h⟩
  exact majorize example_3_1_6_a (Eventually.of_forall fun n x _ => by
    rw [sub_zero]; exact (figure_8_1_4 n x).1)
abbrev SimultaneousWaveDecay := @example_8_1_2_d

theorem example_8_1_6_a : ¬ UniformLimit (fun n x => x/n) (fun _ => 0) univ := by
  apply moving one_pos (fun n => n)
  intro n hn
  simp [show n ≠ 0 by omega]
abbrev LinesEscapeAtIndex := @example_8_1_6_a

def halfRoot (n : ℕ) := Real.exp (Real.log (1/2) / n)
theorem halfRoot_spec (n : ℕ) (p : 1 ≤ n) :
    halfRoot n ∈ Ioo (0:ℝ) 1 ∧ halfRoot n ^ n = 1/2 ∧
      halfRoot n = (1/2:ℝ) ^ (1/(n:ℝ)) ∧ halfRoot n = (2:ℝ) ^ (-1/(n:ℝ)) := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold halfRoot
  refine ⟨⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (Real.log_neg (by norm_num) (by norm_num)) h)⟩,?_,?_,?_⟩
  · rw [← Real.exp_nat_mul,mul_div_cancel₀ _ h.ne',Real.exp_log (by norm_num)]
  · rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  · rw [Real.rpow_def_of_pos (by norm_num),Real.log_div one_ne_zero (by norm_num),Real.log_one]
    congr 1; ring

theorem example_8_1_6_b {D : Set ℝ} (s : Ioo 0 1 ⊆ D) : ¬ UniformLimit powers tip D := by
  apply moving (show (0:ℝ) < 1/2 by norm_num) halfRoot
  intro n p
  obtain ⟨a,b,_⟩ := halfRoot_spec n p
  exact ⟨s a,by norm_num [powers,tip,a.2.ne,b]⟩
abbrev PowerHalfHeightObstruction := @example_8_1_6_b

theorem example_8_1_6_c : ¬ UniformLimit parabola id univ := by
  apply moving one_pos (fun n => -(n:ℝ))
  intro n p
  rw [(figure_8_1_3 n p 0).2.1]
  simp only [mem_univ,true_and,id,sub_neg_eq_add,zero_add,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast p
abbrev ParabolaMovingZero := @example_8_1_6_c

end
end Bartle.RealAnalysis.Chapter08
