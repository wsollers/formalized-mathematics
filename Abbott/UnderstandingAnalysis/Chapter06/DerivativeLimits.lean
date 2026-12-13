import Abbott.UnderstandingAnalysis.Chapter06.Uniform
import Abbott.UnderstandingAnalysis.Chapter05.MeanValue

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Chapter05
theorem differenceBound (d : ∀ n, OnInterval (f n) (g n) A) (k : Convex ℝ A)
    {m n : ℕ} {ε y : ℝ} (h : ∀ z ∈ A, dist (g m z) (g n z) < ε)
    (hx : x ∈ A) (hy : y ∈ A) :
    |(f m y-f n y)-(f m x-f n x)| ≤ ε*|y-x| := by
  simp only [Real.dist_eq] at h
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using
    k.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f m-f n) (f' := g m-g n)
      (fun z hz => (d m z hz).sub (d n z hz))
      (C := ε) (fun z hz => by simpa [Real.norm_eq_abs] using (h z hz).le) hx hy

theorem theorem_6_3_1 (k : Convex ℝ A) (d : ∀ n, OnInterval (f n) (g n) A)
    (h : Pointwise f F A) (u : TendstoUniformlyOn g G atTop A) : OnInterval F G A := by
  intro y hy
  rw [definition_5_2_1,Metric.tendsto_nhds]
  intro ε he
  have p : 0 < ε/3 := by positivity
  obtain ⟨N,q⟩ := Metric.uniformCauchySeqOn_iff.mp u.uniformCauchySeqOn _ p
  obtain ⟨n,hn,r⟩ := ((eventually_ge_atTop N).and (Metric.tendstoUniformlyOn_iff.mp u _ p)).exists
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp (definition_5_2_1.mp (d n y hy)) _ p]
    with z hz w
  have l : |(F z-f n z)-(F y-f n y)| ≤ ε/3*|z-y| :=
    le_of_tendsto (((h z hz.1).sub_const (f n z)).sub ((h y hy).sub_const (f n y))).abs
      (eventually_atTop.mpr ⟨N,fun m hm => differenceBound d k (q m hm n hn) hy hz.1⟩)
  have a : dist ((F z-F y)/(z-y)) ((f n z-f n y)/(z-y)) ≤ ε/3 := by
    rw [Real.dist_eq,← sub_div,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (show z ≠ y from hz.2)))]
    convert! l using 2; ring
  linarith [dist_triangle ((F z-F y)/(z-y)) ((f n z-f n y)/(z-y)) (G y),
    dist_triangle_right ((f n z-f n y)/(z-y)) (G y) (g n y),r y hy]
abbrev DifferentiableLimit := @theorem_6_3_1

theorem exercise_6_3_7 (d : ∀ n, OnInterval (f n) (g n) (Icc a b)) (hc : c ∈ Icc a b)
    {m n : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ z ∈ Icc a b, dist (g m z) (g n z) < ε) (hx : x ∈ Icc a b) :
    dist (f m x) (f n x) ≤ ε*(b-a)+dist (f m c) (f n c) := by
  have u := differenceBound d (convex_Icc _ _) h hc hx
  have v : |x-c| ≤ b-a := abs_le.mpr (by constructor <;> linarith [hc.1,hc.2,hx.1,hx.2])
  rw [Real.dist_eq,Real.dist_eq]
  have w := abs_add_le ((f m x-f n x)-(f m c-f n c)) (f m c-f n c)
  rw [sub_add_cancel] at w
  exact w.trans (add_le_add_left (u.trans (mul_le_mul_of_nonneg_left v he)) _)
abbrev AnchorEstimate := @exercise_6_3_7

theorem theorem_6_3_2 (d : ∀ n, OnInterval (f n) (g n) (Icc a b)) (hc : c ∈ Icc a b)
    (h : CauchySeq (fun n => f n c)) (u : UniformCauchySeqOn g atTop (Icc a b)) :
    ∃ F, TendstoUniformlyOn f F atTop (Icc a b) := by
  rw [theorem_6_2_5,Metric.uniformCauchySeqOn_iff]
  intro ε he
  have p : 0 < b-a+1 := by linarith [hc.1,hc.2]
  obtain ⟨N,q⟩ := Metric.uniformCauchySeqOn_iff.mp u (ε/2/(b-a+1)) (by positivity)
  obtain ⟨K,r⟩ := Metric.cauchySeq_iff.mp h _ (half_pos he)
  refine ⟨max N K,fun m hm n hn y hy => ?_⟩
  obtain ⟨i,j⟩ := max_le_iff.mp hm
  obtain ⟨l,o⟩ := max_le_iff.mp hn
  refine (exercise_6_3_7 d hc (by positivity) (q m i n l) hy).trans_lt ?_
  have s := r m j n o
  have t : ε/2/(b-a+1)*(b-a) < ε/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ p]; linarith
  linarith
abbrev SingleAnchor := @theorem_6_3_2

theorem theorem_6_3_3 (d : ∀ n, OnInterval (f n) (g n) (Icc a b)) (hc : c ∈ Icc a b)
    (h : CauchySeq (fun n => f n c)) (u : TendstoUniformlyOn g G atTop (Icc a b)) :
    ∃ F, TendstoUniformlyOn f F atTop (Icc a b) ∧ OnInterval F G (Icc a b) := by
  obtain ⟨L,l⟩ := theorem_6_3_2 d hc h u.uniformCauchySeqOn
  exact ⟨L,l,theorem_6_3_1 (convex_Icc _ _) d (fun _ hx => l.tendsto_at hx) u⟩
abbrev StrongDerivativeLimit := @theorem_6_3_3

theorem exercise_6_3_6_c (d : ∀ n, OnInterval (f n) (g n) univ) (h : TendstoUniformlyOn f F atTop univ)
    (u : TendstoUniformlyOn g G atTop univ) : Differentiable ℝ F :=
  fun y => (hasDerivWithinAt_univ.mp (theorem_6_3_1 convex_univ d
    (fun _ hx => h.tendsto_at hx) u y trivial)).differentiableAt
abbrev ImpossibleUniformPair := @exercise_6_3_6_c

end Abbott.UnderstandingAnalysis.Chapter06
