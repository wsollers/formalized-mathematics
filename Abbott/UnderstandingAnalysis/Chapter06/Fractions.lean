import Abbott.UnderstandingAnalysis.Chapter06.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
noncomputable def frac (n : ℕ) (x : ℝ) := n*x/(1+n*x^2)
theorem fracDiff (n : ℕ) (p : 0 < x) : 1/x-frac n x = 1/(x*(1+n*x^2)) := by
  unfold frac; field_simp; ring

theorem exercise_6_2_1_a : Pointwise frac (fun x => 1/x) (Ioi 0) := by
  intro x hx
  have p : 0 < x := hx
  have l := tendsto_atTop_add_const_left _ (1:ℝ) (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos p))
  have t : Tendsto (fun n : ℕ => 1/(x*(1+n*x^2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (l.const_mul_atTop p)
  simpa only [← fracDiff _ p,sub_sub_cancel,sub_zero] using t.const_sub (1/x)
abbrev FractionLimit := @exercise_6_2_1_a

theorem exercise_6_2_1_c : ¬ TendstoUniformlyOn frac (fun x => 1/x) atTop (Ioo 0 1) := by
  intro h
  obtain ⟨n,hn,k⟩ := ((eventually_gt_atTop 2).and (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)).exists
  have p : (2:ℝ) < n := by exact_mod_cast hn
  have v : 0 < (1:ℝ)/n := by positivity
  have u := k (1/n) ⟨v,by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  rw [Real.dist_eq,fracDiff _ v,abs_of_pos (by positivity),div_lt_iff₀ (by positivity)] at u
  field_simp at u; nlinarith
abbrev FractionNearZero := @exercise_6_2_1_c

theorem exercise_6_2_1_b : ¬ TendstoUniformlyOn frac (fun x => 1/x) atTop (Ioi 0) :=
  fun h => exercise_6_2_1_c (h.mono Ioo_subset_Ioi_self)
abbrev FractionOnRay := @exercise_6_2_1_b

theorem exercise_6_2_1_d : TendstoUniformlyOn frac (fun x => 1/x) atTop (Ioi 1) := by
  apply byMajorant (overNat 1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro y hy
  have p : 1 < y := hy
  rw [abs_sub_comm,fracDiff _ (by linarith),abs_of_pos (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  exact (show (n:ℝ) ≤ 1+n*y^2 by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ y^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) n)]).trans
    (le_mul_of_one_le_left (by positivity) p.le)
abbrev FractionAway := @exercise_6_2_1_d

noncomputable def shift (F : ℝ → ℝ) (n : ℕ) (x : ℝ) := F (x+1/n)

theorem exercise_6_2_7_a (h : UniformContinuous F) : TendstoUniformlyOn (shift F) F atTop univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨δ,hd,u⟩ := Metric.uniformContinuous_iff.mp h ε he
  filter_upwards [(overNat 1).eventually (gt_mem_nhds hd)] with n hn
  intro y _
  apply u
  rw [Real.dist_eq,abs_sub_comm,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact hn
abbrev UniformTranslations := @exercise_6_2_7_a

theorem exercise_6_2_7_b : Continuous (fun x : ℝ => x^2) ∧ ¬ TendstoUniformlyOn (shift (fun x => x^2))
    (fun x => x^2) atTop univ := by
  refine ⟨continuous_id.pow 2,fun h => ?_⟩
  obtain ⟨n,hn,k⟩ := ((eventually_gt_atTop 0).and (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)).exists
  have t := k n trivial
  rw [Real.dist_eq,abs_sub_comm,shift,show ((n:ℝ)+1/n)^2-n^2 = 2+(1/(n:ℝ))^2 by field_simp; ring] at t
  nlinarith [(abs_lt.mp t).2]
abbrev SquareTranslations := @exercise_6_2_7_b

theorem exercise_6_2_9_b : TendstoUniformlyOn (fun (_ : ℕ) (x : ℝ) => x) id atTop univ ∧
    TendstoUniformlyOn (fun (n : ℕ) (_ : ℝ) => (1:ℝ)/n) (fun _ => 0) atTop univ ∧
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x*(1/n)) (fun _ => 0) atTop univ := by
  refine ⟨?_,byMajorant (overNat 1) (Eventually.of_forall fun n _ _ => by
    rw [sub_zero,abs_of_nonneg (by positivity)]),fun h => ?_⟩
  · exact fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu
  obtain ⟨n,hn,k⟩ := ((eventually_gt_atTop 0).and (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)).exists
  have t := k n trivial
  rw [Real.dist_eq,mul_one_div_cancel (show (n:ℝ) ≠ 0 by positivity)] at t
  norm_num at t
abbrev ProductFailure := @exercise_6_2_9_b

end Abbott.UnderstandingAnalysis.Chapter06
