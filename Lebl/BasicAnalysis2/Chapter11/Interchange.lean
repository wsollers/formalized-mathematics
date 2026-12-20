import Lebl.BasicAnalysis2.Chapter11.Uniform

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Complex Lebl.BasicAnalysis1.Chapter05 Lebl.BasicAnalysis1.Chapter06
open scoped Topology
variable {a b : ℝ} {u v : ℕ → ℝ → ℂ} {f g : ℝ → ℂ}

theorem proposition_11_2_11 (h : ∀ n, CRI (u n) a b) (l : TendstoUniformlyOn u f atTop (Icc a b)) :
    CRI f a b ∧ Tendsto (fun n => CArea (u n) a b) atTop (𝓝 (CArea f a b)) := by
  obtain ⟨r,p⟩ := theorem_6_2_4 (fun n => (h n).1) (uniformContinuous_re.comp_tendstoUniformlyOn l)
  obtain ⟨i,q⟩ := theorem_6_2_4 (fun n => (h n).2) (uniformContinuous_im.comp_tendstoUniformlyOn l)
  exact ⟨⟨r,i⟩,p141_l05.mpr ⟨p,q⟩⟩
abbrev UniformComplexIntegral := @proposition_11_2_11 -- 148:61-149:5 Pass through both Darboux integrals using uniform approximation.

theorem areaAdd (p : CRI f a b) (q : CRI g a b) :
    CRI (f+g) a b ∧ CArea (f+g) a b = CArea f a b + CArea g a b := by
  obtain ⟨r,i⟩ := exercise_5_2_2 p.1 q.1
  obtain ⟨s,j⟩ := exercise_5_2_2 p.2 q.2
  exact ⟨⟨r,s⟩,Complex.ext i j⟩

theorem corollary_11_2_12 (h : ∀ n, CRI (u n) a b)
    (l : TendstoUniformlyOn («prefix» u) f atTop (Icc a b)) :
    CRI f a b ∧ OrderedSum (fun n => CArea (u n) a b) (CArea f a b) := by
  have t (k : ℕ) : CRI («prefix» u k) a b ∧
      CArea («prefix» u k) a b = ∑ n ∈ Finset.range k, CArea (u n) a b := by
    induction k with
    | zero =>
      unfold «prefix»
      simpa using continuousArea (f := fun _ => (0 : ℂ)) (h 0).1.1 continuousOn_const
    | succ k ih =>
      have w := areaAdd ih.1 (h k)
      rw [ih.2] at w
      unfold «prefix» at w ⊢
      simpa [Finset.sum_range_succ,Pi.add_def] using w
  obtain ⟨r,s⟩ := proposition_11_2_11 (fun n => (t n).1) l
  exact ⟨r,s.congr' (Eventually.of_forall fun n => (t n).2)⟩
abbrev IntegrateUniformSeries := @corollary_11_2_12 -- 149:6-25 Integrate a uniformly converging series term by term, without rearranging it.

theorem example_11_2_13 (x : ℝ) :
    let F := fun t => ∑' n, harmonicMode Real.cos n t
    RI F (min 0 x) (max 0 x) ∧
    HasSum (fun n : ℕ => Real.sin ((n+1 : ℝ)*x)/(n+1 : ℝ)^3) (area F 0 x) ∧
    ∀ n, area (harmonicMode Real.cos n) 0 x = Real.sin ((n+1 : ℝ)*x)/(n+1 : ℝ)^3 := by
  intro F
  have h := trigMajorant Real.cos Real.abs_cos_le_one
  have c (n : ℕ) : Continuous («prefix» (harmonicMode Real.cos) n) := by unfold «prefix» harmonicMode; fun_prop
  have d (n : ℕ) : Continuous (harmonicMode Real.cos n) := by unfold harmonicMode; fun_prop
  have A {v : ℝ → ℝ} (cv : Continuous v) : area v 0 x = ∫ t in (0 : ℝ)..x, v t := by
    rcases le_total 0 x with e|e
    · exact continuousBridge e cv.continuousOn
    rcases e.eq_or_lt with rfl|e
    · exact continuousBridge le_rfl cv.continuousOn
    rw [intervalIntegral.integral_symm,← continuousBridge e.le cv.continuousOn]
    simp [area,e.le,not_le.mpr e]
  have m (n : ℕ) : area (harmonicMode Real.cos n) 0 x = Real.sin ((n+1 : ℝ)*x)/(n+1 : ℝ)^3 := by
    let k : ℝ := n+1
    have p : k ≠ 0 := by unfold k; positivity
    have H (t : ℝ) : HasDerivAt (fun y => Real.sin (k*y)/k^3) (harmonicMode Real.cos n t) t := by
      convert! ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id' t).const_mul k)).div_const (k^3) using 1
      change Real.cos (k*t)/k^2 = _
      field_simp
    rw [A (d n),intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
      ((d n).intervalIntegrable _ _)]
    simp [k]
  have C := corollary_11_2_8 c h
  have e : min 0 x ≤ max 0 x := min_le_max
  have S := (theorem_6_2_4 (fun n => lemma_5_2_7 e (c n).continuousOn)
    (h.tendstoUniformlyOn (s := Icc (min 0 x) (max 0 x)))).2
  have t : Tendsto (fun n => area («prefix» (harmonicMode Real.cos) n) 0 x) atTop (𝓝 (area F 0 x)) := by
    rcases le_or_gt 0 x with hx|hx
    · simpa [min_eq_left hx,max_eq_right hx] using S
    · simpa [area,hx.le,not_le.mpr hx,min_eq_right hx.le,max_eq_left hx.le] using S.neg
  have H := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 3 by decide))
  have B : Summable (fun n : ℕ => Real.sin ((n+1 : ℝ)*x)/(n+1 : ℝ)^3) := by
    refine Summable.of_norm_bounded H fun n => ?_
    simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (show 0 < (n+1 : ℝ) by positivity),
      Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  refine ⟨lemma_5_2_7 e C.continuousOn,B.hasSum_iff.mpr (tendsto_nhds_unique B.hasSum.tendsto_sum_nat
    (t.congr' (Eventually.of_forall fun N => ?_))),m⟩
  rw [A (c N)]
  unfold «prefix»
  rw [intervalIntegral.integral_finsetSum fun n _ => (d n).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun n _ => (A (d n)).symm.trans (m n)
abbrev IntegratedCosineSeries := example_11_2_13 -- 149:26-51 Integrating inverse-square cosines from zero gives inverse-cube sines for either endpoint order.

abbrev p149_l52 := @MeasureTheory.tendsto_integral_of_dominated_convergence
abbrev DominatedAlternative := @p149_l52 -- 149:52-54 For the Lebesgue integral domination can replace uniform convergence.
abbrev p149_l57 := @p142_l55
abbrev RealVariableDerivative := @p149_l57 -- 149:57-61 Relative real derivatives still suffice for both components.

theorem theorem_11_2_14 {s : Set ℝ} (o : s.OrdConnected) (bnd : s ⊆ Icc a b)
    (h : ∀ n, ∀ t ∈ s, HasDerivWithinAt (u n) (v n t) s t) (c : ∀ n, ContinuousOn (v n) s)
    (l : TendstoUniformlyOn v g atTop s) {x : ℝ} (hx : x ∈ s)
    {z : ℂ} (k : Tendsto (fun n => u n x) atTop (𝓝 z)) :
    ∃ f, TendstoUniformlyOn u f atTop s ∧ (∀ t ∈ s, HasDerivWithinAt f (g t) s t) ∧ ContinuousOn g s := by
  obtain ⟨r,R,D,_⟩ := theorem_6_2_10 o bnd (fun n t ht => (p142_l55.mp (h n t ht)).1)
    (fun n => continuous_re.comp_continuousOn (c n)) (uniformContinuous_re.comp_tendstoUniformlyOn l)
    hx ⟨_,(p141_l05.mp k).1⟩
  obtain ⟨i,T,E,_⟩ := theorem_6_2_10 o bnd (fun n t ht => (p142_l55.mp (h n t ht)).2)
    (fun n => continuous_im.comp_continuousOn (c n)) (uniformContinuous_im.comp_tendstoUniformlyOn l)
    hx ⟨_,(p141_l05.mp k).2⟩
  refine ⟨fun t => ⟨r t,i t⟩,?_,fun t ht => p142_l55.mpr ⟨D t ht,E t ht⟩,
    l.continuousOn (Eventually.of_forall c).frequently⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp R _ (half_pos he),
    Metric.tendstoUniformlyOn_iff.mp T _ (half_pos he)] with n p q t ht
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  simpa [Real.dist_eq] using (add_lt_add (p t ht) (q t ht)).trans_eq (add_halves ε)
abbrev UniformVelocityAndAnchor := @theorem_11_2_14 -- 149:62-69 An anchored limit and uniform derivative convergence give uniform convergence with the expected derivative on a bounded interval.

abbrev exercise_11_2_6 := @theorem_11_2_14
abbrev ProveAnchoredConvergence := @exercise_11_2_6 -- 152:13-14 Apply the real theorem twice.
abbrev exercise_11_2_7 := @proposition_11_2_11
abbrev ReduceToRealIntegration := @exercise_11_2_7 -- 152:15-16 Use real and imaginary Riemann interchange separately.

end Lebl.BasicAnalysis2.Chapter11
