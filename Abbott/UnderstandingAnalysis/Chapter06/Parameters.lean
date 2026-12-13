import Abbott.UnderstandingAnalysis.Chapter06.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
theorem parameterLimit (P : ℝ × ℝ → ℝ) (h : ∀ y : ℝ, ContinuousAt P (0,y))
    (k : IsCompact A) : TendstoUniformlyOn (fun (n : ℕ) x => P (1/n,x)) (fun x => P (0,x)) atTop A := by
  intro u hu
  have t := (isCompact_singleton (x := (0:ℝ))).prod k
  have q := t.uniformContinuousAt_of_continuousAt P (by
    rintro ⟨z,y⟩ ⟨hz,_⟩; change z = 0 at hz; subst z; exact h y) hu
  obtain ⟨δ,hd,v⟩ := Metric.mem_uniformity_dist.mp q
  filter_upwards [Metric.tendsto_nhds.mp (overNat 1) δ hd] with n hn
  intro y hy
  exact v (a := (0,y)) (b := (1/n,y)) (max_lt (by rwa [dist_comm]) (by simpa)) ⟨rfl,hy⟩
noncomputable def quad (n : ℕ) (x : ℝ) := (n*x+x^2)/(2*n)
noncomputable def rational (n : ℕ) (x : ℝ) := (n*x^2+1)/(2*n+x)

theorem exercise_6_3_5_a (x : ℝ) : Tendsto (fun n => quad n x) atTop (𝓝 (x/2)) ∧
    HasDerivAt (fun y => y/2) (1/2) x := by
  refine ⟨?_,(hasDerivAt_id' x).div_const 2⟩
  have t := ((overNat (x^2)).const_add x).div_const 2
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold quad; field_simp
abbrev QuadraticLimit := @exercise_6_3_5_a

theorem exercise_6_3_5_b (b : ℝ) : TendstoUniformlyOn (fun n => deriv (quad n)) (fun _ => 1/2) atTop (Icc (-b) b) := by
  have t := parameterLimit (fun z => 1/2+z.1*z.2) (by intro; fun_prop)
    (isCompact_Icc (a := -b) (b := b))
  intro u hu
  filter_upwards [t u hu,eventually_gt_atTop 0] with n hn p
  intro y hy
  have d : HasDerivAt (quad n) (1/2+1/n*y) y := by
    convert! (((hasDerivAt_id' y).const_mul (n:ℝ)).add (hasDerivAt_pow 2 y)).div_const (2*n:ℝ) using 1
    norm_num; field_simp
  rw [d.deriv]
  simpa using hn y hy
abbrev QuadraticSlopes := @exercise_6_3_5_b

noncomputable def paramD (z : ℝ × ℝ) :=
  (2*z.2*(2+z.1*z.2)-(z.2^2+z.1)*z.1)/(2+z.1*z.2)^2
theorem rationalD (n : ℕ) (p : 0 < n) (x : ℝ) (h : 2+(1/(n:ℝ))*x ≠ 0) :
    HasDerivAt (rational n) (paramD (1/n,x)) x := by
  have k : 2*(n:ℝ)+x ≠ 0 := by intro e; apply h; field_simp; linarith
  convert! ((((hasDerivAt_pow 2 x).const_mul (n:ℝ)).add_const 1).div
    ((hasDerivAt_id' x).const_add (2*n:ℝ)) k) using 1
  unfold paramD; norm_num; field_simp

theorem exercise_6_3_5_c (b : ℝ) : (∀ x, Tendsto (fun n => rational n x) atTop (𝓝 (x^2/2)) ∧
    HasDerivAt (fun y => y^2/2) x x) ∧
    TendstoUniformlyOn (fun n => deriv (rational n)) id atTop (Icc (-b) b) := by
  constructor
  · intro y
    constructor
    · have l := (overNat 1)
      have t := (l.const_add (y^2)).div ((l.mul_const y).const_add 2) (by norm_num)
      rw [add_zero,zero_mul,add_zero] at t
      refine t.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      dsimp [rational]
      field_simp
    convert! (hasDerivAt_pow 2 y).div_const 2 using 1; norm_num
  have t := parameterLimit paramD (by
    intro y; unfold paramD; fun_prop (disch := norm_num)) (isCompact_Icc (a := -b) (b := b))
  intro u hu
  filter_upwards [t u hu,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop b)] with n hn p q
  intro y hy
  have h : 2+1/(n:ℝ)*y ≠ 0 := by intro e; field_simp at e; linarith [hy.1]
  rw [(rationalD n p y h).deriv,id_eq]
  have w := hn y hy
  change (paramD (0,y),paramD (1/n,y)) ∈ u at w
  rwa [show paramD (0,y) = y by unfold paramD; dsimp; ring] at w
abbrev RationalLimitAndSlopes := @exercise_6_3_5_c

end Abbott.UnderstandingAnalysis.Chapter06
