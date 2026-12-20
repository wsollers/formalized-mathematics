import Trench.IntroductionToRealAnalysis.Chapter02.Limits

/-! §2.1. Fixed phases at infinity and their reciprocal images. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Filter Topology Real Set
variable {F : Filter ℝ} {f g : ℝ → ℝ} {c : ℝ}

theorem damp (h : Tendsto f F (𝓝 0)) (b : ∀ x, |g x| ≤ 1) :
    Tendsto (fun x => f x*g x) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [Metric.tendsto_nhds.mp h _ p] with x hx
  simp only [Real.dist_eq,sub_zero,abs_mul] at *
  exact (mul_le_of_le_one_right (abs_nonneg _) (b x)).trans_lt hx

theorem phase (z : ℝ) :
    Tendsto (fun n : ℕ => z+n*(2*π)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((b-z)/(2*π)))] with n hn
  linarith [(div_le_iff₀ (by positivity : 0 < 2*π)).mp hn]

theorem sineRepeats (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) (S : Set ℝ) (hS : S ∈ atTop) :
    ∃ x ∈ S, sin x = y := by
  obtain ⟨z,rfl⟩ := (show y ∈ range sin by rwa [range_sin])
  obtain ⟨n,hn⟩ := ((phase z).eventually (show ∀ᶠ x in atTop, x ∈ S from hS)).exists
  exact ⟨_,hn,sin_add_nat_mul_two_pi z n⟩

theorem sinNoTail : ¬ ∃ l, Tendsto sin atTop (𝓝 l) := by
  apply exercise_2_1_26_a (ε := 1) one_pos
  intro S h
  obtain ⟨x,hx,e⟩ := sineRepeats 1 (by norm_num) S h
  obtain ⟨y,hy,d⟩ := sineRepeats (-1) (by norm_num) S h
  exact ⟨x,hx,y,hy,by norm_num [e,d]⟩

theorem sinNoRight : ¬ ∃ l, Tendsto (fun x : ℝ => sin (1/x)) (𝓝[>] 0) (𝓝 l) := by
  rintro ⟨l,h⟩
  exact sinNoTail ⟨l,by simpa [Function.comp_def,one_div] using h.comp tendsto_inv_atTop_nhdsGT_zero⟩

-- @43:29-48 DampedAndUndampedSine
theorem example_2_1_6 :
    Tendsto (fun x : ℝ => x*sin (1/x)) (𝓝[≠] 0) (𝓝 0) ∧
    (¬ ∃ l, Tendsto (fun x : ℝ => sin (1/x)) (𝓝[≠] 0) (𝓝 l)) ∧
    ∀ y ∈ Icc (-1:ℝ) 1, ∀ S ∈ 𝓝[>] (0:ℝ), ∃ x ∈ S, sin (1/x) = y := by
  refine ⟨damp (approach 0) (fun _ => abs_sin_le_one _),?_,?_⟩
  · rintro ⟨l,h⟩; exact sinNoRight ⟨l,(theorem_2_1_6.mp h).2⟩
  · intro y hy S hS
    obtain ⟨x,hx,e⟩ := sineRepeats y hy _ (tendsto_inv_atTop_nhdsGT_zero hS)
    exact ⟨x⁻¹,hx,by simpa [one_div] using e⟩

theorem noLeftRoot : Ici (0:ℝ) ∉ 𝓝[<] (0:ℝ) := by
  intro h
  obtain ⟨x,hx⟩ := ((show ∀ᶠ x in 𝓝[<] (0:ℝ), 0 ≤ x from h).and
    eventually_mem_nhdsWithin).exists
  exact not_lt.mpr hx.1 hx.2

-- @46:73-47:9 RootPhaseOnlyFromRight
theorem p046_l73 :
    Tendsto (fun x : ℝ => 2*x*sin √x) (𝓝[>] 0) (𝓝 0) ∧
    ¬ ∃ L, definition_2_1_2 (Ici 0) (fun x => 2*x*sin √x) 0 L := by
  refine ⟨damp (by simpa using ((theorem_2_1_6.mp (approach 0)).2.const_mul 2))
    (fun _ => abs_sin_le_one _),?_⟩
  rintro ⟨_,h,_⟩
  rw [← nhdsLT_sup_nhdsGT] at h
  exact noLeftRoot h.1

-- @48:15-24 NormalizedSign
theorem example_2_1_8 :
    Tendsto (fun x : ℝ => x/|x|) (𝓝[<] 0) (𝓝 (-1)) ∧
    Tendsto (fun x : ℝ => x/|x|) (𝓝[>] 0) (𝓝 1) := by
  constructor <;> refine tendsto_const_nhds.congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with x (h : x < 0)
    simp [abs_of_neg h,div_neg,div_self h.ne]
  · filter_upwards [self_mem_nhdsWithin] with x (h : 0 < x)
    simp [abs_of_pos h,div_self h.ne']

-- @48:25-47 AsymmetricSineLimits
theorem example_2_1_9 :
    let g := fun x : ℝ => (x+|x| * (1+x))/x * sin (1/x)
    Tendsto g (𝓝[<] 0) (𝓝 0) ∧ ¬ ∃ l, Tendsto g (𝓝[>] 0) (𝓝 l) := by
  dsimp only
  constructor
  · have h := (theorem_2_1_6.mp example_2_1_6.1).1.neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (p : x < 0)
    rw [abs_of_neg p]; field_simp [p.ne]; ring
  · rintro ⟨l,h⟩
    apply sinNoRight
    refine ⟨l/2,?_⟩
    have t := h.div ((theorem_2_1_6.mp (approach 0)).2.const_add 2) (by norm_num)
    rw [add_zero] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (p : 0 < x)
    simp only [Pi.div_apply]; rw [abs_of_pos p]; field_simp; ring

-- @48:42-46 RightSineAttainsFullBand
theorem p048_l42 (δ y : ℝ) (p : 0 < δ) (hy : y ∈ Icc (-2:ℝ) 2) :
    ∃ x ∈ Ioo 0 δ, (2+x)*sin (1/x) = y := by
  have pick (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) :=
    example_2_1_6.2.2 a ha (Ioo 0 δ) (Ioo_mem_nhdsGT p)
  obtain ⟨u,hu,e⟩ := pick (-1) (by norm_num)
  obtain ⟨v,hv,d⟩ := pick 1 (by norm_num)
  have sub := (ordConnected_Ioo.uIcc_subset hu hv)
  have t : ContinuousOn (fun x : ℝ => (2+x)*sin (1/x)) (uIcc u v) := by
    apply ContinuousOn.mul (by fun_prop)
    exact Real.continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id fun x hx => (sub hx).1.ne')
  obtain ⟨x,hx,h⟩ := intermediate_value_uIcc t (show y ∈ uIcc ((2+u)*sin (1/u)) ((2+v)*sin (1/v)) by
    rw [e,d]; exact mem_uIcc_of_le (by linarith [hy.1,hu.1]) (by linarith [hy.2,hv.1]))
  exact ⟨x,sub hx,h⟩

-- @49:3-19 SignJumpAndRadicalSide
theorem example_2_1_10 :
    Tendsto (fun x : ℝ => |x|/x+x) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x : ℝ => |x|/x+x) (𝓝[<] 0) (𝓝 (-1)) ∧
    Tendsto (fun x : ℝ => x*sin √x) (𝓝[>] 0) (𝓝 0) ∧
    ¬ ∃ L, definition_2_1_5_a (Ici 0) (fun x => sin √x) 0 L := by
  have eq : ∀ x : ℝ, |x|/x = x/|x| := by
    intro x; rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_div,div_neg]
  simp_rw [eq]
  obtain ⟨l,r⟩ := theorem_2_1_6.mp (approach 0)
  exact ⟨by simpa using example_2_1_8.2.add r,by simpa using example_2_1_8.1.add l,
    damp r (fun _ => abs_sin_le_one _),by rintro ⟨_,h,_⟩; exact noLeftRoot h⟩

-- @47:9-19 ShiftedSignHasNoLimit
theorem p047_l09 : ¬ ∃ l, Tendsto (fun x : ℝ => x+|x|/x) (𝓝[≠] 0) (𝓝 l) := by
  rintro ⟨l,h⟩
  rw [show (fun x : ℝ => x+|x|/x) = (fun x => |x|/x+x) from funext fun x => add_comm _ _] at h
  have k := theorem_2_1_6.mp h
  linarith [tendsto_nhds_unique k.1 example_2_1_10.2.1,tendsto_nhds_unique k.2 example_2_1_10.1]

-- @58:64-67 DoubledPositivePartRatio
theorem exercise_2_1_7_a :
    Tendsto (fun x : ℝ => (x+|x|)/x) (𝓝[<] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => (x+|x|)/x) (𝓝[>] 0) (𝓝 2) := by
  constructor <;> refine tendsto_const_nhds.congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with x (p : x < 0); simp [abs_of_neg p]
  · filter_upwards [self_mem_nhdsWithin] with x (p : x > 0)
    rw [abs_of_pos p]; field_simp <;> ring

-- @58:68-72 OneSidedPhaseCancellation
theorem exercise_2_1_7_b :
    let g := fun x : ℝ => x*cos (1/x)+sin (1/x)+sin (1/|x|)
    Tendsto g (𝓝[<] 0) (𝓝 0) ∧ ¬ ∃ l, Tendsto g (𝓝[>] 0) (𝓝 l) := by
  have t := theorem_2_1_6.mp (damp (g := fun x => cos (1/x)) (approach 0)
    (fun _ => abs_cos_le_one _))
  constructor
  · refine t.1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (p : x < 0)
    simp [abs_of_neg p,div_neg,sin_neg]
  · rintro ⟨l,h⟩
    apply sinNoRight
    refine ⟨(l-0)/2,((h.sub t.2).div_const 2).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (p : x > 0)
    simp [abs_of_pos p] <;> ring

-- @58:73-76 AbsoluteFactorAtSimpleRoot
theorem exercise_2_1_7_c :
    Tendsto (fun x : ℝ => |x-1|/(x^2+x-2)) (𝓝[<] 1) (𝓝 (-1/3)) ∧
    Tendsto (fun x : ℝ => |x-1|/(x^2+x-2)) (𝓝[>] 1) (𝓝 (1/3)) := by
  have t (a : ℝ) : Tendsto (fun x : ℝ => a/(x+2)) (𝓝[≠] 1) (𝓝 (a/3)) := by
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε p
    refine ⟨min 1 (ε/(|a|+1)),by positivity,?_⟩
    intro x _ hx
    rw [Real.dist_eq,lt_min_iff] at hx
    have q : 0 < x := by linarith [(abs_lt.mp hx.1).1]
    have b := (lt_div_iff₀ (by positivity : 0 < |a|+1)).mp hx.2
    rw [Real.dist_eq,show a/(x+2)-a/3 = a*(1-x)/(3*(x+2)) by field_simp; ring,
      abs_div,abs_mul,abs_sub_comm,abs_of_pos (by positivity : 0 < 3*(x+2)),
      div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg (x-1)]
  constructor
  · refine (theorem_2_1_6.mp (t (-1))).1.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x (p : x < 1) (u : 0 < x)
    rw [abs_of_neg (sub_neg.mpr p),show x^2+x-2 = (x-1)*(x+2) by ring]
    field_simp [sub_ne_zero.mpr p.ne] <;> ring
  · refine (theorem_2_1_6.mp (t 1)).2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (p : x > 1)
    have : 0 < x := by linarith
    rw [abs_of_pos (sub_pos.mpr p),show x^2+x-2 = (x-1)*(x+2) by ring]
    field_simp [sub_ne_zero.mpr p.ne']

-- @58:77-80 RadicalEndpointAtNegativeTwo
theorem exercise_2_1_7_d :
    (¬ ∃ l, definition_2_1_5_a (Ioi (-2)) (fun x => (x^2+x-2)/√(x+2)) (-2) l) ∧
    Tendsto (fun x : ℝ => (x^2+x-2)/√(x+2)) (𝓝[>] (-2)) (𝓝 0) := by
  constructor
  · rintro ⟨_,h,_⟩
    obtain ⟨x,hx⟩ := ((show ∀ᶠ x in 𝓝[<] (-2:ℝ), -2 < x from h).and
      eventually_mem_nhdsWithin).exists
    exact hx.1.not_gt hx.2
  · apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε e
    refine ⟨min 1 ((ε/3)^2),by positivity,?_⟩
    intro x (p : -2 < x) hx
    have t : 0 < x+2 := by linarith
    rw [Real.dist_eq,sub_neg_eq_add,abs_of_pos t,lt_min_iff] at hx
    have s := (sqrt_lt t.le (by positivity : 0 ≤ ε/3)).mpr hx.2
    have k : (x-1)*√(x+2) = (x^2+x-2)/√(x+2) := by
      rw [eq_div_iff (sqrt_pos.mpr t).ne',mul_assoc,← sq,sq_sqrt t.le]; ring
    rw [Real.dist_eq,sub_zero,← k,abs_mul,abs_of_neg (by linarith [hx.1] : x-1 < 0),
      abs_of_nonneg (sqrt_nonneg _)]
    nlinarith [sqrt_nonneg (x+2)]

abbrev DampedAndUndampedSine := @example_2_1_6
abbrev RootPhaseOnlyFromRight := @p046_l73
abbrev NormalizedSign := @example_2_1_8
abbrev AsymmetricSineLimits := @example_2_1_9
abbrev RightSineAttainsFullBand := @p048_l42
abbrev SignJumpAndRadicalSide := @example_2_1_10
abbrev ShiftedSignHasNoLimit := @p047_l09
abbrev DoubledPositivePartRatio := @exercise_2_1_7_a
abbrev OneSidedPhaseCancellation := @exercise_2_1_7_b
abbrev AbsoluteFactorAtSimpleRoot := @exercise_2_1_7_c
abbrev RadicalEndpointAtNegativeTwo := @exercise_2_1_7_d

end
end Trench.IntroductionToRealAnalysis.Chapter02
