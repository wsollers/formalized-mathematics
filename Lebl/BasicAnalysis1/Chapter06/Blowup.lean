import Lebl.BasicAnalysis1.Chapter06.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Real Chapter04
open scoped Topology

def squareLaw : Law := fun p => p.2^2
def pole (x : ℝ) := 1/(1-x)

theorem example_6_3_4 : Solves squareLaw (Iio 1) univ 0 1 pole ∧
    (∀ h : ℝ, 0 < h → (UniqueIVP squareLaw (win 0 h) univ 0 1 ↔ h < 1)) ∧
    (∀ h : ℝ, 1 ≤ h → ¬∃ f, Solves squareLaw (win 0 h) univ 0 1 f) := by
  have s : Solves squareLaw (Iio 1) univ 0 1 pole := by
    refine ⟨fun _ _ => trivial,by simp [pole],fun x hx => ?_⟩
    apply HasDerivAt.hasDerivWithinAt
    convert! (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).const_sub 1)
      (sub_pos.mpr hx).ne' using 1
    simp [along,squareLaw,pole,div_pow]
  have w {h : ℝ} (p : 0 ≤ h) {f : ℝ → ℝ} (k : Solves squareLaw (win 0 h) univ 0 1 f) :
      ∀ x ∈ win 0 h, (1-x)*f x = 1 := by
    let u := fun x => (1-x)*f x-1
    let G := linLaw (fun x => -f x) (fun _ => 0)
    have z : Solves G (win 0 h) univ 0 0 (fun _ => 0) := by
      refine ⟨fun _ _ => trivial,rfl,fun x _ => ?_⟩
      simpa [G,linLaw,along] using (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt (s := win 0 h)
    have a : Solves G (win 0 h) univ 0 0 u := by
      refine ⟨fun _ _ => trivial,by simp [u,k.2.1],fun x hx => ?_⟩
      convert! ((((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt.mul (k.2.2 x hx)).sub_const 1)
        using 1
      simp [G,u,linLaw,squareLaw,along]; ring
    have t := (exercise_6_3_6 ordConnected_Icc (winCenter 0 p)
      (HasDerivWithinAt.continuousOn k.2.2).neg (q := fun _ => 0) continuousOn_const 0).2
    exact fun _ hx => sub_eq_zero.mp ((t _ a hx).trans (t _ z hx).symm)
  have bad (h : ℝ) (i : 1 ≤ h) : ¬∃ f, Solves squareLaw (win 0 h) univ 0 1 f := by
    rintro ⟨f,k⟩
    have l := w (zero_le_one.trans i) k 1 ⟨by linarith,by linarith⟩
    norm_num at l
  refine ⟨s,fun h p => ⟨fun ⟨f,k,_⟩ => lt_of_not_ge fun i => bad h i ⟨f,k⟩,fun i => ?_⟩,bad⟩
  have j : win 0 h ⊆ Iio (1:ℝ) := fun _ hx => hx.2.trans_lt (by linarith)
  refine ⟨pole,⟨fun _ _ => trivial,s.2.1,fun _ hx => (s.2.2 _ (j hx)).mono j⟩,
    fun f k x hx => ?_⟩
  exact (div_eq_iff (sub_pos.mpr (j hx)).ne').mpr (by rw [mul_comm,w p.le k _ hx])
abbrev QuadraticSolutionMaximalTime := example_6_3_4

theorem p250_l69 : ¬Chapter03.Lip (fun y => y^2) univ := by
  rintro ⟨K,w⟩
  have h := w (|K|+1) trivial 0 trivial
  dsimp only at h
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero,sub_zero,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by positivity : 0 < |K|+1)] at h
  nlinarith [mul_lt_mul_of_pos_right ((le_abs_self K).trans_lt (lt_add_one _))
    (show 0 < |K|+1 by positivity)]
abbrev SquareNotGloballyLipschitz := p250_l69

theorem p251_l11 : Tendsto pole (𝓝[<] 1) atTop ∧
    ∀ y r L : ℝ, 0 < r → Chapter03.SlopeBound (fun t => t^2) (win y r) L → 2*y+r ≤ L := by
  have v : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds :
        𝓝[<] (1:ℝ) ≤ 𝓝 1)).const_sub 1
    filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hx))
  refine ⟨by unfold pole; simpa [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp v,
    fun y r L p w => ?_⟩
  have j := w (y+r) ⟨by linarith,le_rfl⟩ y (winCenter _ p.le)
  rw [add_sub_cancel_left,abs_of_pos p] at j
  exact le_of_mul_le_mul_right (by nlinarith [le_abs_self ((y+r)^2-y^2)]) p
abbrev PoleAndGrowingSlope := p251_l11

theorem p251_l13 (x r M L : ℝ) (i : x < 1) (p : 0 < r) (j : (pole x+r)^2 ≤ M) (k : 0 ≤ L) :
    GuaranteedRadius r M L ≤ 1-x := by
  have u : 0 < pole x := one_div_pos.mpr (sub_pos.mpr i)
  have v : 0 < M := (sq_pos_of_pos (add_pos u p)).trans_le j
  have w : pole x*(1-x) = 1 := one_div_mul_cancel (sub_pos.mpr i).ne'
  apply (min_le_right ..).trans
  rw [div_le_iff₀ (by positivity)]
  have a : r*pole x ≤ M+L*r := by nlinarith [mul_nonneg k p.le]
  nlinarith [mul_le_mul_of_nonneg_right a (sub_pos.mpr i).le,congrArg (fun t => r*t) w]
abbrev ShrinkingTimeBound := p251_l13

theorem p251_l17 : ∃ r M L, PicardBox squareLaw (win 1 r) 0 1 r M L ∧
    GuaranteedRadius r M L = 1-√3/2 ∧ 0.133 < GuaranteedRadius r M L ∧
    GuaranteedRadius r M L < 0.135 := by
  let r := √3/3
  have v := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have p : 0 < r := by unfold r; positivity
  have l : 1.73 < √3 := by nlinarith [sqrt_nonneg 3]
  have b : √3 < 1.734 := by nlinarith
  have e : GuaranteedRadius r ((1+r)^2) (2*(1+r)) = 1-√3/2 := by
    have z : r/((1+r)^2+2*(1+r)*r) = 1-√3/2 := by
      rw [div_eq_iff (by positivity)]
      unfold r
      linear_combination (Real.sqrt 3/6 + 1/3) * v
    unfold GuaranteedRadius p247_l59
    rw [z,min_eq_right (by unfold r; linarith)]
  have a (t : ℝ) (i : t ∈ win 1 r) : |t| ≤ 1+r := abs_le.mpr ⟨by linarith [i.1],i.2⟩
  refine ⟨r,(1+r)^2,2*(1+r),⟨p,by positivity,by positivity,Subset.rfl,
    by unfold squareLaw; fun_prop,fun z hz => ?_,fun _ _ t ht u hu => ?_⟩,e,
    by rw [e]; linarith,by rw [e]; linarith⟩
  · rw [squareLaw,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (a _ hz.2) _
  · simp only [squareLaw, sq_sub_sq, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le t u).trans
      (by linarith [a t ht,a u hu])) (abs_nonneg _)
abbrev ExplicitQuadraticPicardRadius := p251_l17

theorem p249_l128 : ∃ r M L, PicardBox squareLaw (win 1 r) 0 1 r M L ∧
    GuaranteedRadius r M L < 1/2 ∧ UniqueIVP squareLaw (win 0 (1/2)) univ 0 1 := by
  obtain ⟨r,M,L,k,_,_,b⟩ := p251_l17
  exact ⟨r,M,L,k,by linarith,(example_6_3_4.2.1 _ (by norm_num)).mpr (by norm_num)⟩
abbrev PicardBoundNotOptimal := p249_l128

end Lebl.BasicAnalysis1.Chapter06
