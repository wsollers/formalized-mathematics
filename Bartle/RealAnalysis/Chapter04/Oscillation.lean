import Bartle.RealAnalysis.Chapter04.Limits
import Bartle.RealAnalysis.Chapter03.Subsequences
import Bartle.RealAnalysis.Chapter03.Infinity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sign

/-! §4.1.10. Explicit positive-label paths and their incompatible images. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Filter Set Topology Chapter03 Real

variable {A : Set ℝ} {u : SeqR} {f : ℝ → ℝ} {c L : ℝ}

theorem constImage (e : ∀ n ≥ 1, f (u n) = L) : Lim (f ∘ u) L :=
  tendsto_nhds_of_eventually_eq ((eventually_ge_atTop 1).mono e)

theorem pathMono {B : Set ℝ} (h : PathTo A c u) (e : A ⊆ B) : PathTo B c u :=
  ⟨h.1,fun n hn => ⟨e (h.2 n hn).1,(h.2 n hn).2⟩⟩

theorem pathEscape (hu : PathTo A c u) (h : Tendsto (f ∘ u) atTop atTop) : NoLimit A c f :=
  fun ⟨L,g⟩ => not_tendsto_nhds_of_tendsto_atTop h L (g.comp (alongPath hu))

theorem p114_l51 : PathTo (Ioi 0) 0 reciprocal ∧ ∀ n : ℕ, 1/reciprocal n = n :=
  ⟨reciprocalPath,by simp [reciprocal]⟩

theorem example_4_1_10_a : NoLimit (Ioi 0) 0 (fun x => 1/x) := by
  apply pathEscape reciprocalPath
  simpa only [Function.comp_def,p114_l51.2] using example_3_6_2_a

abbrev p114_l57 := Real.sign

theorem figure_4_1_2 : (∀ x : ℝ, x < 0 → p114_l57 x = -1) ∧ p114_l57 0 = 0 ∧
    ∀ x : ℝ, 0 < x → p114_l57 x = 1 :=
  ⟨fun _ => Real.sign_of_neg,Real.sign_zero,fun _ => Real.sign_of_pos⟩

theorem p115_l03 (x : ℝ) (h : x ≠ 0) : Real.sign x = x/|x| := by
  rcases h.lt_or_gt with l|r
  · rw [Real.sign_of_neg l,abs_of_neg l,div_neg,div_self h]
  · rw [Real.sign_of_pos r,abs_of_pos r,div_self h]

abbrev alternatingInput : SeqR := fun n => (-1)^n/(n:ℝ)

theorem p115_l14 : PathTo univ 0 alternatingInput ∧
    ∀ n ≥ 1, Real.sign (alternatingInput n) = (-1)^n := by
  have E (n : ℕ) : |alternatingInput n| = reciprocal n := by
    simp [alternatingInput,reciprocal,abs_div,abs_pow]
  have h (n : ℕ) (hn : 1 ≤ n) : alternatingInput n ≠ 0 :=
    abs_pos.mp (by rw [E]; exact (reciprocalPath.2 n hn).1)
  refine ⟨⟨p108_l47.mpr ?_, fun n hn => ⟨mem_univ _,h n hn⟩⟩,?_⟩
  · intro ε he
    simp only [sub_zero,E]
    exact reciprocalPath.1.eventually (gt_mem_nhds he)
  · intro n hn
    rw [p115_l03 _ (h n hn), E]
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    unfold alternatingInput reciprocal
    field_simp

theorem example_4_1_10_b : NoLimit univ 0 Real.sign := by
  refine (theorem_4_1_9_b (fullAccum 0)).mpr ⟨alternatingInput,p115_l14.1,?_⟩
  rintro ⟨L,h⟩
  exact example_3_4_6_a.2.2 ⟨L,h.congr' ((eventually_ge_atTop 1).mono p115_l14.2)⟩

abbrev waves (x : ℝ) := sin (1/x)
abbrev zeroPhase : SeqR := fun n => 1/(n*π)
abbrev peakPhase : SeqR := fun n => 1/(π/2+n*(2*π))

theorem p115_l39 (n : ℤ) : sin (n*π) = 0 ∧ sin (π/2+2*π*n) = 1 := by
  rw [mul_comm (2*π),sin_add_int_mul_two_pi,sin_pi_div_two]
  exact ⟨sin_int_mul_pi _,rfl⟩

theorem p115_l40 : PathTo (Ioi 0) 0 zeroPhase ∧ ∀ n : ℕ, waves (zeroPhase n) = 0 := by
  have t : Tendsto (fun n : ℕ => n*π) atTop atTop := example_3_6_2_a.atTop_mul_const pi_pos
  refine ⟨⟨by change Tendsto (fun n : ℕ => 1/(n*π)) atTop (𝓝 0)
              simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp t,
    fun n hn => ?_⟩, fun n => ?_⟩
  · have p : 0 < zeroPhase n := by unfold zeroPhase; positivity
    exact ⟨p,p.ne'⟩
  · simp [waves,zeroPhase,sin_nat_mul_pi]

theorem p115_l42 : PathTo (Ioi 0) 0 peakPhase ∧ ∀ n : ℕ, waves (peakPhase n) = 1 := by
  have t : Tendsto (fun n : ℕ => π/2+n*(2*π)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (half_pos pi_pos).le)
      (example_3_6_2_a.atTop_mul_const (by positivity : 0 < 2*π))
  refine ⟨⟨by change Tendsto (fun n : ℕ => 1/(π/2+n*(2*π))) atTop (𝓝 0)
              simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp t,
    fun n _ => ?_⟩, fun n => ?_⟩
  · have p : 0 < peakPhase n := by unfold peakPhase; positivity
    exact ⟨p,p.ne'⟩
  · simp [waves,peakPhase,sin_add_nat_mul_two_pi]

theorem figure_4_1_3 : (∀ x, |waves x| ≤ 1 ∧ waves (-x) = -waves x) ∧
    ∀ δ > 0, ∃ x ∈ Ioo 0 δ, ∃ y ∈ Ioo 0 δ, waves x = 0 ∧ waves y = 1 ∧ waves (-y) = -1 := by
  refine ⟨fun _ => ⟨abs_sin_le_one _,by simp [waves]⟩,fun δ hd => ?_⟩
  obtain ⟨n,hn,hx,hy⟩ := ((eventually_ge_atTop 1).and
    ((p115_l40.1.1.eventually (gt_mem_nhds hd)).and
    (p115_l42.1.1.eventually (gt_mem_nhds hd)))).exists
  exact ⟨_,⟨(p115_l40.1.2 n hn).1,hx⟩,_,⟨(p115_l42.1.2 n hn).1,hy⟩,p115_l40.2 n,
    p115_l42.2 n,(show waves (-(peakPhase n)) = -waves (peakPhase n) by unfold waves; rw [div_neg,sin_neg]).trans
      (congrArg Neg.neg (p115_l42.2 n))⟩

theorem example_4_1_10_c : NoLimit {0}ᶜ 0 waves :=
  p115_l24 (pathMono p115_l40.1 (fun _ h => ne_of_gt h))
    (pathMono p115_l42.1 (fun _ h => ne_of_gt h))
    (constImage fun n _ => p115_l40.2 n) (constImage fun n _ => p115_l42.2 n) zero_ne_one

theorem hint_4_1_11_a : PathTo (Ioi 0) 0 reciprocal ∧
    ∀ n : ℕ, 1/(reciprocal n)^2 = (n:ℝ)^2 :=
  ⟨reciprocalPath,fun _ => by simp [reciprocal,one_div]⟩

theorem exercise_4_1_11_a : NoLimit (Ioi 0) 0 (fun x => 1/x^2) := by
  apply pathEscape reciprocalPath
  simpa only [Function.comp_def,hint_4_1_11_a.2] using example_3_6_2_b

theorem exercise_4_1_11_b : NoLimit (Ioi 0) 0 (fun x => 1/√x) := by
  apply pathEscape reciprocalPath
  simpa [Function.comp_def,reciprocal,one_div,Real.sqrt_inv] using
    Real.tendsto_sqrt_atTop.comp example_3_6_2_a

theorem hint_4_1_11_c : PathTo univ 0 reciprocal ∧ PathTo univ 0 (-reciprocal) ∧
    Lim (fun n => reciprocal n + Real.sign (reciprocal n)) 1 ∧
    Lim (fun n => -reciprocal n + Real.sign (-reciprocal n)) (-1) := by
  refine ⟨pathMono reciprocalPath (subset_univ _),⟨by simpa [Lim,Pi.neg_def] using reciprocalPath.1.neg,
    fun n hn => ⟨mem_univ _,neg_ne_zero.mpr (reciprocalPath.2 n hn).2⟩⟩,?_,?_⟩
  · have t := reciprocalPath.1.add_const 1
    rw [zero_add] at t
    exact t.congr' ((eventually_ge_atTop 1).mono fun n hn => by
      dsimp only
      rw [Real.sign_of_pos (show 0 < reciprocal n from (reciprocalPath.2 n hn).1)])
  · have t := reciprocalPath.1.neg.add_const (-1)
    rw [neg_zero,zero_add] at t
    exact t.congr' ((eventually_ge_atTop 1).mono fun n hn => by
      dsimp only
      rw [Real.sign_of_neg (neg_lt_zero.mpr (show 0 < reciprocal n from (reciprocalPath.2 n hn).1))])

theorem exercise_4_1_11_c : NoLimit univ 0 (fun x => x + Real.sign x) :=
  p115_l24 hint_4_1_11_c.1 hint_4_1_11_c.2.1 hint_4_1_11_c.2.2.1
    hint_4_1_11_c.2.2.2 (by norm_num)

theorem rootPath (h : PathTo (Ioi 0) 0 u) : PathTo {0}ᶜ 0 (fun n => √(u n)) := by
  refine ⟨by simpa using h.1.sqrt,fun n hn => ?_⟩
  have e := (Real.sqrt_pos.mpr (show 0 < u n from (h.2 n hn).1)).ne'
  exact ⟨e,e⟩

theorem exercise_4_1_11_d : NoLimit {0}ᶜ 0 (fun x => sin (1/x^2)) := by
  refine p115_l24 (L := 0) (M := 1) (rootPath p115_l40.1) (rootPath p115_l42.1)
    (constImage ?_) (constImage ?_) zero_ne_one
  · intro n hn
    rw [Real.sq_sqrt (le_of_lt (show 0 < zeroPhase n from (p115_l40.1.2 n hn).1))]
    exact p115_l40.2 n
  · intro n hn
    rw [Real.sq_sqrt (le_of_lt (show 0 < peakPhase n from (p115_l42.1.2 n hn).1))]
    exact p115_l42.2 n

abbrev ReciprocalTrace := @p114_l51
abbrev ReciprocalDivergence := @example_4_1_10_a
abbrev Signum := @p114_l57
abbrev SignGraph := @figure_4_1_2
abbrev SignQuotient := @p115_l03
abbrev AlternatingTrace := @p115_l14
abbrev SignDivergence := @example_4_1_10_b
abbrev IntegerPhases := @p115_l39
abbrev SineZeroTrace := @p115_l40
abbrev SinePeakTrace := @p115_l42
abbrev ReciprocalSineGraph := @figure_4_1_3
abbrev ReciprocalSineDivergence := @example_4_1_10_c
abbrev SquaredReciprocalTrace := @hint_4_1_11_a
abbrev ReciprocalSquareDivergence := @exercise_4_1_11_a
abbrev ReciprocalRootDivergence := @exercise_4_1_11_b
abbrev OppositeSignTraces := @hint_4_1_11_c
abbrev IdentityPlusSignDivergence := @exercise_4_1_11_c
abbrev ReciprocalSquareSineDivergence := @exercise_4_1_11_d

end
end Bartle.RealAnalysis.Chapter04
