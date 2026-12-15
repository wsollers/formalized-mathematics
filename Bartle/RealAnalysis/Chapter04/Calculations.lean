import Bartle.RealAnalysis.Chapter04.Squeeze

/-! §4.2 exercises 1–4. Cancel only on the indicated domains. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Filter Set Topology Real Chapter03

theorem exercise_4_2_1_a : Has univ 1 (fun x => (x+1)*(2*x+3)) 10 := by
  have t := inputLim univ 1
  convert ((theorem_4_2_4_a (fullAccum 1) (t.add_const 1)
    ((t.const_mul 2).add_const 3) 1).2.2.1) using 2
  all_goals norm_num

theorem exercise_4_2_1_b :
    Has {x | 0 < x ∧ x^2-2 ≠ 0} 1 (fun x => (x^2+2)/(x^2-2)) (-3) := by
  let A : Set ℝ := {x | 0 < x ∧ x^2-2 ≠ 0}
  have hc : Accum A 1 := by
    apply accumMono (openIntervalAccum (a := 0) (b := 1) zero_lt_one (by simp : (1:ℝ) ∈ Icc 0 1))
    rintro x ⟨l,r⟩
    exact ⟨l,by nlinarith⟩
  have t := (inputLim A 1).pow 2
  convert theorem_4_2_4_b_corrected hc (t.add_const 2) (fun _ hx => hx.2)
    (t.sub_const 2) (by norm_num) using 2
  all_goals norm_num

theorem exercise_4_2_1_c : Has (Ioi 0) 2 (fun x => 1/(x+1)-1/(2*x)) (1/12) := by
  have t := inputLim (Ioi 0) 2
  have hc := rightAccum (by norm_num : (0:ℝ) ≤ 2)
  have k : Has (Ioi 0) 2 (fun _ => 1) 1 := tendsto_const_nhds
  have p := theorem_4_2_4_b_corrected hc k (h := fun x => x+1)
    (fun x hx => by change 0 < x at hx; positivity) (t.add_const 1) (by norm_num)
  have q := theorem_4_2_4_b_corrected hc k (h := fun x => 2*x)
    (fun x hx => by change 0 < x at hx; positivity) (t.const_mul 2) (by norm_num)
  convert (theorem_4_2_4_a hc p q 1).2.1 using 2
  all_goals norm_num

theorem exercise_4_2_1_d : Has univ 0 (fun x => (x+1)/(x^2+2)) (1/2) := by
  have t := inputLim univ 0
  convert theorem_4_2_4_b_corrected (fullAccum 0) (t.add_const 1) (h := fun x => x^2+2)
    (fun _ _ => by positivity) ((t.pow 2).add_const 2) (by norm_num) using 2
  all_goals norm_num

theorem exercise_4_2_2_a : Has (Ioi 0) 2 (fun x => √((2*x+1)/(x+3))) 1 := by
  have t := inputLim (Ioi 0) 2
  have H : Has (Ioi 0) 2 (fun x => (2*x+1)/(x+3)) 1 := by
    convert ((t.const_mul 2).add_const 1).div (t.add_const 3) (by norm_num) using 2
    all_goals norm_num
  simpa using H.sqrt

theorem exercise_4_2_2_b : Has (Ioi 0 \ {2}) 2 (fun x => (x^2-4)/(x-2)) 4 := by
  have H : Has (Ioi 0 \ {2}) 2 (fun x => x+2) 4 := by
    convert (inputLim (Ioi 0 \ {2}) 2).add_const 2 using 2
    all_goals norm_num
  apply H.congr'
  filter_upwards [inputs (Ioi 0 \ {2}) 2] with x hx
  rw [eq_div_iff (sub_ne_zero.mpr hx.2)]
  ring

theorem exercise_4_2_2_c : Has (Ioi 0) 0 (fun x => ((x+1)^2-1)/x) 2 := by
  have H : Has (Ioi 0) 0 (fun x => x+2) 2 := by simpa using (inputLim (Ioi 0) 0).add_const 2
  apply H.congr'
  filter_upwards [inputs (Ioi 0) 0] with x hx
  rw [eq_div_iff hx.2]
  ring

theorem exercise_4_2_2_d : Has (Ioi 0 \ {1}) 1 (fun x => (√x-1)/(x-1)) (1/2) := by
  have t := inputLim (Ioi 0 \ {1}) 1
  have H : Has (Ioi 0 \ {1}) 1 (fun x => 1/(√x+1)) (1/2) := by
    convert (tendsto_const_nhds (x := (1:ℝ))).div (t.sqrt.add_const 1) (by positivity) using 2
    all_goals norm_num
  apply H.congr'
  filter_upwards [inputs (Ioi 0 \ {1}) 1] with x hx
  have p : 0 < x := hx.1.1
  rw [div_eq_div_iff (by positivity) (sub_ne_zero.mpr hx.2)]
  nlinarith [Real.sq_sqrt p.le]

theorem hint_4_2_3 {x : ℝ} (hx : 0 < x) :
    (√(1+2*x)-√(1+3*x))/(x+2*x^2) =
      -1/((1+2*x)*(√(1+2*x)+√(1+3*x))) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have E : (√(1+2*x)-√(1+3*x))*(√(1+2*x)+√(1+3*x)) = -x := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+2*x by positivity),
      Real.sq_sqrt (show 0 ≤ 1+3*x by positivity)]
  rw [← mul_assoc,mul_right_comm, E]
  ring

theorem exercise_4_2_3 :
    Has (Ioi 0) 0 (fun x => (√(1+2*x)-√(1+3*x))/(x+2*x^2)) (-1/2) := by
  have t := inputLim (Ioi 0) 0
  have p := (t.const_mul 2).const_add 1
  have q := (t.const_mul 3).const_add 1
  have H : Has (Ioi 0) 0 (fun x => -1/((1+2*x)*(√(1+2*x)+√(1+3*x)))) (-1/2) := by
    convert (tendsto_const_nhds (x := (-1:ℝ))).div (p.mul (p.sqrt.add q.sqrt))
      (by norm_num) using 2
    all_goals norm_num
  exact H.congr' ((inputs (Ioi 0) 0).mono fun _ hx => (hint_4_2_3 hx.1).symm)

abbrev turn (a : ℝ) : SeqR := fun n => 1/(a+n*(2*π))

theorem turnPath (a : ℝ) (ha : 0 ≤ a) : PathTo {0}ᶜ 0 (turn a) ∧
    ∀ n : ℕ, cos (1/turn a n) = cos a := by
  have t : Tendsto (fun n : ℕ => a+n*(2*π)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left ha)
      (example_3_6_2_a.atTop_mul_const (by positivity : 0 < 2*π))
  refine ⟨⟨by change Tendsto (fun n : ℕ => 1/(a+n*(2*π))) atTop (𝓝 0)
              simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp t,
    fun n hn => ?_⟩,fun n => by simp [turn,cos_add_nat_mul_two_pi]⟩
  have p : 0 < turn a n := by unfold turn; positivity
  exact ⟨p.ne',p.ne'⟩

theorem hint_4_2_4 : PathTo {0}ᶜ 0 (turn 0) ∧ (∀ n, cos (1/turn 0 n) = 1) ∧
    PathTo {0}ᶜ 0 (turn π) ∧ ∀ n, cos (1/turn π n) = -1 := by
  obtain ⟨a,b⟩ := turnPath 0 le_rfl
  obtain ⟨c,d⟩ := turnPath π pi_pos.le
  exact ⟨a,by simpa using b,c,by simpa using d⟩

theorem exercise_4_2_4 : NoLimit {0}ᶜ 0 (fun x => cos (1/x)) ∧
    Has {0}ᶜ 0 (fun x => x*cos (1/x)) 0 := by
  obtain ⟨hu,eu,hv,ev⟩ := hint_4_2_4
  refine ⟨p115_l24 hu hv (constImage fun n _ => eu n) (constImage fun n _ => ev n)
    (by norm_num),absSqueeze (g := fun x => |x|) (by simpa using (inputLim {0}ᶜ 0).abs) ?_⟩
  exact Eventually.of_forall fun x => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

abbrev LinearProductLimit := @exercise_4_2_1_a
abbrev SquareRatioLimit := @exercise_4_2_1_b
abbrev DifferenceOfFractions := @exercise_4_2_1_c
abbrev PositiveQuadraticDenominator := @exercise_4_2_1_d
abbrev RootOfRatio := @exercise_4_2_2_a
abbrev CancelAtTwo := @exercise_4_2_2_b
abbrev CancelAtZero := @exercise_4_2_2_c
abbrev CancelRootAtOne := @exercise_4_2_2_d
abbrev ConjugateRoots := @hint_4_2_3
abbrev UnequalRootSlopes := @exercise_4_2_3
abbrev ReciprocalCosineTraces := @hint_4_2_4
abbrev CosineWithAndWithoutDamping := @exercise_4_2_4

end
end Bartle.RealAnalysis.Chapter04
