import Bartle.RealAnalysis.Chapter07.Gaussian

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Set Real

abbrev logJet : Jet
  | 0 => fun x => 1/x
  | 1 => fun x => -1/x^2
  | 2 => fun x => 2/x^3
  | 3 => fun x => -6/x^4
  | _ => fun x => 24/x^5

theorem logSmooth : Smooth logJet 4 1 2 := by
  have P (x) (i : x ∈ Icc (1:ℝ) 2) : 0 < x := by linarith [i.1]
  refine ⟨fun k j x i => ?_,continuousOn_const.div (by fun_prop) (fun x i => pow_ne_zero _ (P x i).ne')⟩
  have z := P x i
  apply HasDerivAt.hasDerivWithinAt
  interval_cases k
  · convert (hasDerivAt_id' x).inv z.ne' using 1 <;> first | rfl | simp [logJet,one_div,Pi.inv_def]
  · convert (hasDerivAt_const x (-1:ℝ)).div (p170_l55 x) (by positivity) using 1 <;> try rfl
    norm_num [logJet] <;> field_simp <;> ring
  · convert (hasDerivAt_const x (2:ℝ)).div (hasDerivAt_pow 3 x) (by positivity) using 1 <;> try rfl
    norm_num [logJet] <;> field_simp <;> ring
  convert (hasDerivAt_const x (-6:ℝ)).div (hasDerivAt_pow 4 x) (by positivity) using 1 <;> try rfl
  norm_num [logJet] <;> field_simp <;> ring

theorem logArea : J (logJet 0) 1 2 = log 2 := by
  simpa [logJet,J,one_div] using integral_inv_of_pos one_pos (by norm_num : (0:ℝ) < 2)
theorem hint_7_4_1 : Smooth logJet 2 1 2 ∧ Band (1/4) 2 (logJet 2) 1 2 ∧
    trap (logJet 0) 1 2 4 = 1171/1680 ∧ |trap (logJet 0) 1 2 4-0.69702| < 0.000005 := by
  refine ⟨⟨fun k j => logSmooth.1 k (by omega),fun x i =>
    (logSmooth.1 2 (by decide) x i).continuousWithinAt⟩,fun x i => ?_,?_⟩
  · have p : 0 < x := by linarith [i.1]
    rw [logJet,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith [pow_le_pow_left₀ zero_le_one i.1 3,pow_le_pow_left₀ p.le i.2 3]
  norm_num [trap,trapezoidal_integral,Finset.sum_range_succ,logJet]

theorem exercise_7_4_1 :
    log 2 ∈ Icc (0.6866:ℝ) 0.6958 ∧ (0.0013:ℝ) < 1/768 ∧
    trap (logJet 0) 1 2 4-log 2 ∈ Icc (1/768:ℝ) (1/96) ∧ (1:ℝ)/96 < 0.0105 := by
  obtain ⟨A,B,Q,_⟩ := hint_7_4_1
  obtain ⟨x,i,e⟩ := theorem_7_4_3 (by norm_num) (by decide : 0 < 4) A
  rw [logArea,Q] at e; norm_num [pitch] at e
  rw [Q]; simp only [mem_Icc]; split_ands <;> linarith [(B _ i).1,(B _ i).2]

theorem exercise_7_4_2 :
    simpson (logJet 0) 1 2 4 = 1747/2520 ∧ log 2 ∈ Icc (0.6927:ℝ) 0.6933 ∧
    (0.000016:ℝ) < 1/2^5*(1/1920) ∧
    simpson (logJet 0) 1 2 4-log 2 ∈ Icc (1/2^5*(1/1920):ℝ) (1/1920) ∧
    (1:ℝ)/1920 < 0.000521 := by
  have Q : simpson (logJet 0) 1 2 4 = 1747/2520 := by
    norm_num [simpson,combine,node,spanel,pitch,logJet,Finset.sum_range_succ]
  obtain ⟨x,i,e⟩ := theorem_7_4_8 (by norm_num) (by decide : 0 < 4) ⟨2,rfl⟩ logSmooth
  have p : 0 < x := by linarith [i.1]
  have H : logJet 4 x ∈ Icc (24/32:ℝ) 24 := by
    change 24/x^5 ∈ Icc (24/32:ℝ) 24
    rw [mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith [pow_le_pow_left₀ zero_le_one i.1 5,pow_le_pow_left₀ p.le i.2 5]
  rw [logArea,Q] at e; norm_num [pitch] at e
  refine ⟨Q,⟨?_,?_⟩,by norm_num,⟨?_,?_⟩,by norm_num⟩ <;> try rw [Q]
  all_goals linarith [H.1,H.2]

abbrev atanJet : Jet
  | 0 => fun x => 1/(1+x^2)
  | 1 => fun x => -2*x/(1+x^2)^2
  | 2 => fun x => 2*(3*x^2-1)/(1+x^2)^3
  | 3 => fun x => 24*x*(1-x^2)/(1+x^2)^4
  | _ => fun x => 24*(5*x^4-10*x^2+1)/(1+x^2)^5

theorem atanSmooth : Smooth atanJet 4 0 1 := by
  refine ⟨fun k j x _ => ?_,by change ContinuousOn (fun x : ℝ => 24*(5*x^4-10*x^2+1)/(1+x^2)^5) _; exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x _ => by positivity)⟩
  have q := (p170_l55 x).const_add 1
  have u := hasDerivAt_id' x
  apply HasDerivAt.hasDerivWithinAt
  interval_cases k
  · convert (hasDerivAt_const x (1:ℝ)).div q (by positivity) using 1 <;> try rfl
    norm_num [atanJet] <;> ring
  · convert (u.const_mul (-2)).div (q.pow 2) (by change (1+x^2)^2 ≠ 0; positivity) using 1 <;> try rfl
    norm_num [atanJet] <;> field_simp <;> ring
  · convert ((((p170_l55 x).const_mul 3).sub_const 1).const_mul 2).div (q.pow 3) (by change (1+x^2)^3 ≠ 0; positivity) using 1 <;> try rfl
    norm_num [atanJet] <;> field_simp <;> ring
  convert ((u.const_mul 24).mul ((p170_l55 x).const_sub 1)).div (q.pow 4) (by change (1+x^2)^4 ≠ 0; positivity) using 1 <;> try rfl
  norm_num [atanJet] <;> field_simp <;> ring

theorem atanArea : J (atanJet 0) 0 1 = π/4 := by
  simpa [atanJet,add_comm,arctan_one] using HasR.val zero_lt_one (example_7_3_2_b zero_lt_one)

theorem hint_7_4_3 : trap (atanJet 0) 0 1 4 = 5323/6800 ∧
    |trap (atanJet 0) 0 1 4-0.78279| < 0.000005 := by
  norm_num [trap,trapezoidal_integral,Finset.sum_range_succ,atanJet]

theorem exercise_7_4_3 :
    Smooth atanJet 2 0 1 ∧ (∀ x ∈ Icc (0:ℝ) 1, |atanJet 2 x| ≤ 2) ∧
    |trap (atanJet 0) 0 1 4-π/4| ≤ 1/96 ∧ (1:ℝ)/96 < 0.0105 := by
  have S : Smooth atanJet 2 0 1 :=
    ⟨fun k h => atanSmooth.1 k (by omega),fun x i => (atanSmooth.1 2 (by decide) _ i).continuousWithinAt⟩
  have H (x) (_ : x ∈ Icc (0:ℝ) 1) : |atanJet 2 x| ≤ 2 := by
    rw [atanJet,abs_div,abs_of_pos (by positivity : 0 < (1+x^2)^3),div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith [sq_nonneg x,sq_nonneg (x^2),sq_nonneg (x^3)]
  refine ⟨S,H,?_,by norm_num⟩
  have B := corollary_7_4_4 zero_lt_one (by decide : 0 < 4) S H
  rw [atanArea] at B; norm_num at B; exact B

theorem exercise_7_4_4 (n : ℕ) (p : 0 < n) :
    (2/(12*(n:ℝ)^2) < 10^(-6:ℤ) ↔ 409 ≤ n) ∧
    (409 ≤ n → |trap (atanJet 0) 0 1 n-π/4| < 10^(-6:ℤ)) := by
  have E : 2/(12*(n:ℝ)^2) < 10^(-6:ℤ) ↔ 409 ≤ n := by
    rw [div_lt_iff₀ (by positivity)]; norm_num
    constructor
    · contrapose!; intro q
      have : (n:ℝ) ≤ 408 := by exact_mod_cast (show n ≤ 408 by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    intro q; have : (409:ℝ) ≤ n := by exact_mod_cast q
    nlinarith
  refine ⟨E,fun q => ?_⟩
  rw [← atanArea]
  apply lt_of_le_of_lt _ (E.mpr q)
  convert corollary_7_4_4 zero_lt_one p exercise_7_4_3.1 exercise_7_4_3.2.1 using 1 <;> first | rfl | ring

theorem hint_7_4_4 (n : ℕ) (p : 0 < n) :
    (2/(12*(n:ℝ)^2) < 10^(-6:ℤ) ↔ 1000/√6 < n) ∧
    |1000/√6-408.25| < 0.005 := by
  have h : 408.245 < 1000/√6 ∧ 1000/√6 < 408.255 := by
    rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 6),sqrt_nonneg 6]
  rw [(exercise_7_4_4 n p).1,abs_lt]
  refine ⟨⟨fun q => ?_,fun q => ?_⟩,by constructor <;> linarith [h.1,h.2]⟩
  · linarith [h.2,show (409:ℝ) ≤ n by exact_mod_cast q]
  have t : (408:ℝ) < n := by linarith [h.1]
  exact_mod_cast t

theorem hint_7_4_5 : simpson (atanJet 0) 0 1 4 = 40055/51000 ∧
    |simpson (atanJet 0) 0 1 4-0.78539| < 0.000005 := by
  norm_num [simpson,combine,node,spanel,pitch,atanJet,Finset.sum_range_succ]
theorem exercise_7_4_5 :
    (∀ x ∈ Icc (0:ℝ) 1, |atanJet 4 x| ≤ 96) ∧
    |simpson (atanJet 0) 0 1 4-π/4| ≤ 1/480 ∧ (1:ℝ)/480 < 0.0021 := by
  have H (x) (i : x ∈ Icc (0:ℝ) 1) : |atanJet 4 x| ≤ 96 := by
    have B : 1 ≤ (1+x^2)^5 := one_le_pow₀ (by nlinarith)
    have W : x^2 ≤ 1 := by nlinarith [i.1,i.2]
    change |24*(5*x^4-10*x^2+1)/(1+x^2)^5| ≤ _
    rw [abs_div,abs_of_pos (by positivity : 0 < (1+x^2)^5),div_le_iff₀ (by positivity),abs_le]
    constructor <;> nlinarith [sq_nonneg (x^2-1),sq_nonneg x]
  refine ⟨H,?_,by norm_num⟩
  have E := corollary_7_4_9 zero_lt_one (by decide : 0 < 4) ⟨2,rfl⟩ atanSmooth H
  rw [atanArea] at E; norm_num at E; exact E
theorem exercise_7_4_6 (n : ℕ) (p : 0 < n) (e : Even n) :
    (96/(180*(n:ℝ)^4) < 10^(-6:ℤ) ↔ 28 ≤ n) ∧
    (28 ≤ n → |simpson (atanJet 0) 0 1 n-π/4| < 10^(-6:ℤ)) := by
  have E : 96/(180*(n:ℝ)^4) < 10^(-6:ℤ) ↔ 28 ≤ n := by
    rw [div_lt_iff₀ (by positivity)]; norm_num
    constructor
    · contrapose!; intro q
      have : (n:ℝ) ≤ 26 := by obtain ⟨m,rfl⟩ := e; exact_mod_cast (show m+m ≤ 26 by omega)
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg n) this 4]
    intro q
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28) (show (28:ℝ) ≤ n by exact_mod_cast q) 4]
  refine ⟨E,fun q => ?_⟩
  rw [← atanArea]
  apply lt_of_le_of_lt _ (E.mpr q)
  convert corollary_7_4_9 zero_lt_one p e atanSmooth exercise_7_4_5.1 using 1 <;> first | rfl | ring

abbrev TrapezoidLogTwo := @exercise_7_4_1
abbrev SimpsonLogTwo := @exercise_7_4_2
abbrev TrapezoidQuarterPi := @exercise_7_4_3
abbrev TrapezoidSixPlaces := @exercise_7_4_4
abbrev SimpsonQuarterPi := @exercise_7_4_5
abbrev SimpsonSixPlaces := @exercise_7_4_6
abbrev LogTwoCurvature := @hint_7_4_1
abbrev QuarterPiTrapezoidValue := @hint_7_4_3
abbrev TrapezoidIndexRadical := @hint_7_4_4
abbrev QuarterPiSimpsonValue := @hint_7_4_5

end
end Bartle.RealAnalysis.Chapter07
