import Bartle.RealAnalysis.Chapter07.LogAndPi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Set Real Filter Topology

abbrev arc (x : ℝ) := √(1-x^2)
abbrev cut := 1/√2
abbrev arcJet : Jet
  | 0 => arc
  | 1 => fun x => -x/arc x
  | 2 => fun x => -1/arc x^3
  | 3 => fun x => -3*x/arc x^5
  | _ => fun x => -3*(1+4*x^2)/arc x^7

theorem arcD {x : ℝ} (h : 0 < 1-x^2) (k : ℕ) (j : k < 4) :
    HasDerivAt (arcJet k) (arcJet (k+1) x) x := by
  have p : 0 < arc x := sqrt_pos.mpr h
  have E : arc x^2 = 1-x^2 := sq_sqrt h.le
  have H : HasDerivAt arc (-x/arc x) x := by
    convert ((p170_l55 x).const_sub 1).sqrt h.ne' using 1
    unfold arc; ring
  interval_cases k
  · exact H
  · convert (hasDerivAt_id' x).neg.div H p.ne' using 1 <;> try rfl
    norm_num [arcJet,Pi.pow_apply,Pi.neg_apply]; field_simp; nlinarith
  · convert (hasDerivAt_const x (-1:ℝ)).div (H.pow 3) (show arc x^3 ≠ 0 from pow_ne_zero _ p.ne') using 1 <;> try rfl
    norm_num [arcJet,Pi.pow_apply,Pi.neg_apply]; field_simp <;> ring
  have W : -3*(1+4*x^2) = -3*arc x^2-15*x^2 := by linarith
  convert ((hasDerivAt_id' x).const_mul (-3)).div (H.pow 5) (show arc x^5 ≠ 0 from pow_ne_zero _ p.ne') using 1 <;> try rfl
  simp only [arcJet,W,Pi.pow_apply]; field_simp <;> ring

theorem hint_7_4_12 : J arc 0 1 = π/4 ∧ ¬ DifferentiableWithinAt ℝ arc (Icc 0 1) 1 ∧
    ¬ Bnd (deriv arc) 0 1 := by
  have l : (-1:ℝ) < 1 := by norm_num
  have T := exercise_7_2_19_a (f := arc) zero_lt_one
    (theorem_7_2_6 l (by unfold arc; fun_prop)) (fun x _ => by simp [arc])
  have E : J arc (-1) 1 = π/2 := integral_sqrt_one_sub_sq
  refine ⟨by linarith,fun H => ?_,?_⟩
  · have U := (H.hasDerivWithinAt.pow 2).add ((p170_l55 1).hasDerivWithinAt (s := Icc 0 1))
    have V : HasDerivWithinAt (fun x => arc x^2+x^2) 0 (Icc 0 1) 1 :=
      (hasDerivWithinAt_const _ _ (1:ℝ)).congr_of_mem (by
        intro x i; rw [arc,sq_sqrt (by nlinarith [i.1,i.2])]; ring) (by simp)
    have W := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one 1 (by simp)) U V
    norm_num [arc] at W
  rintro ⟨M,p,B⟩
  let t := 1/(2*(M+1))
  have u : 0 < t := by unfold t; positivity
  have v : t < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  let x := √(1-t^2)
  have A : x^2 = 1-t^2 := sq_sqrt (by nlinarith)
  have N : 0 < 1-x^2 := by nlinarith
  have i : x ∈ Icc (0:ℝ) 1 := ⟨sqrt_nonneg _,by nlinarith⟩
  have C := B x i
  have D : deriv arc x = -x/arc x := (arcD N 0 (by decide)).deriv
  rw [D,arc,show 1-x^2 = t^2 by linarith,sqrt_sq u.le,abs_div,abs_neg,abs_of_nonneg i.1,
    abs_of_pos u,div_le_iff₀ u] at C
  have Z : M*t < 1/2 := by unfold t; field_simp; linarith
  nlinarith [i.1]

theorem arcConcave : ConcaveOn ℝ (Icc 0 1) arc := by
  have H (x) (i : x ∈ Ioo (0:ℝ) 1) : 0 < 1-x^2 := by nlinarith [i.1,i.2]
  have U (x) (i : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (deriv arc) (-1/arc x^3) x := by
    apply (arcD (H x i) 1 (by decide)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds i.1 i.2] with y j
    exact (arcD (H y j) 0 (by decide)).deriv
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (by unfold arc; fun_prop) <;> rw [interior_Icc]
  · exact fun x i => (arcD (H x i) 0 (by decide)).differentiableAt.differentiableWithinAt
  · exact fun x i => (U x i).differentiableAt.differentiableWithinAt
  intro x i
  change deriv (deriv arc) x ≤ 0
  rw [(U x i).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (sqrt_nonneg _) 3)

theorem p383_l74 :
    (∀ x ∈ Ioo (0:ℝ) 1, arcJet 2 x < 0 ∧
      ∀ k < 4, HasDerivAt (arcJet k) (arcJet (k+1) x) x) ∧
    ∀ B : ℝ, ∃ x ∈ Ioo (0:ℝ) 1, B < |arcJet 2 x| ∧ B < |arcJet 4 x| := by
  constructor
  · intro x i
    have h : 0 < 1-x^2 := by nlinarith [i.1,i.2]
    have e : 0 < arc x := sqrt_pos.mpr h
    exact ⟨div_neg_of_neg_of_pos (by norm_num) (pow_pos e 3),arcD h⟩
  intro B
  let t := 1/(|B|+2)
  have h : 0 < t := by unfold t; positivity
  have k : t < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [abs_nonneg B])
  let x := √(1-t^2)
  have u : x^2 = 1-t^2 := sq_sqrt (by nlinarith)
  have w : arc x = t := by rw [arc,show 1-x^2 = t^2 by linarith,sqrt_sq h.le]
  refine ⟨x,⟨sqrt_pos.mpr (by nlinarith),by nlinarith⟩,?_⟩
  have T : |B| * t < 1 := by unfold t; field_simp; linarith
  have H (n : ℕ) : B*t^(n+1) < 1 := by
    rw [pow_succ,← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg h.le n)).trans
        (mul_le_of_le_one_right (abs_nonneg B) (pow_le_one₀ h.le k.le))) h.le) T
  change B < |-1/arc x^3| ∧ B < |-3*(1+4*x^2)/arc x^7|
  rw [w,abs_div,abs_div,abs_of_pos (pow_pos h 3),abs_of_pos (pow_pos h 7),
    lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor
  · simpa using H 2
  have b : B*t^7 < 1 := H 6
  rw [abs_of_nonpos (by nlinarith)]; nlinarith [sq_nonneg x]

theorem exercise_7_4_12 (n : ℕ) (p : 0 < n) :
    trap arc 0 1 n ≤ π/4 ∧ π/4 ≤ midpointRule arc 0 1 n ∧
    trap arc 0 1 8 = (4+√63+√60+√55+√48+√39+√28+√15)/64 ∧
    midpointRule arc 0 1 8 = (√255+√247+√231+√207+√175+√135+√87+√31)/128 := by
  obtain ⟨u,v⟩ := concaveGrid zero_lt_one (by unfold arc; fun_prop) arcConcave p p
  rw [hint_7_4_12.1] at u v
  refine ⟨u,v,?_,?_⟩
  · have E (k : ℝ) : arc (k/8) = √(64-k^2)/8 := by
      rw [arc,show 1-(k/8)^2 = (64-k^2)/64 by ring,sqrt_div' _ (by norm_num)]
      rw [show √(64:ℝ) = 8 by exact Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num) |>.mpr (by norm_num)]
    simp only [trap,trapezoidal_integral,Nat.cast_ofNat,sub_zero,zero_add]
    norm_num only [Nat.reduceSub,Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,
      Nat.cast_ofNat,one_mul,mul_one,E]
    norm_num [arc]
    ring
  have E (k : ℝ) : arc (0+(k+1/2)*pitch 0 1 8) = √(256-(2*k+1)^2)/16 := by
    rw [arc,show 1-(0+(k+1/2)*pitch 0 1 8)^2 = (256-(2*k+1)^2)/256 by norm_num [pitch]; ring,
      sqrt_div' _ (by norm_num)]; rw [show √(256:ℝ) = 16 by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 256),sqrt_nonneg 256]]
  simp only [midpointRule,Finset.sum_range_succ,E]
  norm_num [pitch]
  ring

theorem cutFacts : 0 < cut ∧ cut^2 = 1/2 ∧ cut < 1 ∧ arc cut = cut := by
  have p : 0 < cut := by unfold cut; positivity
  have e : cut^2 = 1/2 := by rw [cut,div_pow,sq_sqrt (by norm_num)]; norm_num
  exact ⟨p,e,by nlinarith,by rw [arc,show 1-cut^2 = cut^2 by linarith,sqrt_sq p.le]⟩

theorem hint_7_4_13 :
    J arc 0 cut = π/8+1/4 ∧ Smooth arcJet 4 0 cut ∧
    (∀ x ∈ Icc 0 cut, |arcJet 2 x| ≤ (√2)^3 ∧ |arcJet 4 x| ≤ 9*(√2)^7) := by
  obtain ⟨p,E,q,R⟩ := cutFacts
  have H (x) (i : x ∈ Icc 0 cut) : 0 < 1-x^2 := by nlinarith [i.1,i.2]
  have U : Smooth arcJet 4 0 cut := ⟨fun k j x i => (arcD (H x i) k j).hasDerivWithinAt,
    (by simp [arcJet,arc]; fun_prop (disch := intro x i; exact pow_ne_zero _ (sqrt_pos.mpr (H x (by simpa [cut,one_div] using i))).ne'))⟩
  refine ⟨?_,U,fun x i => ?_⟩
  · let P x := (x*arc x+arcsin x)/2
    have D : Relative P arc (Icc 0 cut) := by
      intro x i
      have B := sqrt_pos.mpr (H x i)
      have A : HasDerivAt arc (-x/arc x) x := arcD (H x i) 0 (by decide)
      convert ((((hasDerivAt_id' x).mul A).add (hasDerivAt_arcsin
        (by linarith [i.1] : x ≠ -1) (by linarith [i.2]))).div_const 2).hasDerivWithinAt using 1 <;> try rfl
      unfold arc; field_simp; nlinarith [sq_sqrt (H x i).le]
    have Z : arcsin cut = π/4 := by
      rw [show cut = sin (π/4) by rw [sin_pi_div_four,cut]; field_simp; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
      exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [HasR.val p (noExceptions p (show ContinuousOn arc (Icc 0 cut) from smoothZero U) D)]
    change (cut * arc cut + arcsin cut)/2 - (0 * arc 0 + arcsin 0)/2 = _
    rw [R,Z,arcsin_zero]; nlinarith
  have B : 1/√2 ≤ arc x := by
    change cut ≤ arc x
    rw [← R]; apply sqrt_le_sqrt; nlinarith [i.1,i.2]
  have V : 0 < arc x := sqrt_pos.mpr (H x i)
  have W : 1 ≤ √2*arc x := by linarith [(div_le_iff₀ (by positivity)).mp B]
  change |-1/arc x^3| ≤ _ ∧ |-3*(1+4*x^2)/arc x^7| ≤ _
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < arc x^3),
    abs_of_pos (by positivity : 0 < arc x^7),div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have Y := one_le_pow₀ W (n := 7)
  rw [mul_pow] at Y
  constructor
  · simpa [mul_pow] using one_le_pow₀ W (n := 3)
  rw [abs_of_nonpos (by nlinarith)]
  nlinarith [i.1,i.2]

theorem exercise_7_4_13 (n : ℕ) (p : 0 < n) :
    |J arc 0 cut-trap arc 0 cut n| ≤ 1/(12*n^2) ∧
    (Even n → |J arc 0 cut-simpson arc 0 cut n| ≤ 1/(10*n^4)) ∧
    |π-(8*simpson arc 0 cut 256-2)| < 0.0000000002 ∧ |π-3.14159265| < 0.000000005 := by
  obtain ⟨K,H,B⟩ := hint_7_4_13
  have A : Smooth arcJet 2 0 cut := ⟨fun k h => H.1 k (by omega),
    fun x i => (H.1 2 (by decide) _ i).continuousWithinAt⟩
  have T := corollary_7_4_4 cutFacts.1 p A fun x i => (B x i).1
  have S (j : ℕ) (u : 0 < j) (e : Even j) :
      |J arc 0 cut-simpson arc 0 cut j| ≤ 1/(10*j^4) := by
    rw [abs_sub_comm]
    convert corollary_7_4_9 cutFacts.1 u e H (fun x i => (B x i).2) using 1 <;> try rfl
    unfold cut; field_simp <;> ring_nf
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨?_,S n p,?_,by rw [abs_lt]; constructor <;> linarith [pi_gt_d20,pi_lt_d20]⟩
  · rw [abs_sub_comm]; convert T using 1 <;> try rfl
    unfold cut; field_simp <;> ring
  have Q := abs_le.mp (S 256 (by decide) ⟨128,rfl⟩)
  rw [K] at Q
  change -(1/(10*(256:ℝ)^4)) ≤ π/8+1/4 - simpson arc 0 cut 256 ∧ π/8+1/4 - simpson arc 0 cut 256 ≤ 1/(10*(256:ℝ)^4) at Q
  rw [abs_lt]; constructor <;> linarith [Q.1,Q.2]

abbrev QuarterCircleRules := @exercise_7_4_12
abbrev ShortArcQuadratures := @exercise_7_4_13
abbrev QuarterCircleEndpoint := @hint_7_4_12
abbrev ArcDerivativeBlowup := @p383_l74
abbrev ShortArcDerivatives := @hint_7_4_13

end
end Bartle.RealAnalysis.Chapter07
