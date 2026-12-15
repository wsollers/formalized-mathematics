import Bartle.RealAnalysis.Chapter07.Primitives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Chapter06 Set Filter Real MeasureTheory
open Finset (sum_range_succ sum_add_distrib sum_sub_distrib sum_congr mem_range)
variable {a b c d h u v x L K : ℝ} {f g : ℝ → ℝ} {m n : ℕ}

abbrev pitch (a b : ℝ) (n : ℕ) := (b-a)/n
abbrev node (a b : ℝ) (n i : ℕ) := a+i*pitch a b n
abbrev Lrule (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  pitch a b n * ∑ i ∈ Finset.range n, f (node a b n i)
abbrev Rrule (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  pitch a b n * ∑ i ∈ Finset.range n, f (node a b n (i+1))
abbrev trap (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) := trapezoidal_integral f n a b
abbrev midpointRule (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  pitch a b n * ∑ i ∈ Finset.range n, f (a+(i+1/2:ℝ)*pitch a b n)
abbrev combine (r : ℝ → ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, r (node a b n i) (node a b n (i+1))

abbrev tr (f : ℝ → ℝ) (a b : ℝ) := (b-a)*(f a+f b)/2
abbrev mpanel (f : ℝ → ℝ) (a b : ℝ) := (b-a)*f ((a+b)/2)
abbrev spanel (f : ℝ → ℝ) (a b : ℝ) := (b-a)*(f a+4*f ((a+b)/2)+f b)/6
abbrev simpson (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) := combine (spanel f) a b (n/2)

theorem finalNode (a b : ℝ) (p : 0 < n) : node a b n n = b := by
  unfold node pitch; field_simp; ring
theorem nodeWidth (a b : ℝ) (n i : ℕ) : node a b n (i+1)-node a b n i = pitch a b n := by
  unfold node; push_cast; ring
theorem nodeOrder (l : a < b) (p : 0 < n) : StrictMono (node a b n) :=
  fun i j h => add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h)
    (div_pos (sub_pos.mpr l) (by positivity))) _
theorem grid (l : a < b) (p : 0 < n) {i : ℕ} (h : i < n) :
    a ≤ node a b n i ∧ node a b n i < node a b n (i+1) ∧ node a b n (i+1) ≤ b :=
  ⟨by simpa [node] using (nodeOrder l p).monotone (Nat.zero_le i),
   nodeOrder l p (Nat.lt_succ_self i),((nodeOrder l p).monotone h).trans_eq (finalNode a b p)⟩

theorem gridIntegral (l : a < b) (p : 0 < n) (r : R f a b) : combine (J f) a b n = J f a b := by
  have H (i) (t : i < n) := grid l p t
  have E := intervalIntegral.sum_integral_adjacent_intervals (a := node a b n) (n := n)
    (fun i h => ii (H i h).2.1 (corollary_7_2_9 r (H i h).1 (H i h).2.1 (H i h).2.2))
  rw [finalNode a b p,show node a b n 0 = a by simp [node]] at E
  exact E

theorem p232_l36 (f : ℝ → ℝ) (a b : ℝ) (p : 0 < n) :
    Rrule f a b n-Lrule f a b n = pitch a b n*(f b-f a) := by
  unfold Rrule Lrule
  rw [← mul_sub,← sum_sub_distrib,Finset.sum_range_sub (fun i => f (node a b n i)),finalNode a b p]
  simp [node]

theorem trapCells (f : ℝ → ℝ) (a b : ℝ) (p : 0 < n) :
    trap f a b n = combine (tr f) a b n := by
  have H := sum_trapezoidal_integral_adjacent_intervals (f := f) (a := a) (h := pitch a b n) p
  rw [show a+n*pitch a b n = b from finalNode a b p] at H
  rw [trap,← H,combine]
  refine sum_congr rfl fun i _ => ?_
  rw [trapezoidal_integral_one]; simp [node,tr]; ring

theorem midCells (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    midpointRule f a b n = combine (mpanel f) a b n := by
  unfold midpointRule combine mpanel
  rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [nodeWidth]; congr 2; unfold node; push_cast; ring

theorem p232_l45 (f : ℝ → ℝ) (a b : ℝ) (p : 0 < n) :
    trap f a b n = (Lrule f a b n+Rrule f a b n)/2 := by
  rw [trapCells _ _ _ p,Lrule,Rrule,combine,← mul_add,← sum_add_distrib,Finset.mul_sum,Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [tr,nodeWidth]

theorem p232_l53 (l : a < b) (p : 0 < n) (m : p161_l32 f (Icc a b)) :
    J f a b ∈ uIcc (Lrule f a b n) (Rrule f a b n) := by
  rw [← gridIntegral l p (theorem_7_2_7 l m),Lrule,Rrule,Finset.mul_sum,Finset.mul_sum]
  have H (i) (j : i ∈ Finset.range n) := grid l p (mem_range.mp j)
  rcases m with m|m
  · apply Icc_subset_uIcc
    constructor
    · apply Finset.sum_le_sum
      intro i j; obtain ⟨A,B,C⟩ := H i j
      have K := m.mono (Icc_subset_Icc A C)
      rw [mul_comm,← nodeWidth a b n i]
      exact theorem_7_1_4_c B (example_7_1_3_a _ _ _) (value B (theorem_7_2_7 B (.inl K)))
        (fun _ t => K (left_mem_Icc.mpr B.le) t t.1)
    apply Finset.sum_le_sum
    intro i j; obtain ⟨A,B,C⟩ := H i j
    have K := m.mono (Icc_subset_Icc A C)
    rw [mul_comm,← nodeWidth a b n i]
    exact theorem_7_1_4_c B (value B (theorem_7_2_7 B (.inl K))) (example_7_1_3_a _ _ _)
      (fun _ t => K t (right_mem_Icc.mpr B.le) t.2)
  rw [uIcc_comm]; apply Icc_subset_uIcc
  constructor
  · apply Finset.sum_le_sum
    intro i j; obtain ⟨A,B,C⟩ := H i j
    have K := m.mono (Icc_subset_Icc A C)
    rw [mul_comm,← nodeWidth a b n i]
    exact theorem_7_1_4_c B (example_7_1_3_a _ _ _) (value B (theorem_7_2_7 B (.inr K)))
      (fun _ t => K t (right_mem_Icc.mpr B.le) t.2)
  apply Finset.sum_le_sum
  intro i j; obtain ⟨A,B,C⟩ := H i j
  have K := m.mono (Icc_subset_Icc A C)
  rw [mul_comm,← nodeWidth a b n i]
  exact theorem_7_1_4_c B (value B (theorem_7_2_7 B (.inr K))) (example_7_1_3_a _ _ _)
    (fun _ t => K (left_mem_Icc.mpr B.le) t t.1)

theorem p232_l49 (l : a < b) (p : 0 < n) :
    (MonotoneOn f (Icc a b) → J f a b ∈ Icc (Lrule f a b n) (Rrule f a b n)) ∧
    (AntitoneOn f (Icc a b) → J f a b ∈ Icc (Rrule f a b n) (Lrule f a b n)) := by
  have z : 0 < pitch a b n := div_pos (sub_pos.mpr l) (by positivity)
  constructor
  · intro H
    have U := p232_l53 l p (.inl H)
    have diff := p232_l36 f a b p
    have nonneg := mul_nonneg z.le (sub_nonneg.mpr (H (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l.le))
    rwa [uIcc_of_le (show Lrule f a b n ≤ Rrule f a b n by linarith)] at U
  intro H
  have U := p232_l53 l p (.inr H)
  have diff := p232_l36 f a b p
  have nonpos := mul_nonpos_of_nonneg_of_nonpos z.le (sub_nonpos.mpr (H (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l.le))
  rwa [uIcc_of_ge (show Rrule f a b n ≤ Lrule f a b n by linarith)] at U

theorem theorem_7_4_1 (l : a < b) (p : 0 < n) (m : p161_l32 f (Icc a b)) :
    |J f a b-trap f a b n| ≤ |f b-f a| * ((b-a)/(2*n)) := by
  have H := p232_l53 l p m
  rw [p232_l45 _ _ _ p,show |f b-f a| * ((b-a)/(2*n)) = |Rrule f a b n-Lrule f a b n|/2 by
    rw [p232_l36 _ _ _ p,abs_mul,abs_of_pos (div_pos (sub_pos.mpr l) (by positivity) :
      0 < pitch a b n)]; ring]
  unfold uIcc at H; rw [mem_Icc] at H
  rw [abs_le]; cases le_total (Lrule f a b n) (Rrule f a b n) <;>
    simp [min_def,max_def] at H <;> split_ifs at H <;>
    constructor <;> linarith [le_abs_self (Rrule f a b n-Lrule f a b n),neg_le_abs (Rrule f a b n-Lrule f a b n)]

theorem p233_l40 (l : a < b) (m c : ℝ) :
    HasR (fun x => m*x+c) a b (tr (fun x => m*x+c) a b) := by
  convert theorem_7_1_4_b (theorem_7_1_4_a (example_7_3_2_a l) m)
    (example_7_1_3_a c a b) using 1 <;> first | rfl | (unfold tr; ring)

theorem p233_l32 (l : a < b) (p : 0 < n) (f : ℝ → ℝ) :
    ∃ g, ContinuousOn g (Icc a b) ∧ (∀ i ≤ n, g (node a b n i) = f (node a b n i)) ∧
      ∀ i < n, ∃ m c, EqOn g (fun x => m*x+c) (Icc (node a b n i) (node a b n (i+1))) := by
  have z : 0 < pitch a b n := div_pos (sub_pos.mpr l) (by positivity)
  obtain ⟨_,g,H,C,W⟩ := figure_5_4_4 a z.le n f
  have e : knot a (pitch a b n) n = b := finalNode a b p
  refine ⟨g,by rwa [e] at C,fun i t => ?_,fun i t => ?_⟩
  · rcases t.eq_or_lt with rfl|h
    · exact W
    rw [(H i h).2 (left_mem_Icc.mpr (grid l p h).2.1.le)]
    simp [chord,knot,node]
  let u := node a b n i
  let v := node a b n (i+1)
  let m := (f v-f u)/(v-u)
  refine ⟨m,f u-m*u,fun x j => ?_⟩
  rw [(H i t).2 j]
  change f u+(x-u)/(v-u)*(f v-f u) = _
  unfold m; ring

theorem p233_l53_corrected (l : a < b) (p : 0 < n) (C : ContinuousOn g (Icc a b))
    (w : ∀ i ≤ n, g (node a b n i) = f (node a b n i))
    (A : ∀ i < n, ∃ m c, EqOn g (fun x => m*x+c) (Icc (node a b n i) (node a b n (i+1)))) :
    J g a b = trap f a b n := by
  rw [← gridIntegral l p (theorem_7_2_6 l C),trapCells _ _ _ p]
  apply sum_congr rfl
  intro i j; have t := mem_range.mp j
  obtain ⟨m,c,K⟩ := A i t
  have z := (grid l p t).2.1
  have left := K (left_mem_Icc.mpr z.le)
  have right := K (right_mem_Icc.mpr z.le)
  dsimp only at left right
  rw [HasR.val z ((p233_l40 z m c).congr K.symm),tr,tr,
    ← left,← right,w i t.le,w (i+1) t]

theorem p233_l53_counterexample :
    let f := fun _ : ℝ => (1:ℝ)
    ContinuousOn f (Icc 0 2) ∧ J f 0 2 ≠
      pitch 0 2 2*((f 0+f 2)/2+∑ i ∈ Finset.range (1-1), f (node 0 2 2 (i+1))) := by
  intro f
  refine ⟨continuousOn_const,?_⟩
  unfold f
  rw [HasR.val (by norm_num) (example_7_1_3_a 1 0 2)]
  norm_num [pitch]

theorem p234_l49_corrected (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    midpointRule f a b (n+1) =
      pitch a b (n+1)*((∑ i ∈ Finset.range n, f (a+(i+1/2:ℝ)*pitch a b (n+1)))+
        f (a+((n+1:ℝ)-1/2)*pitch a b (n+1))) := by
  rw [midpointRule,sum_range_succ,show (n:ℝ)+1/2 = (n+1:ℝ)-1/2 by ring]

theorem p234_l49_counterexample :
    midpointRule id 0 3 3 ≠ pitch 0 3 3*(1/2+3/2+0*(3-1/2)*pitch 0 3 3) := by
  norm_num [midpointRule,pitch,sum_range_succ]

theorem figure_7_4_1 (l : a < b) (f : ℝ → ℝ) (m : ℝ) :
    HasR (fun x => f ((a+b)/2)+m*(x-(a+b)/2)) a b (mpanel f a b) := by
  convert (p233_l40 l m (f ((a+b)/2)-m*((a+b)/2))).congr
    (g := fun x => f ((a+b)/2)+m*(x-(a+b)/2)) (by intro x _; ring) using 1
  unfold mpanel tr; ring

theorem p235_l24_counterexample :
    pitch 0 3 3 = 1 ∧ (0+(2-1)*2:ℝ) ≠ node 0 3 3 (2-1) := by norm_num [node,pitch]

theorem p235_l24_corrected (a b : ℝ) (n k : ℕ) (q : 0 < k) :
    node a b n (k-1) = a+(k-1:ℝ)*pitch a b n ∧
    (node a b n (k-1)+node a b n k)/2 = a+(k-1/2:ℝ)*pitch a b n := by
  simp only [node,Nat.cast_sub q,Nat.cast_one]
  exact ⟨by trivial,by ring⟩

theorem p235_l69 (p : 0 < h) (y z w : ℝ) :
    ∃ A B C : ℝ, let q := fun t => A*t^2+B*t+C
      q (-h) = y ∧ q 0 = z ∧ q h = w ∧ HasR q (-h) h (h/3*(y+4*z+w)) := by
  have l : -h < h := by linarith
  let A := (y+w-2*z)/(2*h^2)
  let B := (w-y)/(2*h)
  refine ⟨A,B,z,?_⟩
  dsimp only
  refine ⟨by unfold A B; field_simp; ring,by ring,by unfold A B; field_simp; ring,?_⟩
  convert theorem_7_1_4_b (theorem_7_1_4_b (theorem_7_1_4_a (exercise_7_3_2 l 2) A)
    (theorem_7_1_4_a (example_7_3_2_a l) B)) (example_7_1_3_a z (-h) h) using 1 <;> try rfl
  unfold A B; norm_num; field_simp; ring

theorem pairSum (r : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), r i = ∑ j ∈ Finset.range n, (r (2*j)+r (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]; ring

theorem exercise_7_4_9 (f : ℝ → ℝ) (a b : ℝ) (p : 0 < n) :
    trap f a b (2*n) = (midpointRule f a b n+trap f a b n)/2 := by
  rw [trapCells _ _ _ (by positivity : 0 < 2*n),midCells,trapCells _ _ _ p]
  unfold combine; rw [pairSum,← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  have A : node a b (2*n) (2*j) = node a b n j := by unfold node pitch; push_cast; ring
  have B : node a b (2*n) (2*j+1) = (node a b n j+node a b n (j+1))/2 := by
    unfold node pitch; push_cast; ring
  have C : node a b (2*n) (2*j+1+1) = node a b n (j+1) := by unfold node pitch; push_cast; ring
  rw [A,B,C]; unfold tr mpanel; ring

theorem exercise_7_4_10 (f : ℝ → ℝ) (a b : ℝ) (p : 0 < n) :
    simpson f a b (2*n) = 2/3*midpointRule f a b n+1/3*trap f a b n := by
  rw [simpson,Nat.mul_div_cancel_left _ (by decide : 0 < 2),midCells,trapCells _ _ _ p]
  unfold combine
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold spanel tr mpanel; ring

theorem p236_l13 (f : ℝ → ℝ) (a b : ℝ) (p : 0 < n) :
    simpson f a b (2*n) = pitch a b (2*n)/3*
      (f a+4*(∑ j ∈ Finset.range n, f (node a b (2*n) (2*j+1)))+
        2*(∑ j ∈ Finset.range (n-1), f (node a b (2*n) (2*(j+1))))+f b) := by
  have O (j : ℕ) : node a b (2*n) (2*j+1) = a+(j+1/2:ℝ)*pitch a b n := by
    unfold node pitch; push_cast; ring
  have E (j : ℕ) : node a b (2*n) (2*(j+1)) = a+((j:ℝ)+1)*(b-a)/n := by
    unfold node pitch; push_cast; ring
  rw [exercise_7_4_10 _ _ _ p,midpointRule,trap,trapezoidal_integral]
  simp only [O,E,pitch,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem p237_l12 (f : ℝ → ℝ) (a b : ℝ) :
    trap f a b 1 = tr f a b ∧ midpointRule f a b 1 = mpanel f a b := by
  rw [midCells]; simp [trap,trapezoidal_integral_one,tr,combine,node,pitch,mpanel]; ring

theorem p237_l14 (f : ℝ → ℝ) (a b : ℝ) (j : ℕ) :
    trap f a b (2^(j+1)) = (midpointRule f a b (2^j)+trap f a b (2^j))/2 ∧
    simpson f a b (2^(j+1)) = 2/3*midpointRule f a b (2^j)+1/3*trap f a b (2^j) := by
  rw [pow_succ',exercise_7_4_9 _ _ _ (by positivity),exercise_7_4_10 _ _ _ (by positivity)]
  exact ⟨rfl,rfl⟩

abbrev EqualPitch := @pitch
abbrev EqualNodes := @node
abbrev IncreasingGridNodes := @nodeOrder
abbrev UniformFinalNode := @finalNode
abbrev UniformLeftRule := @Lrule
abbrev UniformRightRule := @Rrule
abbrev EndpointRuleDifference := @p232_l36
abbrev CompositeTrapezoid := @trap
abbrev MeanOfEndpointRules := @p232_l45
abbrev MonotoneBracket := @p232_l49
abbrev MonotoneTrapezoidBound := @theorem_7_4_1
abbrev UniformChordInterpolant := @p233_l32
abbrev AffineTrapezoidArea := @p233_l40
abbrev TruncatedInteriorNodes := @p233_l53_counterexample
abbrev ChordIntegralTrapezoid := @p233_l53_corrected
abbrev CompositeMidpoint := @midpointRule
abbrev MissingMidpointOffset := @p234_l49_counterexample
abbrev LastMidpointSample := @p234_l49_corrected
abbrev TangentRectangleEquality := @figure_7_4_1
abbrev MisplacedTangentEndpoint := @p235_l24_counterexample
abbrev TangentCellCoordinates := @p235_l24_corrected
abbrev QuadraticPanelIntegral := @p235_l69
abbrev CompositeSimpson := @simpson
abbrev SimpsonWeights := @p236_l13
abbrev InitialQuadraturePair := @p237_l12
abbrev DyadicQuadratureUpdates := @p237_l14
abbrev DoubleTrapezoid := @exercise_7_4_9
abbrev DoubleSimpson := @exercise_7_4_10

end
end Bartle.RealAnalysis.Chapter07
