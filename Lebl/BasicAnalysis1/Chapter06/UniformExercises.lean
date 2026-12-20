import Lebl.BasicAnalysis1.Chapter06.UniformNorm
import Lebl.BasicAnalysis1.Chapter05.Averages
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter05
open scoped Topology
variable {α : Type*} {S T : Set α} {F G H : ℕ → α → ℝ} {f g : α → ℝ}

def expScale (n : ℕ) (x : ℝ) := Real.exp (x/idx n)/idx n

theorem exercise_6_1_2_a : PW expScale (fun _ => 0) univ := by
  intro x _
  simpa [expScale,reciprocal,div_eq_mul_inv,Lim] using
    ((example_2_1_4.const_mul x).rexp.mul example_2_1_4)
abbrev ExponentialPointwiseDecay := exercise_6_1_2_a

theorem exercise_6_1_2_b : ¬UC expScale (fun _ => 0) univ := by
  intro h
  obtain ⟨n,w⟩ := p229_l35.mp h 1 one_pos
  have k := w n le_rfl (idx n*idx n) (mem_univ _)
  have p := idxPos n
  rw [sub_zero,expScale,mul_div_cancel_right₀ _ p.ne',abs_of_pos (by positivity),
    div_lt_iff₀ p] at k
  linarith [Real.add_one_le_exp (idx n)]
abbrev ExponentialNotUniform := exercise_6_1_2_b

theorem exercise_6_1_2_c : UC expScale (fun _ => 0) (Icc 0 1) := by
  have t : Lim (fun n => Real.exp 1 / idx n) 0 := by
    simpa [reciprocal,div_eq_mul_inv] using example_2_1_4.const_mul (Real.exp 1)
  refine uniformMajorant t fun n x hx => ?_
  have p := idxPos n
  rw [sub_zero,expScale,abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    ((div_le_iff₀ p).mpr (by unfold idx; linarith [hx.2,Nat.cast_nonneg (α := ℝ) n]))) p.le
abbrev ExponentialUniformOnUnit := exercise_6_1_2_c

theorem exercise_6_1_3 (h : UC F f S) (i : T ⊆ S) : UC F f T := h.mono i
abbrev UniformRestriction := @exercise_6_1_3
theorem exercise_6_1_4 (h : PW F f S) (i : PW G g S) :
    PW (fun n x => F n x+G n x) (fun x => f x+g x) S :=
  fun x hx => (h x hx).add (i x hx)
abbrev PointwiseAddition := @exercise_6_1_4
theorem exercise_6_1_5 (h : UC F f S) (i : UC G g S) :
    UC (fun n x => F n x+G n x) (fun x => f x+g x) S := h.add i
abbrev UniformAddition := @exercise_6_1_5

def slide (n : ℕ) (x : ℝ) := x+reciprocal n
theorem p232_l111 : UC slide id univ ∧
    ∀ n, 2 ≤ slide n (idx n) * slide n (idx n) - idx n * idx n := by
  refine ⟨uniformMajorant example_2_1_4 ?_,fun n => ?_⟩
  · intro n x _
    simp [slide,abs_of_pos (idxPos n),abs_of_pos (show 0 < reciprocal n from one_div_pos.mpr (idxPos n))]
  have w : idx n * reciprocal n = 1 := by
    unfold reciprocal; field_simp [(idxPos n).ne']
  unfold slide
  nlinarith [sq_nonneg (reciprocal n)]
abbrev TranslationSquareError := p232_l111

theorem exercise_6_1_6 :
    UC slide id univ ∧ ¬UC (fun n x => slide n x * slide n x) (fun x => x*x) univ := by
  refine ⟨p232_l111.1,fun h => ?_⟩
  obtain ⟨n,t⟩ := p229_l35.mp h 1 one_pos
  have k := (abs_lt.mp (t n le_rfl (idx n) (mem_univ _))).2
  linarith [p232_l111.2 n]
abbrev SquaringTranslationsFails := exercise_6_1_6

theorem exercise_6_1_7 (h : UC G (fun _ => 0) S)
    (w : ∀ n, ∀ x ∈ S, |F n x-f x| ≤ G n x) : UC F f S := by
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,k⟩ := p229_l35.mp h ε he
  refine ⟨N,fun n hn x hx => (w n x hx).trans_lt ?_⟩
  simpa using (abs_lt.mp (k n hn x hx)).2
abbrev UniformComparison := @exercise_6_1_7

theorem exercise_6_1_8 (h : UC F f S) (k : UC H f S)
    (w : ∀ n, ∀ x ∈ S, F n x ≤ G n x ∧ G n x ≤ H n x) : UC G f S := by
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,t⟩ := p229_l35.mp h ε he
  obtain ⟨M,s⟩ := p229_l35.mp k ε he
  refine ⟨max N M,fun n hn x hx => abs_lt.mpr ?_⟩
  obtain ⟨i,j⟩ := w n x hx
  constructor <;> linarith [(abs_lt.mp (t n (le_max_left _ _ |>.trans hn) x hx)).1,
    (abs_lt.mp (s n (le_max_right _ _ |>.trans hn) x hx)).2]
abbrev UniformSqueeze := @exercise_6_1_8

theorem exercise_6_1_9 {u : ℕ → ℝ → ℝ} (h : ∀ n, MonotoneOn (u n) (Icc 0 1))
    (z : ∀ n, u n 0 = 0) (t : Lim (fun n => u n 1) 0) : UC u (fun _ => 0) (Icc 0 1) := by
  refine uniformMajorant t fun n x hx => ?_
  have i := h n (left_mem_Icc.mpr zero_le_one) hx hx.1
  rw [z n] at i
  rw [sub_zero,abs_of_nonneg i]
  exact h n hx (right_mem_Icc.mpr zero_le_one) hx.2
abbrev IncreasingEndpointControl := @exercise_6_1_9

def Peaks (u : ℕ → ℝ → ℝ) := ∃ x : ℕ → ℝ, Function.Injective x ∧
  ∀ n, x n ∈ Icc (0:ℝ) 1 ∧ u n (x n) = 1

theorem exercise_6_1_10_a : ∃ u, Peaks u ∧ PW u (fun _ => 0) (Icc 0 1) := by
  have j : Function.Injective reciprocal := by
    intro i j h
    simpa [reciprocal,one_div,idx] using h
  refine ⟨fun n x => if x = reciprocal n then 1 else 0,
    ⟨reciprocal,j,fun n => ⟨⟨(one_div_pos.mpr (idxPos n)).le,
      (le_abs_self _).trans (p051_l23.1 n)⟩,if_pos rfl⟩⟩,fun x _ => ?_⟩
  apply tendsto_const_nhds.congr'
  by_cases e : ∃ m, x = reciprocal m
  · obtain ⟨m,rfl⟩ := e
    filter_upwards [eventually_gt_atTop m] with n hn
    exact (if_neg (j.ne hn.ne)).symm
  · exact Eventually.of_forall fun n => (if_neg (fun k => e ⟨n,k⟩)).symm
abbrev MovingPointsVanish := exercise_6_1_10_a
theorem exercise_6_1_10_b : ¬∃ u, Peaks u ∧ UC u (fun _ => 0) (Icc 0 1) := by
  rintro ⟨u,⟨x,_,t⟩,h⟩
  obtain ⟨n,k⟩ := p229_l35.mp h 1 one_pos
  simpa [(t n).2] using k n le_rfl (x n) (t n).1
abbrev MovingPointsPreventUniformity := exercise_6_1_10_b

def flat (a b : ℝ) (h : ℝ → ℝ) (x : ℝ) := h (max a (min b x))
theorem p233_l36 {a b : ℝ} {h : ℝ → ℝ} (e : a ≤ b) (t : ContinuousOn h (Icc a b)) :
    Continuous (flat a b h) ∧ EqOn (flat a b h) h (Icc a b) ∧
    (∀ x ≤ a, flat a b h x = h a) ∧ (∀ x ≥ b, flat a b h x = h b) := by
  refine ⟨t.comp_continuous (by fun_prop : Continuous (fun x : ℝ => max a (min b x)))
    (fun x => ⟨le_max_left ..,max_le e (min_le_left ..)⟩),?_,?_,?_⟩
  · intro x hx; simp [flat,min_eq_right hx.2,max_eq_right hx.1]
  · intro x hx; simp [flat,min_eq_right (hx.trans e),max_eq_left hx]
  · intro x hx; simp [flat,min_eq_left hx,max_eq_right e]
abbrev ContinuousFlatExtension := @p233_l36

theorem exercise_6_1_11 {a b : ℝ} {h : ℝ → ℝ} (e : a ≤ b) (t : ContinuousOn h (Icc a b)) :
    UC (fun n x => idx n/2 * area (flat a b h) (x-reciprocal n) (x+reciprocal n))
      h (Icc a b) := by
  obtain ⟨c,w,_⟩ := p233_l36 e t
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨δ,d,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (c.continuousOn
      (s := Icc (a-1) (b+1)))) ε he
  obtain ⟨N,v⟩ := eventually_atTop.mp (example_2_1_4.eventually (gt_mem_nhds d))
  refine ⟨N,fun n hn x hx => ?_⟩
  have p := idxPos n
  have i : 0 < reciprocal n := one_div_pos.mpr p
  have j := (le_abs_self _).trans (p051_l23.1 n)
  obtain ⟨y,hy,q⟩ := exercise_5_2_4 (show x-reciprocal n < x+reciprocal n by linarith)
    c.continuousOn
  have z := u y (show y ∈ Icc (a-1) (b+1) from
    ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩) x
    ⟨by linarith [hx.1],by linarith [hx.2]⟩ (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hy.1,v n hn],by linarith [hy.2,v n hn]⟩)
  rw [Real.dist_eq,w hx] at z
  rw [q,show idx n/2*(flat a b h y*(x+reciprocal n-(x-reciprocal n))) =
    flat a b h y by unfold reciprocal; field_simp; ring]
  exact z
abbrev ShrinkingWindowApproximation := @exercise_6_1_11

theorem shiftUniform (h : UC F f S) : UC (fun n => F (n+1)) f S := by
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,t⟩ := p229_l35.mp h ε he
  exact ⟨N,fun n hn => t _ (Nat.le_succ_of_le hn)⟩

theorem exercise_6_1_14_a {c : ℝ} (i : 0 ≤ c) (j : c < 1) :
    UC (p228_l18 (fun k x => x^k)) (fun x => 1/(1-x)) (Icc (-c) c) := by
  have h := tendstoUniformlyOn_tsum_nat (f := fun n (x : ℝ) => x^n)
    (s := Icc (-c) c) (summable_geometric_of_lt_one i j) (by
      intro n x hx; rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) n)
  exact shiftUniform (h.congr_right (g := fun x => 1/(1-x)) fun x hx => by
    dsimp only; rw [tsum_geometric_of_abs_lt_one ((abs_le.mpr hx).trans_lt j),one_div])
abbrev UniformGeometricCore := @exercise_6_1_14_a

theorem exercise_6_1_14_b :
    ¬UC (p228_l18 (fun k x => x^k)) (fun x => 1/(1-x)) (Ioo (-1:ℝ) 1) := by
  intro h
  obtain ⟨N,t⟩ := p229_l35.mp h (1/4) (by norm_num)
  have z : Tendsto (fun x : ℝ => x^(N+1)) (𝓝[<] 1) (𝓝 ((1:ℝ)^(N+1))) :=
    (continuous_id.pow _).continuousWithinAt
  have w := le_of_tendsto z (b := (1:ℝ)/2) (by
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
    have u := abs_lt.mp (t N le_rfl x hx)
    have v := abs_lt.mp (t (N+1) (Nat.le_succ N) x hx)
    unfold p228_l18 at u v
    rw [remark_2_5_3] at v
    linarith [u.1,v.2])
  norm_num at w
abbrev NoUniformGeometricDisk := exercise_6_1_14_b

end Lebl.BasicAnalysis1.Chapter06
