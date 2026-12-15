import Bartle.RealAnalysis.Chapter05.Combinations
import Bartle.RealAnalysis.Chapter05.Floors
import Mathlib.Algebra.Module.Rat

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Real Chapter03 Chapter04
variable {f g : ℝ → ℝ} {A : Set ℝ} {b c : ℝ}

theorem exercise_5_2_1_a : Continuous (fun x : ℝ => (x^2+2*x+1)/(x^2+1)) :=
  Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
theorem exercise_5_2_1_b : ContinuousOn (fun x => √(x+√x)) (Ici 0) :=
  (continuousOn_id.add continuous_sqrt.continuousOn).sqrt
theorem exercise_5_2_1_c : ContinuousOn (fun x => √(1+|sin x|)/x) {0}ᶜ :=
  (continuousOn_const.add continuous_sin.continuousOn.abs).sqrt.div continuousOn_id fun _ h => h
theorem exercise_5_2_1_d : Continuous (fun x : ℝ => cos √(1+x^2)) :=
  continuous_cos.comp (continuous_const.add (continuous_id.pow 2)).sqrt
theorem exercise_5_2_2 (h : ContinuousOn f A) (n : ℕ) : ContinuousOn (fun x => f x^n) A := h.pow n
theorem exercise_5_2_3_a : ∃ f g : ℝ → ℝ, ¬ ContinuousAt f 0 ∧ ¬ ContinuousAt g 0 ∧
    ContinuousAt (f+g) 0 := by
  refine ⟨Real.sign,-Real.sign,example_5_1_6_f.2,fun h => example_5_1_6_f.2 ?_,?_⟩
  · simpa using h.neg
  · rw [add_neg_cancel]; exact continuousAt_const

abbrev colors := splitRat (fun _ => 1) (fun _ => -1)
theorem exercise_5_2_3_b : ∃ f g : ℝ → ℝ, ¬ ContinuousAt f 0 ∧ ¬ ContinuousAt g 0 ∧
    ContinuousAt (f*g) 0 := by
  have H : ¬ ContinuousAt colors 0 := fun t =>
    (by norm_num : (1:ℝ) ≠ -1) ((branchTest continuousAt_const continuousAt_const).mp t)
  have E : colors*colors = fun _ => (1:ℝ) := by
    ext x; simp only [Pi.mul_apply,colors,splitRat]; split <;> norm_num
  exact ⟨_,_,H,H,by rw [E]; exact continuousAt_const⟩
theorem exercise_5_2_4 (c : ℝ) : ContinuousAt (fun x => x-stepFloor x) c ↔ c ≠ stepFloor c := by
  rw [← exercise_5_1_4_a]
  constructor
  · intro t
    have e : stepFloor = fun x : ℝ => x-(x-stepFloor x) := by funext x; ring
    rw [e]
    exact continuousAt_id.sub t
  exact fun t => continuousAt_id.sub t

abbrev hole (x : ℝ) : ℝ := if x = 1 then 0 else 2
theorem exercise_5_2_5 : Has univ 0 (fun x => hole (x+1)) 2 ∧ hole (0+1) ≠ 2 ∧
    ContinuousAt (fun x : ℝ => x+1) 0 ∧ ¬ ContinuousAt hole 1 := by
  have t : Has univ 0 (fun x => hole (x+1)) 2 :=
    tendsto_nhds_of_eventually_eq ((inputs univ 0).mono fun x hx => by simp [hole,hx.2])
  have p : ContinuousAt (fun x : ℝ => x+1) 0 := by fun_prop
  have ne : hole (0+1) ≠ 2 := by norm_num [hole]
  refine ⟨t,ne,p,fun h => ne (theorem_4_1_5 (fullAccum 0) (full.mp ?_) t)⟩
  exact (show ContinuousAt hole (0+1) by simpa using h).comp (f := fun x : ℝ => x+1) p
theorem exercise_5_2_6 (p : Has univ c f b) (q : ContinuousAt g b) :
    Has univ c (g ∘ f) (g b) := q.tendsto.comp p
theorem exercise_5_2_7 : ∃ f : ℝ → ℝ, (∀ c ∈ Icc (0:ℝ) 1, ¬ ContinuousWithinAt f (Icc 0 1) c) ∧
    ContinuousOn (fun x => |f x|) (Icc 0 1) := by
  refine ⟨colors,fun c hc t => ?_,(continuousOn_const (c := (1:ℝ))).congr ?_⟩
  · have d : Accum (Icc (0:ℝ) 1 ∩ {x | Irrational x}) c := by
      apply intervalAccum zero_lt_one hc
      intro a b ha e hb
      obtain ⟨x,hx,l,r⟩ := Chapter02.corollary_2_4_9 a b e
      exact ⟨x,⟨⟨ha.trans l.le,r.le.trans hb⟩,hx⟩,l,r⟩
    obtain ⟨u,hu⟩ := theorem_4_1_2.mp (example_4_1_3_e hc)
    obtain ⟨v,hv⟩ := theorem_4_1_2.mp d
    refine p115_l24 (f := colors) (L := 1) (M := -1) (pathMono hu inter_subset_left)
      (pathMono hv inter_subset_left) (constImage ?_) (constImage ?_) (by norm_num) ⟨_,puncture.mp t⟩
    · exact fun n hn => if_neg (fun e : Irrational (u n) => e (hu.2 n hn).1.2)
    · exact fun n hn => if_pos (show Irrational (v n) from (hv.2 n hn).1.2)
  · intro x _; unfold colors splitRat; dsimp only; split <;> norm_num

theorem exercise_5_2_8 (p : Continuous f) (q : Continuous g) (e : ∀ r : ℚ, f r = g r) :
    f = g := funext fun x => sub_eq_zero.mp (exercise_5_1_12 (p.sub q) (fun r => sub_eq_zero.mpr (e r)) x)
theorem exercise_5_2_9 (p : Continuous f) (e : ∀ (m : ℤ) (n : ℕ), 0 < n → f (m/2^n) = 0)
    (x : ℝ) : f x = 0 := by
  by_contra ne
  obtain ⟨δ,hd,H⟩ := Metric.continuousAt_iff.mp (p.continuousAt (x := x)) _ (abs_pos.mpr ne)
  obtain ⟨n,hn,r⟩ := Chapter02.exercise_2_4_13 δ hd
  let m := ⌊x*2^n⌋
  have h : dist ((m:ℝ)/2^n) x < δ := by
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      ((div_le_iff₀ (by positivity)).mpr (Int.floor_le _)))]
    apply lt_trans _ r
    rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ (by positivity),add_comm]
    exact Int.lt_floor_add_one _
  simpa [e m n hn,Real.dist_eq] using H h

theorem exercise_5_2_10 (p : Continuous f) (z : c ∈ {x | 0 < f x}) :
    ∃ d > 0, Metric.ball c d ⊆ {x | 0 < f x} := by
  obtain ⟨d,hd,H⟩ := exercise_5_1_7 p.continuousAt z
  exact ⟨d,hd,fun x hx => H x hx⟩
theorem exercise_5_2_11 (p : Continuous f) (q : Continuous g) {u : SeqR}
    (e : ∀ n ≥ 1, g (u n) ≤ f (u n)) (t : Lim u c) : g c ≤ f c :=
  le_of_tendsto_of_tendsto (q.continuousAt.tendsto.comp t) (p.continuousAt.tendsto.comp t)
    ((eventually_ge_atTop 1).mono e)

def p141_l50 (f : ℝ → ℝ) := ∀ x y, f (x+y) = f x+f y

def asHom (h : p141_l50 f) : ℝ →+ ℝ where
  toFun := f
  map_zero' := by have a := h 0 0; rw [zero_add] at a; linarith
  map_add' := h

theorem hint_5_2_12 (h : p141_l50 f) (c : ℝ) : f 0 = 0 ∧ (∀ x, f (-x) = -f x) ∧
    (∀ x, f (x-c) = f x-f c) ∧ (ContinuousAt f c ↔ ContinuousAt f 0) := by
  refine ⟨map_zero (asHom h),map_neg (asHom h),fun x => map_sub (asHom h) x c,?_⟩
  have shift (a b : ℝ) (p : ContinuousAt f a) : ContinuousAt f b := by
    have t := (show ContinuousAt f (b+(a-b)) by simpa using p).comp (f := fun x : ℝ => x+(a-b))
      (show ContinuousAt (fun x => x+(a-b)) b by fun_prop)
    have addLaw (y z : ℝ) : f (y+z) = f y + f z := h y z
    simpa [Pi.sub_def,Function.comp_def,addLaw] using t.sub (continuousAt_const (y := f (a-b)))
  exact ⟨shift _ _,shift _ _⟩
theorem exercise_5_2_12 (h : p141_l50 f) (t : ContinuousAt f c) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x =>
    (hint_5_2_12 h x).2.2.2.mpr ((hint_5_2_12 h c).2.2.2.mp t)
theorem hint_5_2_13 (h : p141_l50 f) : (∀ n : ℕ, f n = f 1*n) ∧
    (∀ m : ℤ, f m = f 1*m) ∧ ∀ q : ℚ, f q = f 1*q := by
  have r (q : ℚ) : f q = f 1*q := by
    simpa [asHom,smul_eq_mul,mul_comm] using map_ratCast_smul (asHom h) ℝ ℝ q (1:ℝ)
  exact ⟨fun n => by simpa using r n,fun m => by simpa using r m,r⟩
theorem exercise_5_2_13 (h : p141_l50 f) (p : Continuous f) (x : ℝ) : f x = f 1*x :=
  congrFun (exercise_5_2_8 p (continuous_const.mul continuous_id) (hint_5_2_13 h).2.2) x

theorem exercise_5_2_14 (h : ∀ x y, g (x+y) = g x*g y) (t : ContinuousAt g 0) :
    Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have e : g = fun y => g (y-x)*g x := funext fun y => by rw [← h,sub_add_cancel]
  rw [e]
  exact ((show ContinuousAt g (x-x) by simpa using t).comp (f := fun y : ℝ => y-x)
    (continuousAt_id.sub continuousAt_const)).mul continuousAt_const
theorem exercise_5_2_14_zero (h : ∀ x y, g (x+y) = g x*g y) (z : g c = 0) (x : ℝ) :
    g x = 0 := by simpa [z] using h (x-c) c
theorem hint_5_2_15 (a b : ℝ) : max a b = (a+b)/2+|a-b|/2 := by
  rcases le_total a b with l|l
  · rw [max_eq_right l,abs_of_nonpos (sub_nonpos.mpr l)]; ring
  · rw [max_eq_left l,abs_of_nonneg (sub_nonneg.mpr l)]; ring
theorem exercise_5_2_15 (p : ContinuousAt f c) (q : ContinuousAt g c) :
    (∀ x, max (f x) (g x) = (f x+g x)/2+|f x-g x|/2) ∧
    ContinuousAt (fun x => max (f x) (g x)) c := by
  refine ⟨fun _ => hint_5_2_15 _ _,?_⟩
  simp_rw [hint_5_2_15]
  exact ((p.add q).div_const _).add ((p.sub q).abs.div_const _)

abbrev PositiveDenominator := @exercise_5_2_1_a
abbrev NestedRoots := @exercise_5_2_1_b
abbrev SineRootRatio := @exercise_5_2_1_c
abbrev CosineRoot := @exercise_5_2_1_d
abbrev PowerContinuity := @exercise_5_2_2
abbrev CancellingJumps := @exercise_5_2_3_a
abbrev MultiplyingJumps := @exercise_5_2_3_b
abbrev FractionalPart := @exercise_5_2_4
abbrev BrokenOuter := @exercise_5_2_5
abbrev LimitComposition := @exercise_5_2_6
abbrev NowhereOnClosedUnit := @exercise_5_2_7
abbrev DenseAgreement := @exercise_5_2_8
abbrev DyadicZeros := @exercise_5_2_9
abbrev PositiveLocus := @exercise_5_2_10
abbrev ComparisonClosed := @exercise_5_2_11
abbrev AdditiveLaw := @p141_l50
abbrev TranslateAdditive := @hint_5_2_12
abbrev AdditiveContinuity := @exercise_5_2_12
abbrev AdditiveScalars := @hint_5_2_13
abbrev ContinuousAdditive := @exercise_5_2_13
abbrev ExponentialContinuity := @exercise_5_2_14
abbrev ExponentialZero := @exercise_5_2_14_zero
abbrev MaximumCases := @hint_5_2_15
abbrev MaximumContinuity := @exercise_5_2_15

end
end Bartle.RealAnalysis.Chapter05
