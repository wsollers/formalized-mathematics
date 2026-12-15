import Bartle.RealAnalysis.Chapter03.Monotone

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Set Topology
variable {x : SeqR} {a b : ℝ}

theorem fixed {f : ℝ → ℝ} (s : ∀ n ≥ 1, x (n+1) = f (x n)) (h : Lim x a)
    (g : Lim (fun n => f (x n)) b) : a = b :=
  tendsto_nhds_unique ((theorem_3_1_9 1).mpr h)
    (g.congr' (eventually_atTop.mpr ⟨1,fun n hn => (s n hn).symm⟩))

theorem preserve {P : ℝ → Prop} (e : P (x 1)) (s : ∀ n ≥ 1, P (x n) → P (x (n+1))) :
    ∀ n ≥ 1, P (x n) := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact e
  | succ n hn ih => exact s n hn ih

-- 83:3-27 PositiveFixedPoint
theorem p083_l03 (e : x 1 = 2) (s : ∀ n ≥ 1, x (n+1) = 2+1/x n) (h : Lim x a) :
    a = 1+Real.sqrt 2 := by
  have p := preserve (x := x) (P := fun y => 2 ≤ y) e.ge (by
    intro n hn k; rw [s n hn]; have : 0 < x n := by linarith
    exact le_add_of_nonneg_right (by positivity))
  have g : 2 ≤ a := ge_of_tendsto h (eventually_atTop.mpr ⟨1,p⟩)
  have t := fixed (f := fun y => 2+1/y) s h
    (((tendsto_const_nhds (x := (1:ℝ))).div h (by linarith)).const_add 2)
  have f : 0 < a := by linarith
  field_simp at t
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

-- 83:29-31 SpuriousFixedPoint
theorem p083_l29 (e : x 1 = 1) (s : ∀ n ≥ 1, x (n+1) = 2*x n+1) : p066_l32 x := by
  rintro ⟨a,h⟩
  have p := preserve (x := x) (P := fun y => 1 ≤ y) e.ge (by intro n hn g; linarith [s n hn])
  have g : 1 ≤ a := ge_of_tendsto h (eventually_atTop.mpr ⟨1,p⟩)
  linarith [fixed (f := fun y => 2*y+1) s h ((h.const_mul 2).add_const 1)]

-- 83:37-67 IncreasingAffineOrbit
theorem example_3_3_4_a (e : x 1 = 1) (s : ∀ n ≥ 1, x (n+1) = (2*x n+3)/4) :
    (∀ n ≥ 1, x n < x (n+1) ∧ x n < 2) ∧ Lim x (3/2) := by
  have p := preserve (x := x) (P := fun y => y < 3/2) (by linarith)
    (by intro n hn g; linarith [s n hn])
  have k (n) (hn : 1 ≤ n) : x n < x (n+1) ∧ x n < 2 := by
    constructor <;> linarith [p n hn,s n hn]
  have h := incLim (monotoneOn_nat_Ici_of_le_succ fun n hn => (k n hn).1.le) fun n hn => (p n hn).le
  have t := fixed (f := fun y => (2*y+3)/4) s h (((h.const_mul 2).add_const 3).div_const 4)
  exact ⟨k,by convert h using 2; linarith⟩

-- 83:68-84:23 DoubledRootOrbit
theorem example_3_3_4_b (e : x 1 = 1) (s : ∀ n ≥ 1, x (n+1) = Real.sqrt (2*x n)) :
    (∀ n ≥ 1, 1 ≤ x n ∧ x n < x (n+1) ∧ x (n+1) < 2) ∧ Lim x 2 := by
  have p := preserve (x := x) (P := fun y => 1 ≤ y ∧ y < 2) (by simp [e]) (by
    intro n hn g
    rw [s n hn]
    constructor <;> nlinarith [Real.sqrt_nonneg (2*x n),Real.sq_sqrt (by linarith : 0 ≤ 2*x n)])
  have k (n) (hn : 1 ≤ n) : 1 ≤ x n ∧ x n < x (n+1) ∧ x (n+1) < 2 := by
    refine ⟨(p n hn).1,?_,(p _ (Nat.le_succ_of_le hn)).2⟩
    rw [s n hn]
    have t := p n hn
    nlinarith [Real.sqrt_nonneg (2*x n),Real.sq_sqrt (by linarith : 0 ≤ 2*x n)]
  have h := incLim (monotoneOn_nat_Ici_of_le_succ fun n hn => (k n hn).2.1.le)
    fun n hn => (p n hn).2.le
  have q := ge_of_tendsto h (eventually_atTop.mpr ⟨1,fun n hn => (p n hn).1⟩)
  have t := fixed (f := fun y => Real.sqrt (2*y)) s h (h.const_mul 2).sqrt
  refine ⟨k,?_⟩
  convert h using 2
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2*sSup (x '' Ici 1))]

-- 86:44-45 HalveAndAddTwo
theorem exercise_3_3_1 (e : x 1 = 8) (s : ∀ n ≥ 1, x (n+1) = x n/2+2) :
    definition_3_2_1 x ∧ definition_3_3_1_b x ∧ Lim x 4 := by
  have p := preserve (x := x) (P := fun y => 4 ≤ y) (by linarith) (by intro n hn k; linarith [s n hn])
  have m : definition_3_3_1_b x := antitoneOn_nat_Ici_of_succ_le fun n hn => by linarith [p n hn,s n hn]
  have h := decLim m p
  have t := fixed (f := fun y => y/2+2) s h ((h.div_const 2).add_const 2)
  exact ⟨theorem_3_2_2 h,m,by convert h using 2; linarith⟩

-- 86:49-50 TwoMinusReciprocal
theorem exercise_3_3_2 (e : 1 < x 1) (s : ∀ n ≥ 1, x (n+1) = 2-1/x n) :
    definition_3_2_1 x ∧ definition_3_3_1_b x ∧ Lim x 1 := by
  have p := preserve (x := x) (P := fun y => 1 < y) e (by
    intro n hn k; linarith [s n hn,(div_lt_one (by linarith : 0 < x n)).mpr k])
  have m : definition_3_3_1_b x := antitoneOn_nat_Ici_of_succ_le fun n hn => by
    have h := p n hn
    rw [s n hn,sub_le_comm,le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (x n-1)]
  have h := decLim m fun n hn => (p n hn).le
  have q := ge_of_tendsto h (eventually_atTop.mpr ⟨1,fun n hn => (p n hn).le⟩)
  have t := fixed (f := fun y => 2-1/y) s h
    ((tendsto_const_nhds (x := (2:ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).div h (by linarith)))
  have r : 0 < sInf (x '' Ici 1) := by linarith
  field_simp at t
  exact ⟨theorem_3_2_2 h,m,by convert h using 2; nlinarith⟩
-- 86:52-53 RootAfterSubtractingOne
theorem exercise_3_3_3 (e : 2 ≤ x 1) (s : ∀ n ≥ 1, x (n+1) = 1+Real.sqrt (x n-1)) :
    definition_3_3_1_b x ∧ (∀ n ≥ 1, 2 ≤ x n) ∧ Lim x 2 := by
  have p := preserve (x := x) (P := fun y => 2 ≤ y) e (by
    intro n hn k; rw [s n hn]
    nlinarith [Real.sqrt_nonneg (x n-1),Real.sq_sqrt (by linarith : 0 ≤ x n-1)])
  have m : definition_3_3_1_b x := antitoneOn_nat_Ici_of_succ_le fun n hn => by
    have h := p n hn
    rw [s n hn]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x n-1)]
  have h := decLim m p
  have q := ge_of_tendsto h (eventually_atTop.mpr ⟨1,p⟩)
  have t := fixed (f := fun y => 1+Real.sqrt (y-1)) s h ((h.sub_const 1).sqrt.const_add 1)
  refine ⟨m,p,?_⟩
  convert h using 2
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ sInf (x '' Ici 1)-1)]

def rootPoint (a : ℝ) := (1+Real.sqrt (1+4*a))/2

-- 86:62-63 GeneralNestedRoot
theorem exercise_3_3_6 (h : 0 < a) (e : 0 < x 1) (s : ∀ n ≥ 1, x (n+1) = Real.sqrt (a+x n)) :
    definition_3_3_1 x ∧ Lim x (rootPoint a) := by
  have p := preserve (x := x) (P := fun y => 0 < y) e (by intro n hn k; rw [s n hn]; positivity)
  have m : definition_3_3_1 x := by
    rcases le_total (x 1) (x 2) with l|l
    · left; apply monotoneOn_nat_Ici_of_le_succ
      intro n hn
      induction n,hn using Nat.le_induction with
      | base => exact l
      | succ n hn ih => rw [s n hn] at ih; rw [s (n+1) (by omega),s n hn]; gcongr
    · right; apply antitoneOn_nat_Ici_of_succ_le
      intro n hn
      induction n,hn using Nat.le_induction with
      | base => exact l
      | succ n hn ih => rw [s n hn] at ih; rw [s (n+1) (by omega),s n hn]; gcongr
  have b := preserve (x := x) (P := fun y => y ≤ 1+a+x 1) (by linarith) (by
    intro n hn k; rw [s n hn]
    nlinarith [p n hn,Real.sq_sqrt (by linarith [p n hn] : 0 ≤ a+x n),sq_nonneg (a+x 1)])
  obtain ⟨z,t⟩ := (theorem_3_3_2 m).mpr ⟨_,by positivity,fun n hn =>
    abs_le.mpr ⟨by linarith [p n hn],b n hn⟩⟩
  have q := theorem_3_2_4 t fun n hn => (p n hn).le
  have f := fixed (f := fun y => Real.sqrt (a+y)) s t (t.const_add a).sqrt
  have r : z^2 = a+z := by conv_lhs => rw [f,Real.sq_sqrt (by positivity)]
  have l : 1 ≤ z := by nlinarith
  have eq : z = rootPoint a := by
    unfold rootPoint
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+4*a),Real.sqrt_nonneg (1+4*a)]
  exact ⟨m,eq ▸ t⟩

-- 86:55-57 NestedRootTwo
theorem exercise_3_3_4 (e : x 1 = 1) (s : ∀ n ≥ 1, x (n+1) = Real.sqrt (2+x n)) : Lim x 2 := by
  have t := (exercise_3_3_6 (by norm_num : (0:ℝ) < 2) (by linarith : 0 < x 1) s).2
  have k : rootPoint 2 = 2 := by
    have hs : Real.sqrt 9 = 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9), Real.sqrt_nonneg 9]
    norm_num [rootPoint, hs]
  rwa [k] at t
-- 86:59-60 NestedRootFromBase
theorem exercise_3_3_5 (h : 0 < a) (e : x 1 = Real.sqrt a)
    (s : ∀ n ≥ 1, x (n+1) = Real.sqrt (a+x n)) :
    definition_3_3_1_a x ∧ (∀ n ≥ 1, x n ≤ 1+2*Real.sqrt a) ∧ Lim x (rootPoint a) := by
  have p : 0 < x 1 := by rw [e]; positivity
  have m : definition_3_3_1_a x := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rw [s 1 le_rfl,e]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    | succ n hn ih => rw [s n hn] at ih; rw [s (n+1) (by omega),s n hn]; gcongr
  have l := (exercise_3_3_6 h p s).2
  refine ⟨m,fun n hn => ?_,l⟩
  have r : x n ≤ rootPoint a := ge_of_tendsto l (eventually_atTop.mpr ⟨n,fun j hj => m hn (hn.trans hj) hj⟩)
  unfold rootPoint at r
  nlinarith [Real.sqrt_nonneg a,Real.sq_sqrt h.le,Real.sq_sqrt (by positivity : 0 ≤ 1+4*a)]
-- 86:65-65 AddReciprocalDiverges
theorem exercise_3_3_7 (e : 0 < x 1) (s : ∀ n ≥ 1, x (n+1) = x n+1/x n) :
    definition_3_3_1_a x ∧ p066_l32 x := by
  have p := preserve (x := x) (P := fun y => 0 < y) e (by intro n hn k; rw [s n hn]; positivity)
  have m : definition_3_3_1_a x := monotoneOn_nat_Ici_of_le_succ fun n hn => by
    rw [s n hn]; exact le_add_of_nonneg_right (one_div_pos.mpr (p n hn)).le
  refine ⟨m,?_⟩
  rintro ⟨z,h⟩
  have k : 0 < z := e.trans_le (ge_of_tendsto h (eventually_atTop.mpr ⟨1,fun n hn => m (mem_Ici.mpr le_rfl) hn hn⟩))
  linarith [fixed (f := fun y => y+1/y) s h (h.add ((tendsto_const_nhds (x := (1:ℝ))).div h k.ne')),
    one_div_pos.mpr k]

abbrev PositiveFixedPoint := @p083_l03
abbrev SpuriousFixedPoint := @p083_l29
abbrev IncreasingAffineOrbit := @example_3_3_4_a
abbrev DoubledRootOrbit := @example_3_3_4_b
abbrev HalveAndAddTwo := @exercise_3_3_1
abbrev TwoMinusReciprocal := @exercise_3_3_2
abbrev RootAfterSubtractingOne := @exercise_3_3_3
abbrev GeneralNestedRoot := @exercise_3_3_6
abbrev NestedRootTwo := @exercise_3_3_4
abbrev NestedRootFromBase := @exercise_3_3_5
abbrev AddReciprocalDiverges := @exercise_3_3_7

end
end Bartle.RealAnalysis.Chapter03
