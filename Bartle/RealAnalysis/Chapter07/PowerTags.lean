import Bartle.RealAnalysis.Chapter07.SumExercises

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology Finset
variable {a b c d u v x L K : ℝ} {P : Panels} {f F : ℝ → ℝ} {m : ℕ}

theorem telescoping (p : Chain a b P) (q : Panel → ℝ)
    (h : ∀ I ∈ P, f (q I)*(I.r-I.l) = F I.r-F I.l) :
    S f (retag q P) = F b-F a := by
  induction p with
  | single _ _ => simpa [retag] using h _ (List.mem_singleton_self _)
  | @join a b c P Q _ _ l r =>
    rw [show retag q (P++Q) = retag q P ++ retag q Q by simp [retag],sAppend]
    rw [l (fun I i => h I (List.mem_append_left _ i)),r (fun I i => h I (List.mem_append_right _ i))]
    ring

theorem tagComparison (p : Chain a b P) (q : Panel → ℝ)
    (H : ∀ I ∈ P, |f I.tag-f (q I)| ≤ d) :
    |S f P-S f (retag q P)| ≤ d*(b-a) := by
  induction p with
  | single l _ =>
    simp only [retag,List.map_singleton,sOne,← sub_mul,abs_mul,abs_of_pos (sub_pos.mpr l)]
    exact mul_le_mul_of_nonneg_right (H _ List.mem_cons_self) (sub_nonneg.mpr l.le)
  | @join a b c P Q _ _ l r =>
    have A := abs_le.mp (l fun _ i => H _ (List.mem_append_left _ i))
    have B := abs_le.mp (r fun _ i => H _ (List.mem_append_right _ i))
    rw [show retag q (P++Q) = retag q P ++ retag q Q by simp [retag],sAppend,sAppend,abs_le]
    constructor <;> linarith [A.1,A.2,B.1,B.2]

theorem exactTags (l : a < b) (h : ContinuousOn f (Icc a b)) (q : Panel → ℝ)
    (H : ∀ P, Chain a b P → (∀ I ∈ P, q I ∈ I.span) ∧ S f (retag q P) = L) :
    HasR f a b L := by
  intro ε he
  obtain ⟨d,hd,D⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous h)
    (ε/(b-a+1)) (div_pos he (by linarith))
  refine ⟨d,hd,fun P p m => ?_⟩
  rw [← (H P p).2]
  refine (tagComparison (f := f) p q (d := ε/(b-a+1)) ?_).trans_lt ?_
  swap
  · rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]; nlinarith
  intro I i
  have t := (panelIn p I i).2.1
  have u := (H P p).1 I i
  rw [← Real.dist_eq]
  exact (D _ (tagIn p i) _ ((panelIn p I i).2.2 u) (by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [t.1,t.2,u.1,u.2,width i])).le

def mid (I : Panel) := (I.l+I.r)/2
theorem p210_l15 (p : Chain 0 1 P) : S id (retag mid P) = 1/2 ∧ |S id P-1/2| ≤ mesh P := by
  have E := telescoping (F := fun t => t^2/2) (f := id) p mid (by intro I _; simp [mid]; ring)
  norm_num at E
  refine ⟨E,?_⟩
  have B := tagComparison (f := id) (d := mesh P) p mid (by
    intro I i; have t := (panelIn p I i).2.1
    simp only [mid,id_eq,abs_le]; constructor <;> linarith [t.1,t.2,width i])
  simpa [E] using B

theorem example_7_1_3_c : HasR id 0 1 (1/2) :=
  fun ε h => ⟨ε,h,fun P p m => ((p210_l15 p).2.trans_lt m)⟩

def ave (m : ℕ) (u v : ℝ) := (∑ i ∈ range (m+1), v^i * u^(m-i)) / (m+1:ℝ)
def rootTag (m : ℕ) (I : Panel) := ave m I.l I.r ^ ((m:ℝ)⁻¹)
def quadTag (I : Panel) := Real.sqrt ((I.r^2+I.r*I.l+I.l^2)/3)

theorem aveBounds (m : ℕ) (h : 0 ≤ u) (l : u < v) : u^m ≤ ave m u v ∧ ave m u v ≤ v^m := by
  have z := h.trans l.le
  have A (i : ℕ) (hi : i ∈ range (m+1)) : u^m ≤ v^i*u^(m-i) ∧ v^i*u^(m-i) ≤ v^m := by
    have hi' : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨by simpa [← pow_add,Nat.add_sub_of_le hi'] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h l.le i) (pow_nonneg h (m-i)),
      by simpa [← pow_add,Nat.add_sub_of_le hi'] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h l.le (m-i)) (pow_nonneg z i)⟩
  unfold ave
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · simpa [mul_comm] using sum_le_sum (fun i hi => (A i hi).1)
  simpa [mul_comm] using sum_le_sum (fun i hi => (A i hi).2)

theorem exercise_7_1_17_a (hm : 0 < m) (I : Panel) (h : 0 ≤ I.l) (l : I.l < I.r) :
    0 ≤ I.l ∧ rootTag m I ∈ I.span := by
  obtain ⟨A,B⟩ := aveBounds m h l
  have z := (pow_nonneg h m).trans A
  refine ⟨h,?_,?_⟩
  · simpa [rootTag,Real.pow_rpow_inv_natCast h hm.ne'] using
      Real.rpow_le_rpow (pow_nonneg h m) A (inv_nonneg.mpr (Nat.cast_nonneg m))
  simpa [rootTag,Real.pow_rpow_inv_natCast (h.trans l.le) hm.ne'] using
    Real.rpow_le_rpow z B (inv_nonneg.mpr (Nat.cast_nonneg m))

theorem exercise_7_1_17_b (hm : 0 < m) (I : Panel) (h : 0 ≤ I.l) (l : I.l < I.r) :
    (rootTag m I)^m*(I.r-I.l) = (I.r^(m+1)-I.l^(m+1))/(m+1:ℝ) := by
  rw [rootTag,Real.rpow_inv_natCast_pow ((pow_nonneg h m).trans (aveBounds m h l).1) hm.ne',
    ave,div_mul_eq_mul_div,← geom_sum₂_mul]
  simp

theorem exercise_7_1_17_c (hm : 0 < m) (p : Chain a b P) (h : 0 ≤ a) :
    S (fun x => x^m) (retag (rootTag m) P) = (b^(m+1)-a^(m+1))/(m+1:ℝ) := by
  rw [sub_div]
  apply telescoping (F := fun x => x^(m+1)/(m+1:ℝ)) p
  intro I i
  have t := panelIn p I i
  rw [exercise_7_1_17_b hm I (h.trans (t.2.2 (left_mem_Icc.mpr t.1.le)).1) t.1,sub_div]

theorem exercise_7_1_17_d (hm : 0 < m) (h : 0 ≤ a) (l : a < b) :
    HasR (fun x => x^m) a b ((b^(m+1)-a^(m+1))/(m+1:ℝ)) := by
  apply exactTags l (by fun_prop) (rootTag m)
  intro P p
  refine ⟨fun I i => ?_,exercise_7_1_17_c hm p h⟩
  have t := panelIn p I i
  exact (exercise_7_1_17_a hm I (h.trans (t.2.2 (left_mem_Icc.mpr t.1.le)).1) t.1).2

theorem quadEq : quadTag = rootTag 2 := by
  funext I
  rw [quadTag,Real.sqrt_eq_rpow,rootTag,ave]
  norm_num [sum_range_succ,one_div]; congr 1; ring

theorem hint_7_1_16_b (u v : ℝ) : (v^2+v*u+u^2)*(v-u) = v^3-u^3 := by ring
theorem exercise_7_1_16_a (I : Panel) (h : 0 ≤ I.l) (l : I.l < I.r) :
    0 ≤ I.l ∧ quadTag I ∈ I.span := by rw [quadEq]; exact exercise_7_1_17_a (by decide) I h l
theorem exercise_7_1_16_b (I : Panel) (h : 0 ≤ I.l) (l : I.l < I.r) :
    (quadTag I)^2*(I.r-I.l) = (I.r^3-I.l^3)/3 := by
  rw [quadTag,Real.sq_sqrt (by nlinarith [sq_nonneg (I.l+I.r)]),div_mul_eq_mul_div,hint_7_1_16_b]
theorem exercise_7_1_16_c (p : Chain a b P) (h : 0 ≤ a) :
    S (fun x => x^2) (retag quadTag P) = (b^3-a^3)/3 := by
  rw [quadEq]; norm_num [exercise_7_1_17_c (m := 2) (by decide) p h]
theorem exercise_7_1_16_d (h : 0 ≤ a) (l : a < b) : HasR (fun x => x^2) a b ((b^3-a^3)/3) := by
  convert exercise_7_1_17_d (m := 2) (by decide) h l using 1 <;> norm_num

abbrev IdentityIntegral := @example_7_1_3_c
abbrev ExactMidpointIdentity := @p210_l15
abbrev QuadraticMeanTag := @exercise_7_1_16_a
abbrev QuadraticCell := @exercise_7_1_16_b
abbrev ExactSquareSum := @exercise_7_1_16_c
abbrev SquareIntegral := @exercise_7_1_16_d
abbrev PowerMeanTag := @exercise_7_1_17_a
abbrev PowerCell := @exercise_7_1_17_b
abbrev ExactPowerSum := @exercise_7_1_17_c
abbrev PositivePowerIntegral := @exercise_7_1_17_d
abbrev DifferenceOfCubes := @hint_7_1_16_b

end
end Bartle.RealAnalysis.Chapter07
