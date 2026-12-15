import Mathlib.Order.Interval.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.SpecificLimits.Basic

namespace Bridger.RealAnalysisConstructive.Chapter01

def p028_l07 (a b m n : ℕ) : ℚ := (a + (b : ℚ) / (10 ^ n - 1)) / 10 ^ m

theorem p028_l08_converse (u d : ℕ) (p : 0 < d) :
    ∃ a b m n : ℕ, 0 < n ∧ m+n ≤ d ∧ b < 10^n ∧ (u:ℚ)/d = p028_l07 a b m n := by
  let f : Fin (d+1) → Fin d := fun i => ⟨u*10^(i.val) % d,Nat.mod_lt _ p⟩
  obtain ⟨i,j,k,t⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have r : ∃ m n : ℕ, 0 < n ∧ m+n ≤ d ∧ u*10^m % d = u*10^(m+n) % d := by
    have q : u*10^i.val % d = u*10^j.val % d := congrArg Fin.val t
    rcases lt_or_gt_of_ne k with h|h
    · exact ⟨i.val,j.val-i.val,by omega,by omega,by rwa [Nat.add_sub_of_le h.le]⟩
    · exact ⟨j.val,i.val-j.val,by omega,by omega,by rw [Nat.add_sub_of_le h.le,q]⟩
  obtain ⟨m,n,h,w,e⟩ := r
  let r := u*10^m % d
  let a := u*10^m / d
  let b := r*10^n / d
  have g : r*10^n % d = r := by
    unfold r
    rw [Nat.mul_mod (u*10^m % d),Nat.mod_mod,← Nat.mul_mod, mul_assoc,← pow_add,e.symm]
  have s : r+d*a = u*10^m := Nat.mod_add_div _ _
  have y : r+d*b = r*10^n := by
    have z := Nat.mod_add_div (r*10^n) d
    rw [g] at z; exact z
  have v : b < 10^n := by
    have l := Nat.mul_lt_mul_of_pos_right (show r < d from Nat.mod_lt _ p) (show 0 < 10^n by positivity)
    exact lt_of_mul_lt_mul_left (show d*b < d*10^n by omega) (Nat.zero_le _)
  refine ⟨a,b,m,n,h,w,v,?_⟩
  have s' : (r:ℚ)+(d:ℚ)*a = (u:ℚ)*10^m := by exact_mod_cast s
  have y' : (r:ℚ)+(d:ℚ)*b = (r:ℚ)*10^n := by exact_mod_cast y
  have z := one_lt_pow₀ (by norm_num : (1:ℚ) < 10) h.ne'
  have b' : (b:ℚ)/(10^n-1) = (r:ℚ)/d := by
    rw [div_eq_div_iff (sub_ne_zero.mpr z.ne') (by positivity)]; linarith
  rw [p028_l07,b']; field_simp; linarith

theorem p028_l08_series (b n : ℕ) (p : 0 < n) :
    HasSum (fun i : ℕ => (b:ℝ)/(10^n) * (1/10^n : ℝ)^i) (p028_l07 0 b 0 n : ℝ) := by
  have z := one_lt_pow₀ (by norm_num : (1:ℝ) < 10) p.ne'
  have u : (1:ℝ)/10^n < 1 := (div_lt_one (by positivity)).mpr z
  have h := hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ 1/10^n) u
  have e : (p028_l07 0 b 0 n : ℝ) = (b:ℝ) / (10^n) * (1 - 1/10^n : ℝ)⁻¹ := by
    simp only [p028_l07,Nat.cast_zero,zero_add,pow_zero,div_one]
    push_cast
    have t : (1:ℝ)-1/10^n ≠ 0 := sub_ne_zero.mpr u.ne'
    field_simp [sub_ne_zero.mpr z.ne',t]
  rw [e]; exact h.mul_left _

theorem p028_l08 (b n : ℕ) (hn : 0 < n) :
    p028_l07 0 b 0 n = (b + p028_l07 0 b 0 n) / 10 ^ n := by
  have h : (1 : ℚ) < 10 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  simp only [p028_l07, pow_zero, div_one, Nat.cast_zero, zero_add]
  field_simp [sub_ne_zero.mpr h.ne']
  <;> ring

theorem p028_l10 : p028_l07 38 25 2 2 = 3787 / 9900 := by norm_num [p028_l07]

theorem p028_l11 : 1.414213562 ≤ Real.sqrt 2 ∧ Real.sqrt 2 < 1.414213563 ∧
    ∀ a b m n, Real.sqrt 2 ≠ (p028_l07 a b m n : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h' := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith, fun _ _ _ _ he => irrational_sqrt_two ⟨_, he.symm⟩⟩

theorem p028_l15 (n : ℕ) : let d := (1 : ℚ) / 10^n;
    0 < d / 2 ∧ d / 2 < d ∧ d / 2 + d / 2 = d := by
  dsimp
  have h : (0 : ℚ) < 1 / 10^n := by positivity
  exact ⟨by linarith, by linarith, by ring⟩

theorem p028_l22 : p028_l07 0 1764705882352941 0 16 = 3 / 17 := by norm_num [p028_l07]

theorem p029_l22 (x : ℚ) : |x - 5.647| ≤ 0.005 ↔ x ∈ Set.Icc (5.642 : ℚ) 5.652 := by
  rw [abs_le, Set.mem_Icc]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

abbrev Q := NonemptyInterval ℚ

abbrev box (x y : ℚ) (h : x ≤ y) : Q := ⟨(x,y), h⟩
abbrev pt (x : ℚ) : Q := NonemptyInterval.pure x

variable (I J K : Q)

theorem p029_l31 : I = J ↔ I.fst = J.fst ∧ I.snd = J.snd :=
  ⟨by rintro rfl; exact ⟨rfl,rfl⟩, fun h => NonemptyInterval.toProd_injective (Prod.ext h.1 h.2)⟩

theorem definition_1_1_2 (x : ℚ) : x ∈ I ↔ I.fst ≤ x ∧ x ≤ I.snd := Iff.rfl

theorem left (A : Q) : A.fst ∈ A := ⟨le_rfl,A.fst_le_snd⟩
theorem right (A : Q) : A.snd ∈ A := ⟨A.fst_le_snd,le_rfl⟩

theorem example_1_1_3 : box (2/5) (1/2) (by norm_num) = box (6/15) (2/4) (by norm_num) ∧
    (7/15 : ℚ) ∈ box (2/5) (1/2) (by norm_num) := by norm_num [p029_l31, box]

theorem definition_1_1_4 : I ≤ J ↔ J.fst ≤ I.fst ∧ I.snd ≤ J.snd := Iff.rfl

theorem p030_l12 (h : I ≤ J) : J.fst ≤ I.fst ∧ I.fst ≤ I.snd ∧ I.snd ≤ J.snd :=
  ⟨h.1,I.fst_le_snd,h.2⟩

theorem proposition_1_1_5 (h : I ≤ J) (k : J ≤ K) : I ≤ K := le_trans h k

theorem p030_l42 {P R S : Prop} (f : P → R) (g : R → S) (h : S → P) :
    (P ↔ R) ∧ (R ↔ S) ∧ (S ↔ P) := ⟨⟨f,h ∘ g⟩,⟨g,f ∘ h⟩,⟨h,g ∘ f⟩⟩

theorem proposition_1_1_6 :
    (I ≤ J ↔ ∀ x : ℚ, x ∈ I → x ∈ J) ∧ (I ≤ J ↔ I.fst ∈ J ∧ I.snd ∈ J) := by
  have h := p030_l42 (P := I ≤ J) (R := ∀ x : ℚ, x ∈ I → x ∈ J) (S := I.fst ∈ J ∧ I.snd ∈ J)
    (fun p _ q => ⟨p.1.trans q.1, q.2.trans p.2⟩)
    (fun k => ⟨k _ (left I),k _ (right I)⟩) (fun p => ⟨p.1.1,p.2.2⟩)
  exact ⟨h.1,h.2.2.symm⟩

theorem proposition_1_1_7 :
    (I = J ↔ ∀ x : ℚ, x ∈ I ↔ x ∈ J) ∧ (I = J ↔ I ≤ J ∧ J ≤ I) :=
  ⟨⟨by rintro rfl _; rfl, fun h => le_antisymm
    ((proposition_1_1_6 I J).1.mpr fun x => (h x).mp)
    ((proposition_1_1_6 J I).1.mpr fun x => (h x).mpr)⟩, le_antisymm_iff⟩

def plus : Q := box (I.fst+J.fst) (I.snd+J.snd) (add_le_add I.fst_le_snd J.fst_le_snd)

def opp : Q := box (-I.snd) (-I.fst) (neg_le_neg I.fst_le_snd)

def diff : Q := plus I (opp J)

abbrev zeroI := pt 0

theorem proposition_1_1_12 : (0 : ℚ) ∈ diff I I := by
  change I.fst + -I.snd ≤ 0 ∧ 0 ≤ I.snd + -I.fst
  constructor <;> linarith [I.fst_le_snd]

theorem p031_l27 : diff I I = zeroI ↔ I.fst = I.snd := by
  rw [p029_l31]
  change I.fst + -I.snd = 0 ∧ I.snd + -I.fst = 0 ↔ _
  constructor
  · rintro ⟨a,b⟩; linarith
  · intro h; constructor <;> linarith

def spanQ (a b : ℚ) : Q := box (min a b) (max a b) ((min_le_left _ _).trans (le_max_left _ _))

def times : Q := spanQ (I.fst*J.fst) (I.fst*J.snd) ⊔ spanQ (I.snd*J.fst) (I.snd*J.snd)

theorem p031_l32 : times (box (-3) 2 (by norm_num)) (box 4 5 (by norm_num)) =
    box (-15) 10 (by norm_num) := by
  apply NonemptyInterval.toProd_injective
  norm_num [times, spanQ, box, Prod.ext_iff, min_def, max_def]

abbrev smallest (P : Q → Prop) (A : Q) := IsLeast {B | P B} A

theorem p032_l11 : let A := box 2 3 (by norm_num);
    A ≤ box (3/2) (7/2) (by norm_num) ∧ A ≤ A ∧
    ¬ A ≤ box 0 1 (by norm_num) ∧ ¬ A ≤ box (5/2) (9/2) (by norm_num) := by
  norm_num [definition_1_1_4, box]

theorem proposition_1_1_15 : smallest (fun A => ∀ x : ℚ, x ∈ I → x ∈ A) I :=
  ⟨fun _ h => h, fun {J} h => (proposition_1_1_6 I J).1.mpr h⟩

theorem p032_l35 : ¬ ∀ x : ℚ, 2 < x^3 → x ∈ I := by
  intro h
  let x := max I.snd 2 + 1
  have hx : 3 ≤ x := by dsimp [x]; linarith [le_max_right I.snd 2]
  have hh := h x (lt_of_lt_of_le (by norm_num : (2:ℚ) < 3^3) (pow_le_pow_left₀ (by norm_num) hx 3))
  have ha := hh.2
  dsimp [x] at ha
  linarith [le_max_left I.snd 2]

theorem proposition_1_1_16 {P : Q → Prop} (a : smallest P I) (b : smallest P J) : I = J :=
  (proposition_1_1_7 I J).2.mpr ⟨a.2 b.1,b.2 a.1⟩

def covers (f : ℚ → ℚ → ℚ) (A B C : Q) := ∀ x : ℚ, x ∈ A → ∀ y : ℚ, y ∈ B → f x y ∈ C

theorem proposition_1_1_17_1 : smallest (covers (· + ·) I J) (plus I J) :=
  ⟨fun _ a _ b => ⟨add_le_add a.1 b.1,add_le_add a.2 b.2⟩,
    fun {_} h => ⟨(h _ (left I) _ (left J)).1,(h _ (right I) _ (right J)).2⟩⟩

theorem proposition_1_1_17_2 : smallest (fun A => ∀ x : ℚ, x ∈ I → -x ∈ A) (opp I) :=
  ⟨fun _ h => ⟨neg_le_neg h.2,neg_le_neg h.1⟩,
    fun {_} h => ⟨(h _ (right I)).1,(h _ (left I)).2⟩⟩

lemma corners : times I J ≤ K ↔ I.fst*J.fst ∈ K ∧ I.fst*J.snd ∈ K ∧
    I.snd*J.fst ∈ K ∧ I.snd*J.snd ∈ K := by
  rw [times, sup_le_iff]
  simp only [NonemptyInterval.le_def, spanQ, box, NonemptyInterval.mem_def, le_min_iff, max_le_iff]
  tauto

lemma betweenProducts {u v x y : ℚ} (hx : u ≤ x ∧ x ≤ v) (h : u*y ∈ K) (k : v*y ∈ K) :
    x*y ∈ K := by
  rcases le_total 0 y with a|a
  · exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hx.1 a),(mul_le_mul_of_nonneg_right hx.2 a).trans k.2⟩
  · exact ⟨k.1.trans (mul_le_mul_of_nonpos_right hx.2 a),(mul_le_mul_of_nonpos_right hx.1 a).trans h.2⟩

theorem proposition_1_1_17_3 : smallest (covers (· * ·) I J) (times I J) := by
  constructor
  · intro x hx y hy
    obtain ⟨a,b,c,d⟩ := (corners I J _).mp le_rfl
    apply betweenProducts _ hx
    · rw [mul_comm]; exact betweenProducts _ hy (by rw [mul_comm]; exact a) (by rw [mul_comm]; exact b)
    · rw [mul_comm]; exact betweenProducts _ hy (by rw [mul_comm]; exact c) (by rw [mul_comm]; exact d)
  · intro K h
    exact (corners I J K).mpr ⟨h _ (left I) _ (left J),h _ (left I) _ (right J),
      h _ (right I) _ (left J),h _ (right I) _ (right J)⟩

theorem p031_l30 (a : 0 ≤ I.fst) (b : 0 ≤ J.fst) :
    (times I J).fst = I.fst*J.fst ∧ (times I J).snd = I.snd*J.snd := by
  have h : smallest (covers (· * ·) I J)
      (box (I.fst*J.fst) (I.snd*J.snd) (mul_le_mul I.fst_le_snd J.fst_le_snd b (a.trans I.fst_le_snd))) :=
    ⟨fun _ p _ q => ⟨mul_le_mul p.1 q.1 b (a.trans p.1),
      mul_le_mul p.2 q.2 (b.trans q.1) (a.trans I.fst_le_snd)⟩,
      fun {_} k => ⟨(k _ (left I) _ (left J)).1,(k _ (right I) _ (right J)).2⟩⟩
  exact (p029_l31 _ _).mp ((proposition_1_1_17_3 I J).unique h)

def sep : Prop := I.snd < J.fst

theorem p033_l27 : sep I J ↔ 0 < J.fst - I.snd := sub_pos.symm

theorem p033_l38 : let A := box 1 3 (by norm_num); let B := box 2 5 (by norm_num);
    (∃ x ∈ A, ∃ y ∈ B, x < y) ∧ (∃ x ∈ A, ∃ y ∈ B, y < x) ∧ (∃ x : ℚ, x ∈ A ∧ x ∈ B) :=
  ⟨⟨1,left _,2,left _,by decide⟩,⟨3,right _,2,left _,by decide⟩,
    ⟨2,by rw [NonemptyInterval.mem_def]; decide,left _⟩⟩

theorem proposition_1_1_19 : sep I J ↔ sep zeroI (diff J I) := by
  change I.snd < J.fst ↔ 0 < J.fst + -I.snd
  simpa [sub_eq_add_neg] using p033_l27 I J

abbrev RepeatingBlock := @p028_l07
abbrev BlockRecursion := @p028_l08
abbrev RepeatingTwentyFive := @p028_l10
abbrev RootTwoDecimal := @p028_l11
abbrev ArbitrarilyLateCarry := @p028_l15
abbrev Seventeenths := @p028_l22
abbrev MeasurementBounds := @p029_l22
abbrev RationalInterval := @Q
abbrev EndpointEquality := @p029_l31
abbrev RationalMembership := @definition_1_1_2
abbrev EquivalentEndpointFractions := @example_1_1_3
abbrev IntervalInclusion := @definition_1_1_4
abbrev NestedEndpoints := @p030_l12
abbrev InclusionTransitive := @proposition_1_1_5
abbrev CyclicImplications := @p030_l42
abbrev InclusionCriteria := @proposition_1_1_6
abbrev EqualityCriteria := @proposition_1_1_7
abbrev IntervalAddition := @plus
abbrev IntervalNegation := @opp
abbrev IntervalDifference := @diff
abbrev ZeroInterval := @zeroI
abbrev SelfDifferenceContainsZero := @proposition_1_1_12
abbrev SelfDifferenceVanishes := @p031_l27
abbrev IntervalProduct := @times
abbrev MixedSignProduct := @p031_l32
abbrev SmallestInterval := @smallest
abbrev TwoToThree := @p032_l11
abbrev ClosedHull := @proposition_1_1_15
abbrev NoCubicRayHull := @p032_l35
abbrev SmallestUnique := @proposition_1_1_16
abbrev SumHull := @proposition_1_1_17_1
abbrev OppositeHull := @proposition_1_1_17_2
abbrev ProductHull := @proposition_1_1_17_3
abbrev PositiveCorners := @p031_l30
abbrev StrictSeparation := @sep
abbrev SeparationGap := @p033_l27
abbrev OverlappingReadings := @p033_l38
abbrev SeparationDifference := @proposition_1_1_19

abbrev RepetendExists := @p028_l08_converse
abbrev RepetendSeries := @p028_l08_series

end Bridger.RealAnalysisConstructive.Chapter01
