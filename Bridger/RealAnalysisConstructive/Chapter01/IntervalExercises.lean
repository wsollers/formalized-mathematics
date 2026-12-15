import Bridger.RealAnalysisConstructive.Chapter01.Widths
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Bridger.RealAnalysisConstructive.Chapter01
variable (I J K : Q)
private abbrev A := box (-2) 7 (by norm_num)
private abbrev B := box (-3) 8 (by norm_num)
private abbrev C := box 4 7 (by norm_num)
private theorem cpos : away C := .inl (by change (0:ℚ) < 4; norm_num)

theorem exercise_1_1_1_a : (plus A B).toProd = (-5,15) ∧ (diff A B).toProd = (-10,10) ∧
    (diff B C).toProd = (-10,4) ∧ (times A B).toProd = (-21,56) ∧ (times A C).toProd = (-14,49) ∧
    (times B C).toProd = (-21,56) ∧ (recip C cpos).toProd = (1/7,1/4) ∧
    (times B (recip C cpos)).toProd = (-3/4,2) := by decide +kernel
theorem exercise_1_1_1_b : A ≤ B ∧ (upper A B).toProd = (-2,8) ∧
    (lower A B).toProd = (-3,7) := by decide +kernel
theorem exercise_1_1_1_c : plus (diff A B) (diff B C) ≠ diff A C := by decide +kernel
theorem exercise_1_1_1_d : ¬away A ∧ ¬away B ∧ (recip C cpos).toProd = (1/7,1/4) ∧
    (recip (opp C) (.inr (by decide +kernel))).toProd = (-1/4,-1/7) := by unfold away; decide +kernel

lemma prodSubset (h : covers (· * ·) I J K) : times I J ≤ K := (proposition_1_1_17_3 I J).2 h
lemma prodMem {X Y : Q} {x y : ℚ} (a : x ∈ X) (b : y ∈ Y) : x*y ∈ times X Y :=
  (proposition_1_1_17_3 X Y).1 x a y b
lemma sumMem {X Y : Q} {x y : ℚ} (a : x ∈ X) (b : y ∈ Y) : x+y ∈ plus X Y :=
  (proposition_1_1_17_1 X Y).1 x a y b
lemma oppMem {X : Q} {x : ℚ} (a : x ∈ X) : -x ∈ opp X := (proposition_1_1_17_2 X).1 x a
lemma subMem {X Y : Q} {x y : ℚ} (a : x ∈ X) (b : y ∈ Y) : x-y ∈ diff X Y := by
  simpa only [diff, sub_eq_add_neg] using sumMem a (oppMem b)
lemma oppOpp : opp (opp I) = I := by simp [p029_l31,opp,box]

theorem exercise_1_1_16_a : plus I J = plus J I := by simp [p029_l31,plus,box,add_comm]
theorem exercise_1_1_16_b : plus (plus I J) K = plus I (plus J K) := by simp [p029_l31,plus,box,add_assoc]
theorem exercise_1_1_16_c : times I J = times J I := by
  apply le_antisymm <;> apply prodSubset <;> intro x hx y hy <;> simpa only [mul_comm x y] using prodMem hy hx

lemma triple {A' : Q} (h : ∀ x : ℚ, x ∈ I → ∀ y : ℚ, y ∈ J → ∀ z : ℚ, z ∈ K → x*y*z ∈ A') :
    times (times I J) K ≤ (A' : Q) := by
  apply (corners _ _ _).mpr
  have e (z : ℚ) (hz : z ∈ K) := prodEnds I J (fun t => t*z ∈ A') (fun x a y b => h x a y b z hz)
  exact ⟨(e _ (left K)).1,(e _ (right K)).1,(e _ (left K)).2,(e _ (right K)).2⟩

theorem exercise_1_1_16_d : times (times I J) K = times I (times J K) := by
  apply le_antisymm
  · apply triple; intro x a y b z c; rw [mul_assoc]; exact prodMem a (prodMem b c)
  · rw [exercise_1_1_16_c I]; apply triple; intro y b z c x a
    rw [show y*z*x = x*y*z by ring]; exact prodMem (prodMem a b) c

theorem exercise_1_1_16_e : times (opp I) J = opp (times I J) := by
  apply le_antisymm
  · apply prodSubset; intro x a y b
    have h := oppMem a
    rw [oppOpp] at h
    simpa using oppMem (prodMem h b)
  · have h : times I J ≤ opp (times (opp I) J) := by
      apply prodSubset; intro x a y b; simpa using oppMem (prodMem (oppMem a) b)
    exact ⟨by change _ ≤ -_; linarith [show (times I J).snd ≤ -(times (opp I) J).fst from h.2],
      by change -_ ≤ _; linarith [show -(times (opp I) J).snd ≤ (times I J).fst from h.1]⟩

theorem exercise_1_1_2 : (let X := box (-4) (-2) (by norm_num); (times X X).toProd = (4,16)) ∧
    (let X := box 2 4 (by norm_num); (times X X).toProd = (4,16)) ∧
    times (opp I) (opp I) = times I I := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [exercise_1_1_16_e,exercise_1_1_16_c I,exercise_1_1_16_e,oppOpp]
theorem exercise_1_1_3 : (let X := box 2 4 (by norm_num); width (times X X) ≠ width X ^ 2) ∧
    (let X := box 0 4 (by norm_num); width (times X X) = width X ^ 2) := by decide +kernel
theorem exercise_1_1_4 : sep I J ↔ ∀ x : ℚ, x ∈ I → ∀ y : ℚ, y ∈ J → x < y :=
  ⟨fun h _ a _ b => a.2.trans_lt (lt_of_lt_of_le h b.1), fun h => h _ (right I) _ (left J)⟩
abbrev exercise_1_1_5_a := p031_l30
theorem exercise_1_1_5_b (a : 0 ≤ I.fst) (b : 0 ≤ J.fst) :
    smallest (covers (· * ·) I J) (times I J) := by
  obtain ⟨u,v⟩ := p031_l30 I J a b
  constructor
  · intro x p y q
    rw [NonemptyInterval.mem_def,u,v]
    exact ⟨mul_le_mul p.1 q.1 b (a.trans p.1),mul_le_mul p.2 q.2 (b.trans q.1) (a.trans I.fst_le_snd)⟩
  · intro K h; rw [NonemptyInterval.le_def,u,v]
    exact ⟨(h _ (left I) _ (left J)).1,(h _ (right I) _ (right J)).2⟩

def meet : Prop := ∃ x : ℚ, x ∈ I ∧ x ∈ J
theorem exercise_1_1_6 (h : meet I J) : meet (plus I K) (plus J K) ∧ meet (times I K) (times J K) := by
  obtain ⟨x,a,b⟩ := h
  exact ⟨⟨_,sumMem a (left K),sumMem b (left K)⟩,⟨_,prodMem a (left K),prodMem b (left K)⟩⟩
theorem exercise_1_1_7 (h : sep I J) : upper I J = J ∧ lower I J = I := by
  have a := I.fst_le_snd.trans (le_of_lt h)
  have b := (le_of_lt h).trans J.fst_le_snd
  simp [p029_l31,upper,lower,box,max_eq_right a,max_eq_right b,min_eq_left a,min_eq_left b]
abbrev exercise_1_1_8 := proposition_1_1_6
abbrev exercise_1_1_9 := proposition_1_1_7
abbrev exercise_1_1_10 := proposition_1_1_12
abbrev exercise_1_1_11 := @proposition_1_1_16
abbrev exercise_1_1_12_a := proposition_1_1_17_1
abbrev exercise_1_1_12_b := proposition_1_1_17_2
abbrev exercise_1_1_12_c := proposition_1_1_21
abbrev exercise_1_1_12_d := proposition_1_1_29
abbrev exercise_1_1_13 := proposition_1_1_19
abbrev exercise_1_1_14_b := proposition_1_1_23
abbrev exercise_1_1_14_c := proposition_1_1_24
abbrev exercise_1_1_14_d := @proposition_1_1_26
abbrev exercise_1_1_14_e := proposition_1_1_30
theorem exercise_1_1_15 :
    (I ≤ upper I J ↔ J.fst ≤ I.fst) ∧ (upper I J ≤ I ↔ J.snd ≤ I.snd) ∧
    (I ≤ lower I J ↔ I.snd ≤ J.snd) ∧ (lower I J ≤ I ↔ I.fst ≤ J.fst) ∧
    (lower I J ≤ upper I J ↔ I.fst = J.fst) ∧ (upper I J ≤ lower I J ↔ I.snd = J.snd) ∧
    (I ≤ J → I ≤ upper I J ∧ upper I J ≤ J ∧ I ≤ lower I J ∧ lower I J ≤ J) := by
  simp only [NonemptyInterval.le_def,upper,lower,box, max_def, min_def]; split_ifs <;> grind

lemma magEnds (P : ℚ → Prop) (h : ∀ x : ℚ, x ∈ I → P |x|) :
    P (mag I).fst ∧ P (mag I).snd := by
  have a := h _ (left I)
  have b := h _ (right I)
  have t := I.fst_le_snd
  unfold mag; split
  · rename_i k; rw [abs_of_pos k] at a; rw [abs_of_pos (k.trans_le t)] at b; exact ⟨a,b⟩
  split
  · rename_i k; rw [abs_of_neg k] at b; rw [abs_of_neg (t.trans_lt k)] at a; exact ⟨b,a⟩
  · rename_i u v
    have z := h 0 ⟨le_of_not_gt u,le_of_not_gt v⟩
    rw [abs_zero] at z
    rw [abs_of_nonpos (le_of_not_gt u)] at a
    rw [abs_of_nonneg (le_of_not_gt v)] at b
    exact ⟨z,(spanEnds _ _ P a b).2⟩

theorem exercise_1_1_16_f : mag (times I J) = times (mag I) (mag J) := by
  apply le_antisymm
  · let D := times (mag I) (mag J)
    have k := prodEnds I J (fun z => |z| ∈ D) (fun x a y b => by
      rw [abs_mul]; exact prodMem ((proposition_1_1_29 I).1 x a) ((proposition_1_1_29 J).1 y b))
    have z (h : (0 : ℚ) ∈ times I J) : (0 : ℚ) ∈ D := by
      by_cases a : (0 : ℚ) ∈ I
      · simpa using prodMem ((proposition_1_1_29 I).1 0 a) (left (mag J))
      by_cases b : (0 : ℚ) ∈ J
      · simpa using prodMem (left (mag I)) ((proposition_1_1_29 J).1 0 b)
      have s := prodEnds I J (fun t => 0 < t ∨ t < 0) (fun x p y q =>
        (ne_iff_lt_or_gt.mp (mul_ne_zero (fun e => a (e ▸ p)) (fun e => b (e ▸ q)))).symm)
      have ht := h.1
      have hu := h.2
      have t := prodEnds I J (fun t => (0 < I.fst ↔ 0 < J.fst) ↔ 0 < t)
        (fun x p y q => by
          rw [mul_pos_iff]
          simp only [NonemptyInterval.mem_def] at a b p q
          grind)
      exfalso; grind
    apply (proposition_1_1_29 _).2
    intro x p
    have h := bounded_abs (times I J) ((p035_l16 _ D.snd).mpr ⟨k.1.2,k.2.2⟩) p
    refine ⟨?_,h⟩
    by_cases c : (0 : ℚ) ∈ times I J
    · exact (z c).1.trans (abs_nonneg _)
    simp only [NonemptyInterval.mem_def] at c p
    rcases lt_or_ge x 0 with hx|hx
    · have u : (times I J).snd < 0 := by grind
      rw [abs_of_neg hx]; exact k.2.1.trans (by rw [abs_of_neg u]; exact neg_le_neg p.2)
    · have u : 0 < (times I J).fst := by grind
      rw [abs_of_nonneg hx]; exact k.1.1.trans (by rw [abs_of_pos u]; exact p.1)
  · apply (corners _ _ _).mpr
    have h (x : ℚ) (a : x ∈ I) := magEnds J (fun z => |x| * z ∈ mag (times I J))
      (fun y b => by rw [← abs_mul]; exact (proposition_1_1_29 _).1 _ (prodMem a b))
    have k := magEnds I (fun z => z*(mag J).fst ∈ mag (times I J) ∧ z*(mag J).snd ∈ mag (times I J)) h
    exact ⟨k.1.1,k.1.2,k.2⟩

theorem exercise_1_1_16_g : sep zeroI I ↔ sep (opp I) zeroI := neg_neg_iff_pos.symm
theorem exercise_1_1_16_h (a : sep zeroI I) (b : sep zeroI J) : sep zeroI (plus I J) := add_pos a b
theorem exercise_1_1_16_i (a : 0 < I.fst) (b : 0 < J.fst) : sep zeroI (times I J) := by
  change 0 < (times I J).fst; rw [(p031_l30 I J a.le b.le).1]; exact mul_pos a b
theorem exercise_1_1_16_j (h : 0 < (times I J).fst) :
    (0 < I.fst ∧ 0 < J.fst) ∨ (I.snd < 0 ∧ J.snd < 0) := by
  have p := mul_pos_iff.mp (h.trans_le (prodMem (left I) (left J)).1)
  have q := mul_pos_iff.mp (h.trans_le (prodMem (left I) (right J)).1)
  have r := mul_pos_iff.mp (h.trans_le (prodMem (right I) (left J)).1)
  grind
theorem exercise_1_1_16_k {n : ℕ} (hn : 0 < n) (F : Fin n → Q)
    (h : I.snd < ∑ i, (F i).fst) : ∃ i, I.snd / n < (F i).fst := by
  by_contra! k
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => k i)
  have a : (n : ℚ) ≠ 0 := by positivity
  simp [nsmul_eq_mul,a] at t
  exact h.not_ge (t.trans (by field_simp; rfl))
theorem exercise_1_1_16_l : times I (plus J K) ≤ plus (times I J) (times I K) ∧
    times A (plus (pt 1) (pt (-1))) ≠ plus (times A (pt 1)) (times A (pt (-1))) ∧
    (0 ≤ I.fst → 0 ≤ J.fst → 0 ≤ K.fst → times I (plus J K) = plus (times I J) (times I K)) := by
  refine ⟨?_,by decide +kernel,?_⟩
  · apply (corners _ _ _).mpr
    have h (x : ℚ) (a : x ∈ I) (y : ℚ) (b : y ∈ J) (z : ℚ) (c : z ∈ K) :
        x*(y+z) ∈ plus (times I J) (times I K) := by rw [mul_add]; exact sumMem (prodMem a b) (prodMem a c)
    exact ⟨h _ (left I) _ (left J) _ (left K),h _ (left I) _ (right J) _ (right K),
      h _ (right I) _ (left J) _ (left K),h _ (right I) _ (right J) _ (right K)⟩
  · intro a b c
    obtain ⟨u,v⟩ := p031_l30 I (plus J K) a (add_nonneg b c)
    obtain ⟨s,t⟩ := p031_l30 I J a b
    obtain ⟨p,q⟩ := p031_l30 I K a c
    rw [p029_l31,u,v]; simp [plus,box,s,t,p,q,mul_add]

abbrev EightIntervalComputations := @exercise_1_1_1_a
abbrev ExtremaDiagram := @exercise_1_1_1_b
abbrev FailedTelescoping := @exercise_1_1_1_c
abbrev AllowedReciprocals := @exercise_1_1_1_d
abbrev SumCommute := @exercise_1_1_16_a
abbrev SumAssociate := @exercise_1_1_16_b
abbrev ProductCommute := @exercise_1_1_16_c
abbrev ProductAssociate := @exercise_1_1_16_d
abbrev ProductOpposite := @exercise_1_1_16_e
abbrev ReflectedSquares := @exercise_1_1_2
abbrev WidthPowerExamples := @exercise_1_1_3
abbrev SeparationPointwise := @exercise_1_1_4
abbrev ProductDiagonal := @exercise_1_1_5_a
abbrev PositiveProductHull := @exercise_1_1_5_b
abbrev IntersectIntervals := @meet
abbrev PreserveIntersection := @exercise_1_1_6
abbrev SeparatedExtrema := @exercise_1_1_7
abbrev InclusionThreeWays := @exercise_1_1_8
abbrev EqualityThreeWays := @exercise_1_1_9
abbrev ZeroInDifference := @exercise_1_1_10
abbrev LeastIsUnique := @exercise_1_1_11
abbrev LeastSum := @exercise_1_1_12_a
abbrev LeastOpposite := @exercise_1_1_12_b
abbrev LeastReciprocal := @exercise_1_1_12_c
abbrev LeastAbsolute := @exercise_1_1_12_d
abbrev GapDifference := @exercise_1_1_13
abbrev SumLengths := @exercise_1_1_14_b
abbrev OppositeLengths := @exercise_1_1_14_c
abbrev NegativeLengths := @exercise_1_1_14_d
abbrev AbsoluteLengths := @exercise_1_1_14_e
abbrev AllExtremaInclusions := @exercise_1_1_15
abbrev AbsoluteProduct := @exercise_1_1_16_f
abbrev OppositeSign := @exercise_1_1_16_g
abbrev PositiveSum := @exercise_1_1_16_h
abbrev PositiveProduct := @exercise_1_1_16_i
abbrev PositiveFactors := @exercise_1_1_16_j
abbrev AboveAverage := @exercise_1_1_16_k
abbrev SubDistributivity := @exercise_1_1_16_l

end Bridger.RealAnalysisConstructive.Chapter01
