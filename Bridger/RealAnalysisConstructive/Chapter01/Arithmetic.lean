import Bridger.RealAnalysisConstructive.Chapter01.Interpretation

namespace Bridger.RealAnalysisConstructive.Chapter01
variable (A B C D : Number)

theorem proposition_1_5_2 (a : A ≈ C) (b : B ≈ D) :
    A+B ≈ C+D ∧ A*B ≈ C*D ∧ (∀ h : apart A, ∃ k : apart C, invR A h ≈ invR C k) ∧
    absR A ≈ absR C ∧ maxR A B ≈ maxR C D ∧ minR A B ≈ minR C D ∧ -A ≈ -C := by
  obtain ⟨s,t,u,v,w,x,y⟩ := proposition_1_2_17 (F := A.boxes) (U := C.boxes) (G := B.boxes) (V := D.boxes) a b
  exact ⟨s,u,fun h => ⟨realApart.mpr (by rw [← realEq.mp a]; exact realApart.mp h),v⟩,w,x,y,t⟩

theorem p061_l23 : embed 3 + embed 2 ≈ embed 3 + tubeR 2 ∧
    ∃ h k l, invR (embed 2) h ≈ invR (tubeR 2) k ∧ invR (tubeR 2) k ≈ invR (maximal (embed 2)) l := by
  have t := exercise_1_4_1_b.1
  have h : apart (embed 2) := realApart.mpr (by norm_num)
  have a := (proposition_1_5_2 _ (embed 3) _ (embed 3) (Setoid.symm t) (Setoid.refl _)).2.2.1 h
  obtain ⟨k,p⟩ := a
  obtain ⟨l,q⟩ := (proposition_1_5_2 _ (embed 3) _ (embed 3) (Setoid.trans t (p058_l03 2).1) (Setoid.refl _)).2.2.1 k
  exact ⟨(proposition_1_5_2 _ _ _ _ (Setoid.refl _) (Setoid.symm t)).1,h,k,l,p,q⟩
theorem p061_l36_counterexample : ¬ embed 3 + embed 2 ≈ embed 2 + tubeR 2 := by
  have h := realEq.mp exercise_1_4_1_b.1
  rw [realEq,valAdd,valAdd,h]; norm_num

theorem exercise_1_5_3_a : A*(B+C) ≈ A*B + A*C :=
  (proposition_1_2_18 A.valid.2 B.valid.2 C.valid.2).2.1
theorem exercise_1_5_3_b : A + 0 ≈ A := by
  change compatible (liftTwo plus A.boxes (ratFam 0)) A.boxes
  rintro _ ⟨I,i,J,j,rfl⟩ K k
  have e : J = pt 0 := j; subst J
  obtain ⟨x,u,v⟩ := A.valid.2 I i K k
  exact ⟨x,by simpa using sumMem u (show (0:ℚ) ∈ pt 0 from left _),v⟩
theorem exercise_1_5_3_c : A-A ≈ 0 := by
  apply sameRational.mpr
  rintro _ ⟨I,i,_,⟨J,j,rfl⟩,rfl⟩
  obtain ⟨x,u,v⟩ := A.valid.2 _ i _ j
  simpa [diff] using subMem u v
theorem exercise_1_5_3_d : 1*B ≈ B := by
  change compatible (liftTwo times (ratFam 1) B.boxes) B.boxes
  rintro _ ⟨I,i,J,j,rfl⟩ K k
  have e : I = pt 1 := i; subst I
  obtain ⟨x,u,v⟩ := B.valid.2 _ j _ k
  exact ⟨x,by simpa using prodMem (show (1:ℚ) ∈ pt 1 from left _) u,v⟩
theorem exercise_1_5_3_e (h : apart A) : divR A A h ≈ 1 := by
  apply sameRational.mpr
  rintro _ ⟨I,i,_,⟨J,j,k,rfl⟩,rfl⟩
  obtain ⟨x,u,v⟩ := A.valid.2 _ i _ j
  have t : x ≠ 0 := k.elim (fun a => (a.trans_le v.1).ne') (fun a => (v.2.trans_lt a).ne)
  simpa [t] using prodMem u ((proposition_1_1_21 J k).1 x v)

theorem proposition_1_5_4 : A+B ≈ B+A ∧ A+(B+C) ≈ (A+B)+C ∧ A+0 ≈ A ∧ A-A ≈ 0 ∧
    A*B ≈ B*A ∧ A*(B*C) ≈ (A*B)*C ∧ 1*B ≈ B ∧ (∀ h, divR A A h ≈ 1) ∧ A*(B+C) ≈ A*B+A*C := by
  obtain ⟨p,q,r,_⟩ := proposition_1_2_18 A.valid.2 B.valid.2 C.valid.2
  refine ⟨?_,r,exercise_1_5_3_b A,exercise_1_5_3_c A,?_,p,exercise_1_5_3_d B,exercise_1_5_3_e A,q⟩
  · rintro _ ⟨I,i,J,j,rfl⟩ _ ⟨K,k,L,l,rfl⟩
    obtain ⟨x,a,b⟩ := A.valid.2 I i L l; obtain ⟨y,c,d⟩ := B.valid.2 J j K k
    exact ⟨_,sumMem a c,by rw [add_comm]; exact sumMem d b⟩
  · rintro _ ⟨I,i,J,j,rfl⟩ _ ⟨K,k,L,l,rfl⟩
    obtain ⟨x,a,b⟩ := A.valid.2 I i L l; obtain ⟨y,c,d⟩ := B.valid.2 J j K k
    exact ⟨_,prodMem a c,by rw [mul_comm]; exact prodMem d b⟩

theorem exercise_1_5_5_a : A < B ↔ 0 < B-A := by
  constructor
  · rintro ⟨I,i,J,j,t⟩
    exact ⟨pt 0,rfl,diff J I,⟨J,j,_,⟨I,i,rfl⟩,rfl⟩,(proposition_1_1_19 I J).mp t⟩
  · rintro ⟨Z,z,_,⟨J,j,_,⟨I,i,rfl⟩,rfl⟩,t⟩
    have e : Z = pt 0 := z; subst Z
    exact ⟨I,i,J,j,(proposition_1_1_19 I J).mpr t⟩
theorem exercise_1_5_5_b : A ≤ B ↔ 0 ≤ B-A := by
  change weak A.boxes B.boxes ↔ weak (ratFam 0) (B-A).boxes
  rw [weak_iff,(p052_l09 _ _).2.2.2]; constructor
  · rintro h _ ⟨J,j,_,⟨I,i,rfl⟩,rfl⟩
    change 0 ≤ J.snd + -I.fst; linarith [h I i J j]
  · intro h I i J j
    have k : 0 ≤ J.snd + -I.fst := h (diff J I) ⟨J,j,_,⟨I,i,rfl⟩,rfl⟩
    linarith
theorem proposition_1_5_7 : (A < B ↔ 0 < B-A) ∧ (A ≤ B ↔ 0 ≤ B-A) :=
  ⟨exercise_1_5_5_a A B,exercise_1_5_5_b A B⟩

theorem corollary_1_5_5 : (A+C ≈ B+C → A ≈ B) ∧ (A ≈ B ↔ 0 ≈ B-A) ∧
    -(A+C) ≈ -A + -C ∧ -(-A) ≈ A := by
  simp only [realEq,valAdd,valNeg,valZero,valSub]; constructor
  · exact add_right_cancel
  exact ⟨by constructor <;> intro h <;> linarith,by ring,by ring⟩

theorem proposition_1_5_11 (h : 0 < A+B) : 0 < A ∨ 0 < B := by
  obtain ⟨Z,z,_,⟨I,i,J,j,rfl⟩,t⟩ := h
  have e : Z = pt 0 := z; subst Z
  change 0 < I.fst+J.fst at t
  rcases lt_or_ge 0 I.fst with p|p
  · exact .inl (fromLeft i p)
  · exact .inr (fromLeft j (by linarith))
theorem proposition_1_5_14 : 0 < A*B ↔ (0 < A ∧ 0 < B) ∨ (A < 0 ∧ B < 0) := by
  constructor
  · rintro ⟨Z,z,_,⟨I,i,J,j,rfl⟩,t⟩
    have e : Z = pt 0 := z; subst Z
    exact (exercise_1_1_16_j I J t).imp (fun p => ⟨fromLeft i p.1,fromLeft j p.2⟩)
      (fun p => ⟨fromRight i p.1,fromRight j p.2⟩)
  · intro h; simpa only [realLt,valZero,valMul,mul_pos_iff] using h
lemma factorApart (h : apart (A*B)) : apart A ∧ apart B := by
  rcases h with k|k
  · have p : 0 < -A*B := by simp only [realLt,valMul,valNeg,valZero] at *; nlinarith
    rcases (proposition_1_5_14 _ _).mp p with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨.inl (by simpa [realLt] using a),.inr b⟩
    · exact ⟨.inr (by simpa [realLt] using a),.inl b⟩
  · rcases (proposition_1_5_14 _ _).mp k with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨.inr a,.inr b⟩
    · exact ⟨.inl a,.inl b⟩
lemma invApart (h : apart A) : apart (invR A h) := realApart.mpr (by rw [valInv]; exact inv_ne_zero (realApart.mp h))
theorem corollary_1_5_6 : (apart C → C*A ≈ C*B → A ≈ B) ∧ (∀ a, A ≈ B ↔ divR B A a ≈ 1) ∧
    (∀ h : apart (A*B), ∃ a b, invR (A*B) h ≈ invR A a * invR B b) ∧
    (∀ h, invR (invR A h) (invApart _ h) ≈ A) := by
  refine ⟨fun h k => realEq.mpr (mul_left_cancel₀ (realApart.mp h) (by simpa using realEq.mp k)),?_,?_,?_⟩
  · intro a; rw [realEq,realEq,valDiv,valOne,div_eq_one_iff_eq (realApart.mp a),eq_comm]
  · intro h; exact ⟨(factorApart _ _ h).1,(factorApart _ _ h).2,by simp [realEq,mul_comm]⟩
  · intro h; simp [realEq]
theorem corollary_1_5_8 : (A < 0 ↔ 0 < -A) ∧ (0 < A ↔ -A < 0) ∧ (A+C < B+C ↔ A < B) ∧
    (B < 0 ↔ B+C < C) ∧ (0 < B ↔ C < B+C) ∧ (B ≤ 0 ↔ B+C ≤ C) ∧ (0 ≤ B ↔ C ≤ B+C) := by
  simp [realLt,realLe]
theorem proposition_1_5_9 (a : 0 ≤ B) (b : 0 < C) : 0 < B+C := by
  simp only [realLe,realLt,valZero,valAdd] at *; exact add_pos_of_nonneg_of_pos a b
theorem proposition_1_5_10 (h : A < C) (k : B ≤ D) : A+B < C+D := by
  simp only [realLe,realLt,valAdd] at *; exact add_lt_add_of_lt_of_le h k
theorem corollary_1_5_12 : (A+B < C+D → A < C ∨ B < D) ∧ (C ≤ A → D ≤ B → C+D ≤ A+B) := by
  constructor
  · intro h
    have k : 0 < (C-A)+(D-B) := by simp only [realLt,valAdd,valSub,valZero] at *; linarith
    exact (proposition_1_5_11 _ _ k).imp (exercise_1_5_5_a _ _).mpr (exercise_1_5_5_a _ _).mpr
  · simp only [realLe,valAdd]; exact fun a b => add_le_add a b
theorem proposition_1_5_13 {I J : Q} (i : I ∈ A.boxes) (j : J ∈ B.boxes) :
    embed (I.fst+J.fst) ≤ A+B ∧ A+B ≤ embed (I.snd+J.snd) :=
  memberBounds (A := A+B) (I := plus I J) ⟨I,i,J,j,rfl⟩
theorem corollary_1_5_15 : C*A < C*B ↔ (0 < C ∧ A < B) ∨ (C < 0 ∧ B < A) := by
  have h : C*A < C*B ↔ 0 < C*(B-A) := by
    simp only [realLt,valMul,valSub,valZero,mul_sub,sub_pos]
  rw [h,proposition_1_5_14]; simp [realLt,sub_pos,sub_neg]
theorem lemma_1_5_16 (h : A*B ≈ 1) : ∃ a, B ≈ invR A a := by
  have t : 0 < A*B := realLt.mpr (by rw [realEq.mp h]; simp)
  have u : apart A := (proposition_1_5_14 A B).mp t |>.elim (fun k => .inr k.1) (fun k => .inl k.1)
  refine ⟨u,(corollary_1_5_6 B (invR A u) A).1 u ?_⟩
  exact Setoid.trans h (Setoid.symm (exercise_1_5_3_e A u))
def unitR := ∃ X : Number, A*X ≈ 1
theorem proposition_1_5_18 : (unitR A ↔ apart A) ∧ (unitR (A*B) ↔ unitR A ∧ unitR B) ∧
    (unitR (A+B) → unitR A ∨ unitR B) := by
  have k (X : Number) : unitR X ↔ apart X := by
    constructor
    · rintro ⟨Y,h⟩; obtain ⟨a,_⟩ := lemma_1_5_16 X Y h; exact a
    · intro h; exact ⟨invR X h,exercise_1_5_3_e X h⟩
  refine ⟨k A,?_,?_⟩
  · rw [k,k,k]; refine ⟨factorApart A B,?_⟩
    rintro ⟨a|a,b|b⟩
    · exact .inr ((proposition_1_5_14 _ _).mpr (.inr ⟨a,b⟩))
    · left; simp only [realLt,valMul,valZero] at *; exact mul_neg_of_neg_of_pos a b
    · left; simp only [realLt,valMul,valZero] at *; exact mul_neg_of_pos_of_neg a b
    · exact .inr ((proposition_1_5_14 _ _).mpr (.inl ⟨a,b⟩))
  · rw [k,k,k]; rintro (h|h)
    · have t : 0 < -A + -B := by simp only [realLt,valZero,valNeg,valAdd] at *; linarith
      exact (proposition_1_5_11 _ _ t).imp (fun p => .inl ((corollary_1_5_8 A B A).1.mpr p))
        (fun p => .inl ((corollary_1_5_8 B A B).1.mpr p))
    · exact (proposition_1_5_11 _ _ h).imp Or.inr Or.inr

abbrev SubstitutePresentations := @proposition_1_5_2
abbrev TwoPresentations := @p061_l23
abbrev WrongSingletonSum := @p061_l36_counterexample
abbrev RealDistribution := @exercise_1_5_3_a
abbrev RealZeroSum := @exercise_1_5_3_b
abbrev RealSelfDifference := @exercise_1_5_3_c
abbrev RealUnitProduct := @exercise_1_5_3_d
abbrev RealSelfQuotient := @exercise_1_5_3_e
abbrev NineLaws := @proposition_1_5_4
abbrev StrictDifferenceOrder := @exercise_1_5_5_a
abbrev WeakDifferenceOrder := @exercise_1_5_5_b
abbrev DifferenceOrder := @proposition_1_5_7
abbrev AdditiveIdentities := @corollary_1_5_5
abbrev PositiveSummand := @proposition_1_5_11
abbrev SameSignProduct := @proposition_1_5_14
abbrev MultiplicativeIdentities := @corollary_1_5_6
abbrev TranslateOrder := @corollary_1_5_8
abbrev NonnegativePlusPositive := @proposition_1_5_9
abbrev MixedSumOrder := @proposition_1_5_10
abbrev SplitSumOrder := @corollary_1_5_12
abbrev SumBracket := @proposition_1_5_13
abbrev MultiplyOrder := @corollary_1_5_15
abbrev UniqueFactorInverse := @lemma_1_5_16
abbrev RealUnit := @unitR
abbrev UnitLaws := @proposition_1_5_18

end Bridger.RealAnalysisConstructive.Chapter01
