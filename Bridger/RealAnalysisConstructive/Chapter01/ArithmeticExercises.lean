import Bridger.RealAnalysisConstructive.Chapter01.Between

namespace Bridger.RealAnalysisConstructive.Chapter01
variable (A B C X Y : Number)

lemma shiftTube (r s : ℚ) : (embed r + tubeR s).boxes = tube (r+s) := by
  ext K
  constructor
  · rintro ⟨I,i,J,⟨n,p,u,v⟩,rfl⟩
    have e : I = pt r := i; subst I
    exact ⟨n,p,by change r + J.fst = _; rw [u]; ring,by change r + J.snd = _; rw [v]; ring⟩
  · rintro ⟨n,p,u,v⟩
    have a : (0:ℚ) < 1/n := by positivity
    refine ⟨pt r,rfl,box (s-1/n) (s+1/n) (by linarith),⟨n,p,rfl,rfl⟩,?_⟩
    apply (p029_l31 _ _).mpr
    change r+(s-1/n) = K.fst ∧ r+(s+1/n) = K.snd
    rw [u,v]; constructor <;> ring
theorem exercise_1_5_1 : (embed 3 + tubeR 4).boxes = tube 7 ∧ embed 3 + embed 4 ≈ embed 7 ∧
    embed 3 + tubeR 4 ≈ embed 7 ∧ embed 3 * tubeR 4 ≈ embed 12 := by
  have e : (embed 3 + tubeR 4).boxes = tube 7 := by rw [shiftTube]; norm_num
  refine ⟨e,sameRational.mpr ?_,sameRational.mpr (by rw [e]; exact (tubeFacts _).2),sameRational.mpr ?_⟩
  · rintro _ ⟨I,i,J,j,rfl⟩
    have a : I = pt 3 := i; have b : J = pt 4 := j; subst I; subst J
    norm_num [NonemptyInterval.mem_def,plus,pt,NonemptyInterval.pure,box]
  · rintro _ ⟨I,i,J,j,rfl⟩
    have a : I = pt 3 := i; subst I
    rw [show (12:ℚ) = 3*4 by norm_num]
    exact prodMem (left (pt 3)) ((tubeFacts 4).2 J j)
theorem exercise_1_5_2 :
    embed 2 + embed 3 ≈ embed 5 ∧ embed 2 * embed 3 ≈ embed 6 ∧
    maximal (embed 2) + maximal (embed 3) ≈ maximal (embed 5) ∧
    maximal (embed 2) * maximal (embed 3) ≈ maximal (embed 6) := by
  have h (X Y Z W : Number) (x : common X.boxes 2) (y : common Y.boxes 3)
      (z : common Z.boxes 5) (w : common W.boxes 6) : X+Y ≈ Z ∧ X*Y ≈ W := by
    constructor
    · rintro _ ⟨I,i,J,j,rfl⟩ K k
      exact ⟨5,by rw [show (5:ℚ)=2+3 by norm_num]; exact sumMem (x I i) (y J j),z K k⟩
    · rintro _ ⟨I,i,J,j,rfl⟩ K k
      exact ⟨6,by rw [show (6:ℚ)=2*3 by norm_num]; exact prodMem (x I i) (y J j),w K k⟩
  have p (r : ℚ) := sameRational.mp (Setoid.refl (embed r))
  have q (r : ℚ) := sameRational.mp (Setoid.symm (p058_l03 r).1)
  obtain ⟨a,b⟩ := h (embed 2) (embed 3) (embed 5) (embed 6) (p 2) (p 3) (p 5) (p 6)
  exact ⟨a,b,h (maximal (embed 2)) (maximal (embed 3)) (maximal (embed 5)) (maximal (embed 6))
    (q 2) (q 3) (q 5) (q 6)⟩
theorem exercise_1_5_4_a (h : A+C ≈ B+C) : A ≈ B := by
  have k (X : Number) : (X+C)+ -C ≈ X := by
    have t := (proposition_1_5_4 X C (-C)).2.1
    have u := (proposition_1_5_2 X (C-C) X 0 (Setoid.refl X) (exercise_1_5_3_c C)).1
    exact Setoid.trans (Setoid.symm t) (Setoid.trans u (exercise_1_5_3_b X))
  have r := (proposition_1_5_2 _ (-C) _ (-C) h (Setoid.refl _)).1
  exact Setoid.trans (Setoid.symm (k A)) (Setoid.trans r (k B))
theorem exercise_1_5_4_b : A ≈ B ↔ 0 ≈ B-A := by
  have e := Setoid.symm (exercise_1_5_3_c A)
  exact ⟨fun h => Setoid.trans e (proposition_1_5_2 A (-A) B (-A) h (Setoid.refl _)).1,
    fun h => exercise_1_5_4_a _ _ (-A) (Setoid.trans (Setoid.symm e) h)⟩
theorem p063_l10 : -(A+B)+(A+B) ≈ 0 ∧ (-A + -B)+(A+B) ≈ 0 := by
  simp only [realEq,valAdd,valNeg,valZero]; constructor <;> ring
theorem exercise_1_5_4_c : -(A+B) ≈ -A + -B :=
  exercise_1_5_4_a _ _ (A+B) (Setoid.trans (p063_l10 A B).1 (Setoid.symm (p063_l10 A B).2))
theorem exercise_1_5_4_d : -(-A) ≈ A :=
  exercise_1_5_4_a _ _ (-A) (Setoid.trans (proposition_1_5_4 (-(-A)) (-A) 0).1
    (Setoid.trans (exercise_1_5_3_c (-A)) (Setoid.symm (exercise_1_5_3_c A))))
lemma switchProduct (X Y : Number) : X*Y ≈ Y*X := (proposition_1_5_4 X Y 0).2.2.2.2.1
lemma undoFactor (X : Number) (p : apart C) : invR C p * (C*X) ≈ X := by
  have t := (proposition_1_5_4 (invR C p) C X).2.2.2.2.2.1
  have u : invR C p * C ≈ 1 := Setoid.trans (switchProduct _ _) (exercise_1_5_3_e C p)
  have v := (proposition_1_5_2 _ X _ X u (Setoid.refl _)).2.1
  exact Setoid.trans t (Setoid.trans v (exercise_1_5_3_d X))
theorem exercise_1_5_4_e (p : apart C) (h : C*A ≈ C*B) : A ≈ B := by
  have t := (proposition_1_5_2 (invR C p) _ (invR C p) _ (Setoid.refl _) h).2.1
  exact Setoid.trans (Setoid.symm (undoFactor C A p)) (Setoid.trans t (undoFactor C B p))
theorem exercise_1_5_4_f (p : apart A) : A ≈ B ↔ divR B A p ≈ 1 := by
  constructor
  · intro h
    exact Setoid.trans (proposition_1_5_2 B (invR A p) A (invR A p) (Setoid.symm h) (Setoid.refl _)).2.1
      (exercise_1_5_3_e A p)
  · intro h
    exact exercise_1_5_4_e A B _ (invApart A p)
      (Setoid.trans (switchProduct _ _) (Setoid.trans (exercise_1_5_3_e A p)
        (Setoid.symm (Setoid.trans (switchProduct _ _) h))))
theorem exercise_1_5_4_g (p : apart A) : invR (invR A p) (invApart A p) ≈ A :=
  exercise_1_5_4_e _ _ _ (invApart A p) (Setoid.trans (exercise_1_5_3_e _ (invApart A p))
    (Setoid.symm (Setoid.trans (switchProduct _ _) (exercise_1_5_3_e A p))))
abbrev exercise_1_5_6_a (X : Number) := (corollary_1_5_8 X X X).1
abbrev exercise_1_5_6_b (X : Number) := (corollary_1_5_8 X X X).2.1
abbrev exercise_1_5_6_c (X Y Z : Number) := (corollary_1_5_8 X Y Z).2.2.1
abbrev exercise_1_5_6_d (Y Z : Number) := (corollary_1_5_8 Y Y Z).2.2.2.1
abbrev exercise_1_5_6_e (Y Z : Number) := (corollary_1_5_8 Y Y Z).2.2.2.2.1
abbrev exercise_1_5_6_f (Y Z : Number) := (corollary_1_5_8 Y Y Z).2.2.2.2.2.1
abbrev exercise_1_5_6_g (Y Z : Number) := (corollary_1_5_8 Y Y Z).2.2.2.2.2.2
abbrev exercise_1_5_7_a (X : Number) := (proposition_1_5_18 X X).1
abbrev exercise_1_5_7_b (X Y : Number) := (proposition_1_5_18 X Y).2.1
abbrev exercise_1_5_7_d (X Y : Number) := (proposition_1_5_18 X Y).2.2
theorem exercise_1_5_7_c (h : unitR (A*B)) : ∃ t a b, invR (A*B) t ≈ invR A a * invR B b :=
  ⟨(proposition_1_5_18 _ A).1.mp h,(corollary_1_5_6 A B A).2.2.1 ((proposition_1_5_18 _ A).1.mp h)⟩
abbrev exercise_1_5_8 := corollary_1_5_28
theorem exercise_1_5_9_a (a : 0 ≤ A) (b : 0 ≤ B) (t : 1 ≤ A*B) (k : B < 1) : 1 < A := by
  simp only [realLe,realLt,valZero,valOne,valMul] at *
  by_contra! h; nlinarith
theorem exercise_1_5_9_b (a : 0 ≤ A) (b : 0 ≤ B) (t : 1 < A*B) : 1 < A ∨ 1 < B := by
  obtain ⟨Z,z,_,⟨I,i,J,j,rfl⟩,p⟩ := t
  have e : Z = pt 1 := z; subst Z
  change 1 < (times I J).fst at p
  rcases exercise_1_1_16_j I J (zero_lt_one.trans p) with ⟨u,v⟩|⟨u,v⟩
  · rw [(p031_l30 _ _ u.le v.le).1] at p
    rcases lt_or_ge 1 I.fst with h|h
    · exact .inl (fromLeft i h)
    · exact .inr (fromLeft j (by nlinarith))
  · exact (a (fromRight i u)).elim

def productR (L : List Number) := L.foldr (· * ·) 1
def totalR (L : List Number) := L.foldr (· + ·) 0
lemma nnProduct (L : List Number) (h : ∀ x ∈ L, 0 ≤ x) : 0 ≤ productR L := by
  induction L with
  | nil => change (0:Number) ≤ 1; simp [realLe]
  | cons x L ih =>
    change 0 ≤ x * productR L
    have p := h x (by simp); have q := ih (fun y t => h y (by simp [t]))
    simp only [realLe,valZero,valMul] at *; exact mul_nonneg p q
theorem exercise_1_5_10_a (L : List Number) (h : ∀ x ∈ L, 0 ≤ x) (p : 1 < productR L) :
    ∃ x ∈ L, 1 < x := by
  induction L with
  | nil => exact (lt_irrefl (val 1) (realLt.mp p)).elim
  | cons x L ih =>
    have a := h x (by simp)
    have b : ∀ y ∈ L, 0 ≤ y := fun y t => h y (by simp [t])
    rcases exercise_1_5_9_b x _ a (nnProduct _ b) p with k|k
    · exact ⟨x,by simp,k⟩
    obtain ⟨y,u,v⟩ := ih b k; exact ⟨y,by simp [u],v⟩
theorem exercise_1_5_10_b (L : List Number) (h : ∀ x ∈ L, 0 < x)
    (p : totalR L < embed L.length) : ∃ x ∈ L, x < 1 := by
  induction L with
  | nil => simp [totalR,realLt] at p
  | cons x L ih =>
    have k : x + totalR L < 1 + embed L.length := by
      change x + totalR L < embed (L.length+1 : ℕ) at p
      simpa [realLt,add_comm] using p
    rcases (corollary_1_5_12 _ _ _ _).1 k with q|q
    · exact ⟨x,by simp,q⟩
    obtain ⟨y,u,v⟩ := ih (fun y t => h y (by simp [t])) q; exact ⟨y,by simp [u],v⟩

lemma removeFactor {a : Number} {L : List Number} (h : ∀ x ∈ L, 0 < x) (m : a ∈ L) :
    ∃ M : List Number, L.length = M.length+1 ∧ (∀ x ∈ M, 0 < x) ∧
      val (productR L) = val a * val (productR M) ∧ val (totalR L) = val a + val (totalR M) := by
  induction L with
  | nil => simp at m
  | cons x L ih =>
    have u : ∀ y ∈ L, 0 < y := fun y t => h y (by simp [t])
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨L,rfl,u,valMul,valAdd⟩
    obtain ⟨M,k,v,w,z⟩ := ih u m
    refine ⟨x::M,by simp [k],?_,?_,?_⟩
    · intro y t; rcases List.mem_cons.mp t with rfl|t
      · exact h _ (by simp)
      · exact v _ t
    · change val (x*productR L) = val a * val (x*productR M)
      rw [valMul,w,valMul]; ring
    · change val (x+totalR L) = val a + val (x+totalR M)
      rw [valAdd,z,valAdd]; ring
theorem p072_l16 (a : A < 1) (b : 1 < B) :
    -(A*B)+A+B ≈ (B-1)*(1-A)+1 ∧ 1 < -(A*B)+A+B := by
  simp only [realEq,realLt,valOne,valNeg,valAdd,valSub,valMul] at *
  exact ⟨by ring,by nlinarith [mul_pos (sub_pos.mpr b) (sub_pos.mpr a)]⟩
theorem exercise_1_5_10_c (L : List Number) (h : ∀ x ∈ L, 0 < x) (p : productR L ≈ 1) :
    embed L.length ≤ totalR L := by
  suffices ∀ n : ℕ, ∀ K : List Number, K.length = n → (∀ x ∈ K, 0 < x) →
      productR K ≈ 1 → embed K.length ≤ totalR K from this _ L rfl h p
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K len pos one bad
    obtain ⟨a,i,u⟩ := exercise_1_5_10_b K pos bad
    obtain ⟨M,m,q,d,s⟩ := removeFactor pos i
    have t : 1 < productR M := by
      have v := pos a i
      simp only [realLt,realEq,valOne,valZero] at u v one ⊢
      exact lt_of_mul_lt_mul_left (show val a * 1 < val a * val (productR M) by
        rw [mul_one,← d,one]; exact u) v.le
    obtain ⟨b,j,w⟩ := exercise_1_5_10_a M (fun x r => proposition_1_2_20
      (0:Number).valid.2 x.valid.2 (q x r)) t
    obtain ⟨N,k,r,c,f⟩ := removeFactor q j
    have x : 0 < a*b := (proposition_1_5_14 a b).mpr (.inl ⟨pos a i,q b j⟩)
    have y : productR ((a*b)::N) ≈ 1 := by
      change (a*b)*productR N ≈ 1
      rw [realEq,valMul,valMul,mul_assoc,← c,← d]; exact realEq.mp one
    have z := ih (N.length+1) (by omega) ((a*b)::N) rfl (by
      intro d j; rcases List.mem_cons.mp j with rfl|j
      · exact x
      · exact r _ j) y
    have g := (p072_l16 a b u w).2
    change embed (N.length+1 : ℕ) ≤ a*b+totalR N at z
    change totalR K < embed K.length at bad
    rw [m,k] at bad
    simp only [realLe,realLt,valOne,valAdd,valNeg,valEmbed,Nat.cast_add,Nat.cast_one,
      Rat.cast_add,Rat.cast_one,Rat.cast_natCast] at z g bad
    linarith
theorem exercise_1_5_11 (a : A ≤ B → X ≈ Y) (b : B ≤ A → X ≈ Y) : X ≈ Y :=
  corollary_1_2_27.mpr ⟨remark_1_5_36 A B X Y (fun h => weakOf (a h)) (fun h => weakOf (b h)),
    remark_1_5_36 A B Y X (fun h => weakOf (compatibleFlip (a h))) (fun h => weakOf (compatibleFlip (b h)))⟩
theorem exercise_1_5_12 : embed (1/2)*(absR A+A) ≈ maxR A 0 ∧ embed (1/2)*(absR A-A) ≈ maxR (-A) 0 := by
  constructor <;> apply exercise_1_5_11 A 0 <;> simp only [realEq,realLe,valMul,valEmbed,valMax,valAbs,
    valZero,valNeg,valSub,valAdd,abs_eq_max_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] <;> grind

abbrev ThreeAndFour := @exercise_1_5_1
abbrev TwoAndThree := @exercise_1_5_2
abbrev UnitInverseProduct := @exercise_1_5_7_c
abbrev DistanceTranslation := @exercise_1_5_8
abbrev SmallerFactor := @exercise_1_5_9_a
abbrev LargerFactor := @exercise_1_5_9_b
abbrev LargeProduct := @exercise_1_5_10_a
abbrev SmallSum := @exercise_1_5_10_b
abbrev UnitProductMean := @exercise_1_5_10_c
abbrev GroupingDeficit := @p072_l16
abbrev EqualityByWeakCases := @exercise_1_5_11
abbrev PositiveAndNegativeParts := @exercise_1_5_12

abbrev CancelRightSum := @exercise_1_5_4_a
abbrev EqualityDifference := @exercise_1_5_4_b
abbrev CommonCancellingSum := @p063_l10
abbrev NegativeSum := @exercise_1_5_4_c
abbrev DoubleNegative := @exercise_1_5_4_d
abbrev CancelProduct := @exercise_1_5_4_e
abbrev QuotientOne := @exercise_1_5_4_f
abbrev DoubleInverse := @exercise_1_5_4_g
abbrev NegateNegative := @exercise_1_5_6_a
abbrev NegatePositive := @exercise_1_5_6_b
abbrev TranslateStrict := @exercise_1_5_6_c
abbrev TranslateNegative := @exercise_1_5_6_d
abbrev TranslatePositive := @exercise_1_5_6_e
abbrev TranslateNonpositive := @exercise_1_5_6_f
abbrev TranslateNonnegative := @exercise_1_5_6_g
abbrev SeparatedUnit := @exercise_1_5_7_a
abbrev ProductUnit := @exercise_1_5_7_b
abbrev SummandUnit := @exercise_1_5_7_d

end Bridger.RealAnalysisConstructive.Chapter01
