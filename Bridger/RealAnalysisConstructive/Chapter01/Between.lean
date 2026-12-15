import Bridger.RealAnalysisConstructive.Chapter01.Arithmetic

namespace Bridger.RealAnalysisConstructive.Chapter01
variable (A B C D E X Y : Number)

theorem proposition_1_5_19 (F G H : Fam) :
    strong (liftTwo upper F G) H ↔ strong F H ∧ strong G H := by
  constructor
  · rintro ⟨_,⟨I,i,J,j,rfl⟩,K,k,h⟩
    obtain ⟨a,b⟩ := (proposition_1_1_32 I J K).2.1.mp h
    exact ⟨⟨I,i,K,k,a⟩,⟨J,j,K,k,b⟩⟩
  · rintro ⟨⟨I,i,K,k,a⟩,⟨J,j,L,l,b⟩⟩
    rcases le_total K.fst L.fst with t|t
    · exact ⟨_,⟨I,i,J,j,rfl⟩,L,l,max_lt (lt_of_lt_of_le a t) b⟩
    · exact ⟨_,⟨I,i,J,j,rfl⟩,K,k,max_lt a (lt_of_lt_of_le b t)⟩
theorem proposition_1_5_20 : C < maxR A B ↔ C < A ∨ C < B := by
  constructor
  · rintro ⟨K,k,_,⟨I,i,J,j,rfl⟩,p⟩
    exact ((proposition_1_1_32 I J K).1.mp p).imp (fun a => ⟨K,k,I,i,a⟩) (fun b => ⟨K,k,J,j,b⟩)
  · rintro (⟨K,k,I,i,t⟩|⟨K,k,J,j,t⟩)
    · obtain ⟨J,j,_⟩ := B.valid.1 1 one_pos
      exact ⟨K,k,_,⟨I,i,J,j,rfl⟩,(proposition_1_1_32 I J K).1.mpr (.inl t)⟩
    · obtain ⟨I,i,_⟩ := A.valid.1 1 one_pos
      exact ⟨K,k,_,⟨I,i,J,j,rfl⟩,(proposition_1_1_32 I J K).1.mpr (.inr t)⟩
theorem proposition_1_5_21 : minR A B ≈ -maxR (-A) (-B) := by
  simp only [realEq,valMin,valNeg,valMax]; grind
theorem proposition_1_5_22 : (C < minR A B ↔ C < A ∧ C < B) ∧ (minR A B < C ↔ A < C ∨ B < C) ∧
    minR A B ≤ A ∧ A ≤ maxR A B := by
  refine ⟨by simp [realLt,lt_min_iff],?_,by simp [realLe],by simp [realLe]⟩
  constructor
  · rintro ⟨_,⟨I,i,J,j,rfl⟩,K,k,p⟩
    exact ((proposition_1_1_32 I J K).2.2.2.mp p).imp (fun a => ⟨I,i,K,k,a⟩) (fun b => ⟨J,j,K,k,b⟩)
  · rintro (⟨I,i,K,k,t⟩|⟨J,j,K,k,t⟩)
    · obtain ⟨J,j,_⟩ := B.valid.1 1 one_pos
      exact ⟨_,⟨I,i,J,j,rfl⟩,K,k,(proposition_1_1_32 I J K).2.2.2.mpr (.inl t)⟩
    · obtain ⟨I,i,_⟩ := A.valid.1 1 one_pos
      exact ⟨_,⟨I,i,J,j,rfl⟩,K,k,(proposition_1_1_32 I J K).2.2.2.mpr (.inr t)⟩
theorem proposition_1_5_23 : maxR A B ≈ B ↔ A ≤ B := by simp [realEq,realLe]
theorem corollary_1_5_24 : minR A B ≈ A ↔ A ≤ B := by simp [realEq,realLe]
theorem proposition_1_5_25 : absR A ≈ maxR A (-A) := by simp [realEq,abs_eq_max_neg]
theorem proposition_1_5_26 :
    (absR A < B ↔ -B < A ∧ A < B) ∧ (absR A ≤ B ↔ -B ≤ A ∧ A ≤ B) ∧
    (C < absR A ↔ C < A ∨ C < -A) := by
  refine ⟨by simp [realLt,abs_lt],by simp [realLe,abs_le],?_⟩
  have h := proposition_1_5_20 A (-A) C
  simp only [realLt] at *
  rwa [realEq.mp (proposition_1_5_25 A)]
theorem p066_l12 : (C ≤ absR A ↔ C ≤ A ∨ C ≤ -A) ∧
    (C ≤ absR A ↔ ¬(A < C ∧ -A < C)) := by
  refine ⟨by simp [realLe,abs_eq_max_neg,le_max_iff],?_⟩
  change ¬absR A < C ↔ _
  have k : absR A < C ↔ A < C ∧ -A < C := by
    simp only [realLt,realEq.mp (proposition_1_5_25 A),valMax,max_lt_iff]
  exact not_congr k
theorem corollary_1_5_27 (a : A ≤ X) (b : X ≤ B) (c : A ≤ Y) (d : Y ≤ B) : absR (X-Y) ≤ B-A := by
  simp only [realLe,valAbs,valSub,abs_le] at *; constructor <;> linarith
theorem corollary_1_5_28 : (absR (X-A) < E ↔ A-E < X ∧ X < A+E) ∧
    (absR (X-A) ≤ E ↔ A-E ≤ X ∧ X ≤ A+E) := by
  simp only [realLt,realLe,valAbs,valSub,valAdd,abs_lt,abs_le]; grind
theorem corollary_1_5_29 : (0 < absR A ↔ 0 < A ∨ A < 0) ∧ 0 ≤ absR A ∧ (absR A ≈ 0 ↔ A ≈ 0) := by
  have k := (proposition_1_5_26 A A 0).2.2
  exact ⟨by simpa only [realLt,valZero,valNeg,neg_pos] using k,by simp [realLe],by simp [realEq]⟩
theorem p066_l12_obstruction (h : ∀ X C : Number, C ≤ absR X → C ≤ X ∨ C ≤ -X) :
    ∀ X : Number, 0 ≤ X ∨ X ≤ 0 :=
  fun X => (h X 0 (corollary_1_5_29 X).2.1).imp id (fun k => by simpa [realLe] using k)
theorem p066_l12_corrected (p : 0 ≤ A ∨ A ≤ 0) (k : C ≤ absR A) : C ≤ A ∨ C ≤ -A := by
  rcases p with p|p
  · left; rw [realLe,valAbs,abs_of_nonneg (by simpa using realLe.mp p)] at k; exact realLe.mpr k
  · right; rw [realLe,valAbs,abs_of_nonpos (by simpa using realLe.mp p)] at k
    rw [realLe,valNeg]; exact k
theorem proposition_1_5_30 : (0 ≤ A → absR A ≈ A) ∧ (A ≤ 0 → absR A ≈ -A) ∧ A ≤ absR A ∧ -A ≤ absR A := by
  simp only [realLe,realEq,valZero,valAbs,valNeg]
  exact ⟨abs_of_nonneg,abs_of_nonpos,le_abs_self _,neg_le_abs _⟩
theorem corollary_1_5_31 :
    (A < C → C < B → absR C < maxR (absR A) (absR B)) ∧
    (A ≤ C → C ≤ B → absR C ≤ maxR (absR A) (absR B)) := by
  simp only [realLt,realLe,valMax,valAbs,abs_eq_max_neg]; grind
theorem theorem_1_5_32 : absR (A+B) ≤ absR A + absR B := by
  rw [realLe,valAbs,valAdd,valAdd,valAbs,valAbs]; exact abs_add_le _ _
def viable {n : ℕ} (P : Fin n → Prop) := ¬∀ i, ¬P i
theorem lemma_1_5_34 : ¬(¬A < B ∧ ¬B < A ∧ ¬A ≈ B) :=
  fun h => h.2.2 (corollary_1_2_27.mpr ⟨h.2.1,h.1⟩)
theorem p068_l14 (p : A < B → X ≈ Y) (q : B < A → X ≈ Y) (r : A ≈ B → X ≈ Y) : X ≈ Y := by
  have k (h : ¬X ≈ Y) : False := lemma_1_5_34 A B ⟨h ∘ p,h ∘ q,h ∘ r⟩
  exact (p057_l05 _ _).mpr ⟨fun t => k fun e => ((p057_l05 _ _).mp e).1 t,
    fun t => k fun e => ((p057_l05 _ _).mp e).2 t⟩
theorem proposition_1_5_35 : absR (B-A) ≈ maxR A B - minR A B := by
  apply p068_l14 A B <;> simp only [realLt,realEq,valAbs,valSub,valMax,valMin,abs_eq_max_neg] <;> grind
theorem remark_1_5_36 (a : A ≤ B → X ≤ Y) (b : B ≤ A → X ≤ Y) : X ≤ Y := by
  intro h
  refine a ?_ h
  intro k
  exact b (proposition_1_2_20 B.valid.2 A.valid.2 k) h
theorem lemma_1_5_37 : C + maxR A B ≈ maxR (C+A) (C+B) := by
  simp only [realEq,valAdd,valMax]; grind
theorem p068_l30 (L : List Number) :
    C + L.foldl maxR A ≈ (L.map (C + ·)).foldl maxR (C+A) := by
  induction L generalizing A with
  | nil => exact Setoid.refl _
  | cons B L ih =>
    have k (X Y : Number) (h : X ≈ Y) (S : List Number) : S.foldl maxR X ≈ S.foldl maxR Y := by
      induction S generalizing X Y with
      | nil => exact h
      | cons Z _ u => exact u _ _ (by simp only [realEq,valMax,realEq.mp h])
    exact Setoid.trans (ih (maxR A B)) (k _ _ (lemma_1_5_37 A B C) _)
theorem p068_l32 : maxR A B - minR A B ≈ maxR (maxR 0 (B-A)) (maxR (A-B) 0) := by
  simp only [realEq,valSub,valMax,valMin,valZero]; grind

lemma diameterCriterion (L : List Number) :
    (L.foldl maxR A - L.foldl minR A ≤ X) ↔ ∀ I ∈ A::L, ∀ J ∈ A::L, I-J ≤ X := by
  have hi (L : List Number) (A : Number) (z : ℝ) :
      val (L.foldl maxR A) ≤ z ↔ ∀ I ∈ A::L, val I ≤ z := by
    induction L generalizing A with
    | nil => simp
    | cons B L ih => rw [List.foldl_cons,ih]; simp [valMax,max_le_iff,and_assoc]
  have lo (L : List Number) (A : Number) (z : ℝ) :
      z ≤ val (L.foldl minR A) ↔ ∀ I ∈ A::L, z ≤ val I := by
    induction L generalizing A with
    | nil => simp
    | cons B L ih => rw [List.foldl_cons,ih]; simp [valMin,le_min_iff,and_assoc]
  simp only [realLe,valSub]
  rw [sub_le_iff_le_add,hi]
  exact forall_congr' fun I => forall_congr' fun _ => by
    have shift (z : ℝ) : val I ≤ val X + z ↔ val I - val X ≤ z := by
      constructor <;> intro h <;> linarith
    rw [shift,lo]
    exact forall_congr' fun J => forall_congr' fun _ => by
      constructor <;> intro h <;> linarith

def differences (L : List Number) := L.flatMap fun I => L.map fun J => I-J
theorem proposition_1_5_38 (L : List Number) :
    L.foldl maxR A - L.foldl minR A ≈ (differences (A::L)).foldl maxR (A-A) := by
  have upperBound (M : List Number) (B X : Number) :
      M.foldl maxR B ≤ X ↔ ∀ I ∈ B::M, I ≤ X := by
    induction M generalizing B with
    | nil => simp
    | cons C M ih => rw [List.foldl_cons,ih]; simp [realLe,max_le_iff,and_assoc]
  have sameBounds (X : Number) :
      L.foldl maxR A - L.foldl minR A ≤ X ↔ (differences (A::L)).foldl maxR (A-A) ≤ X := by
    rw [diameterCriterion,upperBound]
    constructor
    · intro p U u
      rcases List.mem_cons.mp u with rfl|u
      · exact p A (by simp) A (by simp)
      obtain ⟨I,i,t⟩ := List.mem_flatMap.mp u
      obtain ⟨J,j,rfl⟩ := List.mem_map.mp t
      exact p I i J j
    · intro p I i J j
      exact p _ (List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨I,i,List.mem_map.mpr ⟨J,j,rfl⟩⟩)))
  have refl (Z : Number) : Z ≤ Z := weakOf Z.valid.2
  exact corollary_1_2_27.mpr ⟨(sameBounds _).mpr (refl _),(sameBounds _).mp (refl _)⟩

def between := minR B C ≤ A ∧ A ≤ maxR B C
theorem proposition_1_5_40 (a : between A C D) (b : between B C D) : absR (B-A) ≤ absR (D-C) := by
  rw [realLe,realEq.mp (proposition_1_5_35 C D)]
  exact realLe.mp (corollary_1_5_27 _ _ _ _ b.1 b.2 a.1 a.2)
theorem proposition_1_5_41 (a : between A B C) (b : between B D E) (c : between C D E) : between A D E := by
  simp only [between,realLe,valMax,valMin] at *; grind
theorem proposition_1_5_42 (f : ℕ → Number) (n : ℕ) (h : ∀ i, i+2 ≤ n → between (f (i+2)) (f i) (f (i+1))) :
    between (f n) (f 0) (f 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [between,realLe]
    | 1 => simp [between,realLe]
    | i+2 =>
      exact proposition_1_5_41 _ _ _ _ _ (h i le_rfl)
        (ih i (by omega) (fun j k => h j (by omega))) (ih (i+1) (by omega) (fun j k => h j (by omega)))
theorem proposition_1_5_43 : between A B C ↔ (B ≤ C → B ≤ A ∧ A ≤ C) ∧ (C ≤ B → C ≤ A ∧ A ≤ B) := by
  simp only [between,realLe,valMin,valMax]; grind
theorem proposition_1_5_44 : between A B C ↔ absR (C-B) ≈ absR (C-A)+absR (A-B) := by
  simp only [between,realLe,realEq,valMin,valMax,valAdd,valSub,valAbs,abs_eq_max_neg]; grind
theorem corollary_1_5_45 (h : between A B C) : between (D*A) (D*B) (D*C) := by
  have t := realEq.mp ((proposition_1_5_44 A B C).mp h)
  simp only [valAdd,valAbs,valSub] at t
  rw [proposition_1_5_44,realEq]
  simp only [valAdd,valAbs,valSub,valMul,← mul_sub,abs_mul,t,mul_add]
theorem proposition_1_5_46 : ¬(¬X ≤ minR A B ∧ ¬maxR A B ≤ X ∧ ¬between X A B) :=
  fun h => h.2.2 ⟨fun a => h.1 (proposition_1_2_20 X.valid.2 (minR A B).valid.2 a),
    fun a => h.2.1 (proposition_1_2_20 (maxR A B).valid.2 X.valid.2 a)⟩
theorem remark_1_5_47 : ¬(¬(X ≤ minR A B ∨ maxR A B ≤ X) ∧ ¬between X A B) :=
  fun h => proposition_1_5_46 A B X ⟨fun k => h.1 (.inl k),fun k => h.1 (.inr k),h.2⟩

abbrev AboveMaximum := @proposition_1_5_19
abbrev BelowMaximum := @proposition_1_5_20
abbrev MinimumDual := @proposition_1_5_21
abbrev MinimumLaws := @proposition_1_5_22
abbrev ChooseRight := @proposition_1_5_23
abbrev ChooseLeft := @corollary_1_5_24
abbrev AbsoluteMaximum := @proposition_1_5_25
abbrev MagnitudeComparisons := @proposition_1_5_26
abbrev WeakLowerAbsolute := @p066_l12
abbrev IntervalDiameter := @corollary_1_5_27
abbrev SymmetricBounds := @corollary_1_5_28
abbrev AbsoluteZero := @corollary_1_5_29
abbrev AbsoluteSigns := @proposition_1_5_30
abbrev InteriorMagnitude := @corollary_1_5_31
abbrev TriangleInequality := @theorem_1_5_32
abbrev CannotRuleOut := @viable
abbrev NegativeTrichotomy := @lemma_1_5_34
abbrev StableCaseAnalysis := @p068_l14
abbrev ExtremaDifference := @proposition_1_5_35
abbrev WeakCaseAnalysis := @remark_1_5_36
abbrev TranslateMaximum := @lemma_1_5_37
abbrev TranslateFiniteMaximum := @p068_l30
abbrev FourDifferences := @p068_l32
abbrev FiniteDiameter := @proposition_1_5_38
abbrev Between := @between
abbrev BetweenDiameter := @proposition_1_5_40
abbrev BetweenTransitive := @proposition_1_5_41
abbrev SuccessiveTriples := @proposition_1_5_42
abbrev BetweenConditionals := @proposition_1_5_43
abbrev AdditiveDistance := @proposition_1_5_44
abbrev ScaleBetween := @corollary_1_5_45
abbrev ThreePositions := @proposition_1_5_46
abbrev SameSideOrBetween := @remark_1_5_47

abbrev WeakSignReduction := @p066_l12_obstruction

abbrev WeakLowerWithSign := @p066_l12_corrected

end Bridger.RealAnalysisConstructive.Chapter01
