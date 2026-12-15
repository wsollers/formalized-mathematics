import Bridger.RealAnalysisConstructive.Chapter01.DivideAverage

namespace Bridger.RealAnalysisConstructive.Chapter01

structure Number where
  boxes : Fam
  valid : good boxes

variable (A B C D : Number)
def same := compatible A.boxes B.boxes
instance : Setoid Number where
  r := same
  iseqv := ⟨fun X => X.valid.2,fun h => compatibleFlip h,fun {X Y Z} => corollary_1_3_8 Y.valid.1⟩
instance : LE Number := ⟨fun X Y => weak X.boxes Y.boxes⟩
instance : LT Number := ⟨fun X Y => strong X.boxes Y.boxes⟩
def embed (x : ℚ) : Number := ⟨ratFam x,remark_1_3_11 x⟩
instance : Zero Number := ⟨embed 0⟩
instance : One Number := ⟨embed 1⟩

theorem exercise_1_4_4_order {F G H K : Fam} (f : good F) (g : good G) (h : good H) (k : good K) :
    compatible F F ∧ (compatible F G ↔ compatible G F) ∧
    (compatible F G → compatible G H → compatible F H) ∧
    (compatible F G ↔ weak F G ∧ weak G F) ∧ (strong F G → weak F G) ∧
    (strong F G → strong G H → strong F H) ∧ (weak F G → strong G H → strong F H) ∧
    (weak G F → strong H G → strong H F) ∧ (weak F G → weak G H → weak F H) ∧
    (compatible F G → strong G H → compatible H K → strong F K) ∧
    (compatible F G → weak H G → compatible H K → weak K F) :=
  ⟨f.2,⟨compatibleFlip,compatibleFlip⟩,corollary_1_3_8 g.1,corollary_1_2_27,
    proposition_1_2_20 f.2 g.2,proposition_1_2_21 g.2,proposition_1_3_3 f.1,proposition_1_3_5 f.1,
    proposition_1_3_6 g.1,fun a b c => proposition_1_3_5 k.1 (weakOf c) (proposition_1_3_3 f.1 (weakOf a) b),
    fun a b c => proposition_1_3_6 h.1 (weakOf (compatibleFlip c))
      (proposition_1_3_6 g.1 b (weakOf (compatibleFlip a)))⟩
theorem proposition_1_4_3 : A ≈ A ∧ (A ≈ B ↔ B ≈ A) ∧ (A ≈ B → B ≈ C → A ≈ C) ∧
    (A ≈ B ↔ A ≤ B ∧ B ≤ A) ∧ (A < B → A ≤ B) ∧ (A < B → B < C → A < C) ∧
    (A ≤ B → B < C → A < C) ∧ (B ≤ A → C < B → C < A) ∧ (A ≤ B → B ≤ C → A ≤ C) ∧
    (A ≈ B → B < C → C ≈ D → A < D) ∧ (A ≈ B → C ≤ B → C ≈ D → D ≤ A) :=
  exercise_1_4_4_order A.valid B.valid C.valid D.valid
theorem p057_l05 : A ≈ B ↔ ¬B < A ∧ ¬A < B := corollary_1_2_27
def apart := A < 0 ∨ 0 < A
theorem p057_l33 : apart A ↔ invertibleFam A.boxes := by
  change strong A.boxes (ratFam 0) ∨ strong (ratFam 0) A.boxes ↔ _
  rw [(p052_l09 _ _).1,(p052_l09 _ _).2.1]
  constructor
  · rintro (⟨I,i,a⟩|⟨I,i,a⟩); exact ⟨I,i,.inr a⟩; exact ⟨I,i,.inl a⟩
  · rintro ⟨I,i,a|a⟩; exact .inr ⟨I,i,a⟩; exact .inl ⟨I,i,a⟩

def maximal : Number := ⟨saturate A.boxes,exercise_1_3_7_a A.valid⟩
theorem p058_l03 (x : ℚ) : embed x ≈ maximal (embed x) ∧
    ∀ I : Q, I ∈ (maximal (embed x)).boxes ↔ x ∈ I := by
  refine ⟨exercise_1_3_7_b _,?_⟩
  intro I
  change (∀ J ∈ ratFam x, meet I J) ↔ _
  simp [ratFam,proposition_1_2_2,pt,NonemptyInterval.pure,NonemptyInterval.mem_def,and_comm]
theorem p058_l13 (I : Q) :
    (I ∈ A.boxes → embed I.fst ≤ A ∧ A ≤ embed I.snd) ∧
    ((embed I.fst ≤ A ∧ A ≤ embed I.snd) ↔ I ∈ (maximal A).boxes) ∧
    (I ∈ (maximal A).boxes → good (insert I A.boxes) ∧ compatible A.boxes (insert I A.boxes)) ∧ A ≈ maximal A := by
  refine ⟨corollary_1_3_13 A.valid.2,proposition_1_3_12,?_,exercise_1_3_7_b _⟩
  intro i
  have s : insert I A.boxes ⊆ saturate A.boxes := Set.insert_subset i (satSubset A.valid.2)
  constructor
  · refine ⟨?_,fun _ x _ y => (maximal A).valid.2 _ (s x) _ (s y)⟩
    intro e h; obtain ⟨J,j,w⟩ := A.valid.1 e h; exact ⟨J,.inr j,w⟩
  · exact fun _ x _ y => exercise_1_3_7_b _ _ x _ (s y)

def sumR : Number := ⟨liftTwo plus A.boxes B.boxes,(proposition_1_3_21 A.valid B.valid).1⟩
def negR : Number := ⟨liftOne opp A.boxes,(proposition_1_3_21 A.valid A.valid).2.1⟩
def mulR : Number := ⟨liftTwo times A.boxes B.boxes,(proposition_1_3_21 A.valid B.valid).2.2.1⟩
def absR : Number := ⟨liftOne mag A.boxes,(proposition_1_3_21 A.valid A.valid).2.2.2.1⟩
def maxR : Number := ⟨liftTwo upper A.boxes B.boxes,(proposition_1_3_21 A.valid B.valid).2.2.2.2.1⟩
def minR : Number := ⟨liftTwo lower A.boxes B.boxes,(proposition_1_3_21 A.valid B.valid).2.2.2.2.2.1⟩
def invR (h : apart A) : Number :=
  ⟨inverseFam A.boxes,(proposition_1_3_21 A.valid A.valid).2.2.2.2.2.2 ((p057_l33 A).mp h)⟩
instance : Add Number := ⟨sumR⟩
instance : Neg Number := ⟨negR⟩
instance : Mul Number := ⟨mulR⟩
def subR := A + -B
instance : Sub Number := ⟨subR⟩
def divR (h : apart B) := A * invR B h

lemma sameRational {X : Number} {x : ℚ} : X ≈ embed x ↔ common X.boxes x := by
  change (∀ I ∈ X.boxes, ∀ J ∈ ratFam x, meet I J) ↔ _
  simp [ratFam,proposition_1_2_2,pt,NonemptyInterval.pure,common,NonemptyInterval.mem_def]

theorem p058_l27 : let X : Number := ⟨cubeFam,example_1_3_16.1⟩;
    X*X*X ≈ embed 2 ∧ ∀ r, ¬ X ≈ embed r :=
  ⟨sameRational.mpr exercise_1_3_10_d,fun r h => exercise_1_3_10_e.2 ⟨r,sameRational.mp h⟩⟩
theorem p058_l40 : good {I | 0 < I.fst ∧ encloses (· ^ 6) 19 I} :=
  exercise_1_4_3 (by decide) (by norm_num)
theorem p058_l44_counterexample : consistent {I | encloses (· ^ 6) 19 I} := by
  have cmp (X Y : Q) (a : encloses (· ^ 6) 19 X) (b : encloses (· ^ 6) 19 Y) : X.fst ≤ Y.snd := by
    have p : 0 ≤ Y.snd := by
      by_contra! k
      have u : Y.fst^6 = Y.snd^6 := by
        have v := pow_le_pow_left₀ (neg_nonneg.mpr k.le) (neg_le_neg Y.fst_le_snd) 6
        exact le_antisymm (b.1.trans b.2) (by simpa [Even.neg_pow (by decide : Even 6)] using v)
      have e : Y.fst^6 = 19 := le_antisymm b.1 (b.2.trans_eq u.symm)
      have z : Irrational (Y.fst : ℝ) := by
        refine irrational_nrt_of_notint_nrt 6 19 (by exact_mod_cast e) ?_ (by decide)
        rintro ⟨m,t⟩
        have hm : (m:ℤ)^6 = 19 := by
          have : (m:ℝ)^6 = 19 := by rw [← t]; exact_mod_cast e
          exact_mod_cast this
        have v : |m|^6 = 19 := by rw [← abs_pow,hm]; norm_num
        rcases le_or_gt |m| 1 with s|s
        · linarith [pow_le_pow_left₀ (abs_nonneg m) s 6]
        · linarith [pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (show 2 ≤ |m| by omega) 6]
      exact z ⟨Y.fst,rfl⟩
    exact le_of_not_gt fun k => (pow_lt_pow_left₀ k p (by decide : 6 ≠ 0)).not_ge (a.1.trans b.2)
  exact fun X x Y y => proposition_1_2_2.mpr ⟨cmp _ _ x y,cmp _ _ y x⟩
theorem p058_l44_corrected : ¬consistent {I | encloses (· ^ 6) 19 I ∨ (I.snd^6 ≤ 19 ∧ 19 ≤ I.fst^6)} := by
  intro h
  have a := cross (h seed (.inl (by norm_num [encloses,seed,box])) (opp seed) (.inr (by norm_num [opp,seed,box])))
  norm_num [seed,opp,box] at a

abbrev ConstructiveReal := @Number
abbrev RealEquality := @same
abbrev ElevenFamilyImplications := @exercise_1_4_4_order
abbrev RealOrderLaws := @proposition_1_4_3
abbrev Indistinguishable := @p057_l05
abbrev ApartZero := @apart
abbrev InversionCriterion := @p057_l33
abbrev TwoEmbeddings := @p058_l03
abbrev BracketExtension := @p058_l13
abbrev RealSum := @sumR
abbrev RealNegative := @negR
abbrev RealProduct := @mulR
abbrev RealMagnitude := @absR
abbrev RealMaximum := @maxR
abbrev RealMinimum := @minR
abbrev RealReciprocal := @invR
abbrev RealDifference := @subR
abbrev RealDivision := @divR
abbrev CubeRootEquation := @p058_l27
abbrev SixthRootNineteen := @p058_l40
abbrev EvenSignObstruction := @p058_l44_counterexample
abbrev BothRootOrientations := @p058_l44_corrected

end Bridger.RealAnalysisConstructive.Chapter01
