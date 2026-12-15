import Bridger.RealAnalysisConstructive.Chapter00.Comparison
import Bridger.RealAnalysisConstructive.Chapter01.ArithmeticExercises

namespace Bridger.RealAnalysisConstructive.Chapter01

variable {A B X Y E : Number} {e : ℚ}

lemma chainR (h : A ≤ B) (k : B ≤ X) : A ≤ X := proposition_1_3_6 B.valid.1 h k
lemma weakenR (h : A < B) : A ≤ B := proposition_1_2_20 A.valid.2 B.valid.2 h
lemma strictR (a : A < B) (b : B < X) : A < X := proposition_1_2_21 B.valid.2 a b
lemma identR (A : Number) : A ≤ A := weakOf A.valid.2

theorem proposition_1_6_1 (A : Number) (p : 0 < e) :
    ∃ r s : ℚ, embed r < A ∧ A < embed s ∧ s-r < e := by
  obtain ⟨I,i,w⟩ := A.valid.1 (e/2) (half_pos p)
  unfold width at w
  exact ⟨I.fst-e/4,I.snd+e/4,fromLeft i (by linarith),fromRight i (by linarith),by linarith⟩
theorem proposition_1_6_2 (h : B < A) : ∃ r : ℚ, B < embed r ∧ embed r < A := by
  obtain ⟨I,i,J,j,s⟩ := h; unfold sep at s
  exact ⟨(I.snd+J.fst)/2,fromRight i (by linarith),fromLeft j (by linarith)⟩
theorem corollary_1_6_3 (p : 0 < A) : ∃ r : ℚ, 0 < r ∧ embed r < A := by
  obtain ⟨r,u,v⟩ := proposition_1_6_2 p
  exact ⟨r,embeddedLt.mp u,v⟩
theorem corollary_1_6_4 : A < B ∨ B < A ↔ ∃ r : ℚ, 0 < r ∧ embed r < absR (B-A) := by
  have t : 0 < absR (B-A) ↔ A < B ∨ B < A := by
    rw [(corollary_1_5_29 _).1]; simp [realLt,sub_pos,sub_neg]
  exact ⟨fun h => corollary_1_6_3 (t.mpr h),fun ⟨_,a,b⟩ => t.mp (strictR (embeddedLt.mpr a) b)⟩
theorem remark_1_6_5 : A < B ∨ B < A ↔ ∃ C : Number, 0 < C ∧ C < absR (B-A) := by
  rw [corollary_1_6_4]; constructor
  · rintro ⟨r,p,h⟩; exact ⟨embed r,embeddedLt.mpr p,h⟩
  · rintro ⟨C,p,h⟩; obtain ⟨r,u,v⟩ := corollary_1_6_3 p; exact ⟨r,u,strictR v h⟩
theorem corollary_1_6_6 : A ≈ B ↔ ∀ r : ℚ, 0 < r → absR (B-A) ≤ embed r := by
  constructor
  · intro h r p k
    exact (corollary_1_6_4.mpr ⟨r,p,k⟩).elim ((p057_l05 _ _).mp h).2 ((p057_l05 _ _).mp h).1
  · intro h
    have k (t : A < B ∨ B < A) : False := by
      obtain ⟨r,p,u⟩ := corollary_1_6_4.mp t; exact h r p u
    exact (p057_l05 _ _).mpr ⟨fun t => k (.inr t),fun t => k (.inl t)⟩

def clipped (A : Number) (J : Q) : Fam := {K | ∃ I ∈ A.boxes, ∃ h : meet I J, cut h = K}
theorem proposition_1_6_7 (J : Q) (a : embed J.fst ≤ A) (b : A ≤ embed J.snd) :
    good (clipped A J) ∧ compatible (clipped A J) A.boxes ∧ ∀ K ∈ clipped A J, K ≤ J := by
  have t : J ∈ saturate A.boxes := proposition_1_3_12.mp ⟨a,b⟩
  have s : clipped A J ⊆ saturate A.boxes := by
    rintro _ ⟨I,i,h,rfl⟩ K k
    have x := proposition_1_2_2.mp (A.valid.2 _ i _ k)
    have y := proposition_1_2_2.mp (t _ k)
    exact proposition_1_2_2.mpr ⟨max_le x.1 y.1,le_min x.2 y.2⟩
  refine ⟨⟨?_,fun _ k _ l => (maximal A).valid.2 _ (s k) _ (s l)⟩,fun _ k => s k,?_⟩
  · intro r p
    obtain ⟨I,i,u⟩ := A.valid.1 r p
    have h := meet_flip (t I i)
    exact ⟨_,⟨I,i,h,rfl⟩,(sub_le_sub (cutLeft h).2 (cutLeft h).1).trans_lt u⟩
  · rintro _ ⟨I,i,h,rfl⟩; exact cutRight h
theorem exercise_1_6_5 (h : ∀ r : ℚ, 0 < r → X ≤ Y + embed r) : X ≤ Y :=
  weak_iff.mpr fun I i J j => Chapter00.lemma_0_2_6 _ _ fun r p =>
    weak_iff.mp (h r p) I i (plus J (pt r)) ⟨J,j,pt r,rfl,rfl⟩
theorem lemma_1_6_8 : ((∀ E : Number, 0 < E → X ≤ Y+E) → X ≤ Y) ∧
    ((∀ r : ℚ, 0 < r → X ≤ Y+embed r) → X ≤ Y) :=
  ⟨fun h => exercise_1_6_5 fun r p => h _ (embeddedLt.mpr p),exercise_1_6_5⟩
theorem p073_l29 (r s : ℚ) (A B : Number) :
    (r < s ∨ r = s ∨ s < r) ∧ ¬(¬A < B ∧ ¬B < A ∧ ¬A ≈ B) :=
  ⟨lt_trichotomy r s,lemma_1_5_34 A B⟩
theorem proposition_1_6_9 (A B : Number) (p : 0 < e) :
    A < B ∨ B < A ∨ absR (A-B) < embed e := by
  obtain ⟨I,i,u⟩ := A.valid.1 (e/2) (half_pos p)
  obtain ⟨J,j,v⟩ := B.valid.1 (e/2) (half_pos p)
  rcases lt_or_ge I.snd J.fst with a|a
  · exact .inl ⟨I,i,J,j,a⟩
  rcases lt_or_ge J.snd I.fst with b|b
  · exact .inr (.inl ⟨J,j,I,i,b⟩)
  unfold width at u v
  have h : (I.snd:ℝ) - J.fst < e := by exact_mod_cast (show I.snd-J.fst < e by linarith)
  have k : (J.snd:ℝ) - I.fst < e := by exact_mod_cast (show J.snd-I.fst < e by linarith)
  right; right; rw [realLt,valEmbed,valAbs,valSub,abs_lt]
  constructor <;> linarith [(inside i).1,(inside i).2,(inside j).1,(inside j).2]
abbrev exercise_1_6_6 := @proposition_1_6_9
theorem lemma_1_6_10 (h : A < B) (X : Number) : A < X ∨ X < B := by
  obtain ⟨I,i,J,j,t⟩ := h; unfold sep at t
  obtain ⟨K,k,u⟩ := X.valid.1 _ (sub_pos.mpr t); unfold width at u
  rcases lt_or_ge I.snd K.fst with p|p
  · exact .inl ⟨I,i,K,k,p⟩
  · exact .inr ⟨K,k,J,j,show K.snd < J.fst by linarith⟩
theorem lemma_1_6_11 (a b : ℕ → Number) (n : ℕ) (X : Number) (_w : ∀ i ≤ n, a i < b i)
    (h : ∀ i < n, a (i+1) < b i) (l : a 0 ≤ X) (u : X ≤ b n) :
    ∃ k ≤ n, a k ≤ X ∧ X ≤ b k := by
  induction n generalizing a b with
  | zero => exact ⟨0,le_rfl,l,u⟩
  | succ n ih =>
    rcases lemma_1_6_10 (h 0 (by omega)) X with t|t
    · obtain ⟨k,q,s⟩ := ih (fun i => a (i+1)) (fun i => b (i+1))
        (fun i p => _w _ (by omega)) (fun i p => h _ (by omega)) (weakenR t) u
      exact ⟨k+1,by omega,s⟩
    · exact ⟨0,by omega,l,weakenR t⟩
theorem lemma_1_6_12 (f : ℕ → Number) (n : ℕ) (p : 0 < E)
    (_inc : ∀ i < n, f i < f (i+1)) (mesh : ∀ i < n, f (i+1)-f i < E)
    (l : f 0 ≤ X) (u : X ≤ f n) : ∃ k ≤ n, absR (X-f k) < E := by
  let D := embed (1/2)*E
  have d : 0 < val D := by
    have a : 0 < val E := by simpa using realLt.mp p
    simp only [D,valMul,valEmbed]; exact mul_pos (by norm_num) a
  have eq : val D + val D = val E := by simp [D]; ring
  obtain ⟨k,q,s,t⟩ := lemma_1_6_11 (fun i => f i-D) (fun i => f i+D) n X
    (fun i _ => by simp only [realLt,valSub,valAdd]; linarith)
    (fun i h => by have m := mesh i h; simp only [realLt,valSub,valAdd] at *; linarith)
    (by simp only [realLe,valSub] at *; linarith) (by simp only [realLe,valAdd] at *; linarith)
  refine ⟨k,q,?_⟩
  simp only [realLe,realLt,valAdd,valSub,valAbs,abs_lt] at *; constructor <;> linarith

theorem p074_l17 (f : ℕ → Number) (n : ℕ) (p : 0 < n)
    (inc : ∀ i < n, f i < f (i+1)) (mesh : ∀ i < n, f (i+1)-f i < E)
    (l : f 0 ≤ X) (u : X ≤ f n) : ∃ k ≤ n, absR (X-f k) < E :=
  lemma_1_6_12 f n (strictR ((exercise_1_5_5_a _ _).mp (inc 0 p)) (mesh 0 p)) inc mesh l u

lemma finiteSamples (F : ℕ → Number) (n : ℕ) (p : 0 < e) :
    ∃ r : ℕ → ℚ, ∀ i ≤ n, embed (r i) < F i ∧ F i < embed (r i+e) := by
  have pick (i : ℕ) : ∃ r, embed r < F i ∧ F i < embed (r+e) := by
    obtain ⟨r,s,u,v,k⟩ := proposition_1_6_1 (F i) p
    exact ⟨r,u,strictR v (embeddedLt.mpr (by linarith))⟩
  induction n with
  | zero =>
    obtain ⟨a,b⟩ := pick 0
    refine ⟨fun _ => a, fun i h => ?_⟩
    obtain rfl : i = 0 := by omega
    exact b
  | succ n ih =>
    obtain ⟨r,k⟩ := ih; obtain ⟨a,b⟩ := pick (n+1)
    refine ⟨fun i => if i = n+1 then a else r i,?_⟩
    intro i h; by_cases t : i = n+1
    · subst i; simpa using b
    · simpa [t] using k i (by omega)
theorem lemma_1_6_13 (F : ℕ → Number) (n : ℕ) (p : 0 < E) :
    ∃ k ≤ n, ∃ l ≤ n, ∀ j ≤ n, F k < F j+E ∧ F j-E < F l := by
  obtain ⟨e,a,b⟩ := corollary_1_6_3 p
  obtain ⟨r,t⟩ := finiteSamples F n a
  have h : (Finset.range (n+1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k,u,m⟩ := Finset.exists_min_image _ r h
  obtain ⟨l,v,M⟩ := Finset.exists_max_image _ r h
  simp only [Finset.mem_range,Nat.lt_succ_iff] at u v m M
  refine ⟨k,u,l,v,?_⟩
  intro j q
  have x : (r k:ℝ) ≤ r j := by exact_mod_cast m j q
  have y : (r j:ℝ) ≤ r l := by exact_mod_cast M j q
  have z := (t k u).2; have w := t j q; have c := (t l v).1
  simp only [realLt,valEmbed,Rat.cast_add,valAdd,valSub] at b z w c ⊢
  constructor <;> linarith [w.1,w.2]
abbrev exercise_1_6_7_a := @lemma_1_6_10
abbrev exercise_1_6_7_b := @lemma_1_6_12
abbrev exercise_1_6_7_c := @lemma_1_6_13
abbrev exercise_1_6_8 := @lemma_1_6_11
theorem exercise_1_6_1 (h : A ≤ B) (p : 0 < E) :
    ∃ r s : ℚ, r ≤ s ∧ embed r ≤ A ∧ B ≤ embed s ∧ embed (s-r) < (B-A)+E := by
  obtain ⟨e,a,b⟩ := corollary_1_6_3 p
  obtain ⟨I,i,u⟩ := A.valid.1 _ (half_pos a)
  obtain ⟨J,j,v⟩ := B.valid.1 _ (half_pos a)
  refine ⟨I.fst,J.snd,weak_iff.mp h _ i _ j,(memberBounds i).1,(memberBounds j).2,?_⟩
  have k : (I.snd:ℝ)-I.fst + (J.snd-J.fst:ℝ) < e := by
    unfold width at u v; exact_mod_cast (show I.snd-I.fst+(J.snd-J.fst) < e by linarith)
  simp only [realLt,valEmbed,valSub,valAdd,Rat.cast_sub] at b ⊢
  linarith [(inside i).2,(inside j).1]

def squareR (q : ℚ) (p : 0 < q) : Number := ⟨_,exercise_1_4_3 (n := 2) (by decide +kernel) p⟩
lemma sqBounds (I : Q) (h : 0 < I.fst) (k : encloses (· ^ 2) 2 I) :
    embed I.fst ≤ squareR 2 (by norm_num) ∧ squareR 2 (by norm_num) ≤ embed I.snd :=
  memberBounds (A := squareR 2 (by norm_num)) (I := I) ⟨h,k⟩
theorem exercise_1_6_2 : let I := halves (· ^ 2) 2 seed 6;
    (embed I.fst ≤ squareR 2 (by norm_num) ∧ squareR 2 (by norm_num) ≤ embed I.snd) ∧
    0 < width I ∧ width I < 1/50 ∧ I.toProd = (45/32,91/64) := by
  refine ⟨sqBounds _ (by decide +kernel) (by unfold encloses; decide +kernel),?_⟩; decide +kernel
theorem exercise_1_6_3 : let I := rootBox 2 2;
    (embed I.fst ≤ squareR 2 (by norm_num) ∧ squareR 2 (by norm_num) ≤ embed I.snd) ∧
    0 < width I ∧ width I < 1/50 ∧ I.toProd = (24/17,17/12) := by
  refine ⟨sqBounds _ (by decide +kernel) (by unfold encloses; decide +kernel),?_⟩; decide +kernel

abbrev StrictApproximation := @proposition_1_6_1
abbrev StrictSeparator := @proposition_1_6_2
abbrev PositiveRationalBelow := @corollary_1_6_3
abbrev SeparateByDistance := @corollary_1_6_4
abbrev SeparateByRealDistance := @remark_1_6_5
abbrev ZeroAtEveryScale := @corollary_1_6_6
abbrev ClippedPresentation := @proposition_1_6_7
abbrev RationalWiggleProof := @exercise_1_6_5
abbrev RealWiggle := @lemma_1_6_8
abbrev RationalAlternatives := @p073_l29
abbrev EpsilonTrichotomy := @proposition_1_6_9
abbrev TrichotomyProof := @exercise_1_6_6
abbrev LocatedAlternative := @lemma_1_6_10
abbrev CoverChain := @lemma_1_6_11
abbrev PartitionNet := @lemma_1_6_12
abbrev ApproximateExtrema := @lemma_1_6_13
abbrev LocatedProof := @exercise_1_6_7_a
abbrev MeshProof := @exercise_1_6_7_b
abbrev ExtremaProof := @exercise_1_6_7_c
abbrev ChainProof := @exercise_1_6_8
abbrev OuterPair := @exercise_1_6_1
abbrev BisectTwo := @exercise_1_6_2
abbrev AverageTwo := @exercise_1_6_3

abbrev PositiveMeshBound := @p074_l17

end Bridger.RealAnalysisConstructive.Chapter01
