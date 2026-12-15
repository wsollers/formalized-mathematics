import Bridger.RealAnalysisConstructive.Chapter01.Completeness

namespace Bridger.RealAnalysisConstructive.Chapter01

variable {S T : RFam} {X Y : Number}

def limiting (S : RFam) := fineR S ∧ consistentR S
def limit (S : RFam) (h : limiting S) := limR S h.1 h.2
def converges (S : RFam) (X : Number) := ∃ h : limiting S, X ≈ limit S h
theorem p081_l04 : converges S X ↔ fineR S ∧ allR S X := by
  constructor
  · rintro ⟨h,t⟩; refine ⟨h.1,?_⟩
    intro I i; obtain ⟨u,v⟩ := (theorem_1_7_10 h.1 h.2).1 I i
    exact ⟨chainR u (weakOf (compatibleFlip t)),chainR (weakOf t) v⟩
  · rintro ⟨f,t⟩
    exact ⟨⟨f,commonCons t⟩,(theorem_1_7_10 f (commonCons t)).2 X t⟩
lemma limitMem (s : limiting S) : allR S (limit S s) := (theorem_1_7_10 s.1 s.2).1
def endR (S : RFam) (proj : RBox → Number) (X : Number) := ∃ I ∈ S, X ≈ proj I
theorem p081_l12 : weakR S T ↔ ∀ X Y, endR S RBox.lo X → endR T RBox.hi Y → X ≤ Y := by
  rw [weakEndpoints]; constructor
  · rintro h X Y ⟨I,i,a⟩ ⟨J,j,b⟩
    exact chainR (weakOf a) (chainR (h _ i _ j) (weakOf (compatibleFlip b)))
  · exact fun h I i J j => h _ _ ⟨I,i,Setoid.refl _⟩ ⟨J,j,Setoid.refl _⟩
theorem proposition_1_8_4 (s : limiting S) (a : endR S RBox.lo X) (b : endR S RBox.hi Y) :
    X ≤ limit S s ∧ limit S s ≤ Y := by
  obtain ⟨I,i,u⟩ := a; obtain ⟨J,j,v⟩ := b
  exact ⟨chainR (weakOf u) (limitMem s _ i).1,chainR (limitMem s _ j).2 (weakOf (compatibleFlip v))⟩
theorem proposition_1_8_5 (s : limiting S) (t : limiting T) :
    (weakR S T ↔ limit S s ≤ limit T t) ∧ (strongR S T ↔ limit S s < limit T t) := by
  have k {U V : RFam} (u : limiting U) (v : limiting V) :
      strongR U V ↔ limit U u < limit V v := by
    constructor
    · rintro ⟨I,i,J,j,p⟩
      exact proposition_1_3_5 (limit V v).valid.1 (limitMem v _ j).1
        (proposition_1_3_3 (limit U u).valid.1 (limitMem u _ i).2 p)
    · intro h
      let D := embed (1/2)*(limit V v-limit U u)
      have e : val D = (val (limit V v)-val (limit U u))/2 := by simp [D]; ring
      have d : 0 < D := by rw [realLt,valZero,e]; exact half_pos (sub_pos.mpr (realLt.mp h))
      obtain ⟨I,i,a⟩ := u.1 _ d; obtain ⟨J,j,b⟩ := v.1 _ d
      have m := memVal.mp (limitMem u _ i); have n := memVal.mp (limitMem v _ j)
      refine ⟨I,i,J,j,?_⟩
      simp only [sepR,realLt,lengthR,valSub] at a b ⊢; linarith [m.1,n.2]
  exact ⟨not_congr (k t s),k s t⟩
theorem p081_l25 (s : limiting S) (t : limiting T) (h : weakR S T) {E : Number} (p : 0 < E) :
    limit S s < limit T t + E := by
  have d : 0 < embed (1/2)*E := by
    have e : 0 < val E := by simpa using realLt.mp p
    rw [realLt,valZero,valMul,valEmbed]; exact mul_pos (by norm_num) e
  obtain ⟨I,i,a⟩ := s.1 _ d; obtain ⟨J,j,b⟩ := t.1 _ d
  have m := realLe.mp (limitMem s I i).2; have n := realLe.mp (limitMem t J j).1
  have x := realLe.mp (weakEndpoints.mp h _ i _ j)
  norm_num [realLt,lengthR] at a b ⊢; linarith
theorem corollary_1_8_6 (s : limiting S) (t : limiting T) (h : ∀ I ∈ S, ∀ J ∈ T, meetsR I J) :
    limit S s ≈ limit T t :=
  corollary_1_2_27.mpr ⟨(proposition_1_8_5 s t).1.mp (weakEndpoints.mpr fun _ i _ j =>
    (proposition_1_7_2.mp (h _ i _ j)).1),(proposition_1_8_5 t s).1.mp (weakEndpoints.mpr fun _ j _ i =>
    (proposition_1_7_2.mp (h _ i _ j)).2)⟩
theorem lemma_1_8_7_rat {F G : Fam} (f : good F) (g : good G)
    (h : ∀ e : ℚ, 0 < e → ∃ I ∈ F, ∃ J ∈ G, width I < e ∧ width J < e ∧ I.fst ≤ J.snd) :
    weak F G := by
  rintro ⟨U,u,V,v,k⟩; unfold sep at k
  obtain ⟨I,i,J,j,a,b,c⟩ := h _ (half_pos (sub_pos.mpr k))
  unfold width at a b; linarith [cross (f.2 V v I i),cross (g.2 J j U u)]
def exhausts (S T : RFam) := ∀ e : ℚ, 0 < e →
  ∃ I ∈ S, ∃ J ∈ T, lengthR I < embed e ∧ lengthR J < embed e ∧ I.lo ≤ J.hi
theorem lemma_1_8_7 (s : limiting S) (t : limiting T) (h : exhausts S T) : weakR S T := by
  rintro ⟨U,u,V,v,k⟩
  obtain ⟨e,p,q⟩ := corollary_1_6_3 ((exercise_1_5_5_a _ _).mp (show U.hi < V.lo from k))
  obtain ⟨I,i,J,j,a,b,c⟩ := h _ (half_pos p)
  have x := (proposition_1_7_2.mp (s.2 V v I i)).1
  have y := (proposition_1_7_2.mp (t.2 J j U u)).1
  norm_num [realLt,realLe,lengthR] at a b c q x y; linarith
theorem corollary_1_8_8 (s : limiting S) (t : limiting T) (h : exhausts S T) :
    ¬limit T t < limit S s := (proposition_1_8_5 s t).1.mp (lemma_1_8_7 s t h)

def measured (X : Number) : RFam := liftQ '' X.boxes
theorem proposition_1_8_10 (X : Number) : converges (measured X) X := by
  refine p081_l04.mpr ⟨remark_1_7_6.mpr ?_,?_⟩
  · intro e p; obtain ⟨I,i,u⟩ := X.valid.1 e p
    refine ⟨liftQ I,⟨I,i,rfl⟩,?_⟩
    rw [realLt,lengthR,valSub]; simp only [liftQ,valEmbed]; unfold width at u; exact_mod_cast u
  · rintro _ ⟨I,i,rfl⟩; exact memberBounds i
abbrev exercise_1_7_5 := proposition_1_8_10
theorem exercise_1_7_6 (X : Number) : ∃ S, converges S X := ⟨_,proposition_1_8_10 X⟩
theorem p060_l73 {q : ℚ} (h : 0 < q) :
    converges (liftQ '' Set.range (rootBox q)) (squareR q h) := by
  let X : Number := ⟨_,exercise_1_3_11 h⟩
  refine p081_l04.mpr ⟨(p081_l04.mp (proposition_1_8_10 X)).1,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  apply memberBounds (A := squareR q h) (I := rootBox q n)
  obtain ⟨p,k⟩ := lowerFacts h n
  change 0 < (rootBox q n).fst ∧ (rootBox q n).fst^2 ≤ q ∧ q ≤ (rootBox q n).snd^2
  rw [(rootEnds h n).1,(rootEnds h n).2]
  exact ⟨p,k,p056_l28 h p k⟩
theorem exercise_1_7_7 (X : Number) (I : Q) : (I ∈ X.boxes → X ∈ liftQ I) ∧
    (X ∈ liftQ I ↔ I ∈ (maximal X).boxes) ∧
    ∃ U : Q, (0:Number) ∈ liftQ U ∧ U ∉ (0:Number).boxes := by
  refine ⟨fun i => memberBounds i,(p058_l13 X I).2.1,box 0 1 (by norm_num),?_,?_⟩
  · simp [memR,liftQ,box,realLe]
  · intro k; have t : box 0 1 (by norm_num) = pt 0 := k
    have e := congrArg NonemptyInterval.snd t
    norm_num [box,pt,NonemptyInterval.pure] at e
abbrev exercise_1_8_1 := @proposition_1_8_4
abbrev exercise_1_8_2 := @corollary_1_8_6
theorem exercise_1_8_3 (s : limiting S) (t : limiting T) :
    strongR S T ↔ limit S s < limit T t := (proposition_1_8_5 s t).2

abbrev LimitingFamily := @limiting
abbrev Converges := @converges
abbrev LimitBracket := @p081_l04
abbrev RealBounds := @endR
abbrev FamilyBoundOrder := @p081_l12
abbrev LimitBounds := @proposition_1_8_4
abbrev CompareLimits := @proposition_1_8_5
abbrev HalfBudgetComparison := @p081_l25
abbrev CompatibleLimits := @corollary_1_8_6
abbrev ExhaustRational := @lemma_1_8_7_rat
abbrev ExhaustReal := @lemma_1_8_7
abbrev Exhaustion := @corollary_1_8_8
abbrev RealLift := @measured
abbrev OwnMeasurements := @proposition_1_8_10
abbrev LimitOfLifted := @exercise_1_7_5
abbrev EveryRealLimit := @exercise_1_7_6
abbrev BracketConverse := @exercise_1_7_7
abbrev AnyTwoBounds := @exercise_1_8_1
abbrev CompatibilityEquality := @exercise_1_8_2
abbrev StrictComparison := @exercise_1_8_3

abbrev DivideAverageLimit := @p060_l73

end Bridger.RealAnalysisConstructive.Chapter01
