import Bridger.RealAnalysisConstructive.Chapter01.Families

namespace Bridger.RealAnalysisConstructive.Chapter01
variable {F G H : Fam} {I J K : Q}

theorem p044_l03 (c d : ℚ) :
    (1.88 ≤ c → c ≤ 1.92 → 1.85 ≤ d → d ≤ 1.90 → |c-d| ≤ 0.07) ∧
    (∃ x : ℚ, x ∈ Set.Icc (1.88 : ℚ) 1.92 ∧ x ∈ Set.Icc (1.85 : ℚ) 1.90) ∧
    (1.894 ≤ c → c ≤ 1.913 → 1.889 ≤ d → d ≤ 1.891 → 0.003 ≤ c-d) :=
  ⟨by intros; rw [abs_le]; constructor <;> linarith,⟨1.89,by norm_num,by norm_num⟩,by intros; linarith⟩
def strong (F G : Fam) := ∃ I ∈ F, ∃ J ∈ G, sep I J
def weak (F G : Fam) := ¬ strong G F

lemma weak_iff : weak F G ↔ ∀ I ∈ F, ∀ J ∈ G, I.fst ≤ J.snd :=
  ⟨fun h I i J j => le_of_not_gt fun t => h ⟨J,j,I,i,t⟩,
   fun h ⟨J,j,I,i,t⟩ => (h _ i _ j).not_gt t⟩
lemma weakOf (a : compatible F G) : weak F G := weak_iff.mpr fun _ i _ j => cross (a _ i _ j)
lemma compatibleFlip (a : compatible F G) : compatible G F := fun _ i _ j => meet_flip (a _ j _ i)
lemma singleCons (A : Q) : consistent {A} := by
  simp only [consistent,Set.mem_singleton_iff,forall_eq]
  exact meetSelf _
lemma singleWeak : weak {I} {J} ↔ I.fst ≤ J.snd := by simp [weak_iff]
lemma singleStrong : strong {I} {J} ↔ sep I J := by simp [strong]

theorem proposition_1_2_20 (a : consistent F) (b : consistent G) (h : strong F G) : weak F G := by
  obtain ⟨I,i,J,j,t⟩ := h
  exact weak_iff.mpr fun X x Y y => (cross (a X x I i)).trans ((le_of_lt t).trans (cross (b J j Y y)))
theorem proposition_1_2_21 (b : consistent G) (h : strong F G) (k : strong G H) : strong F H := by
  obtain ⟨I,i,J,j,t⟩ := h; obtain ⟨X,x,Y,y,u⟩ := k
  exact ⟨I,i,Y,y,lt_trans (lt_of_lt_of_le t (cross (b _ j _ x))) u⟩
theorem exercise_1_2_22_a : strong {pt 0,pt 2} {pt 0,pt 2} :=
  ⟨pt 0,by simp,pt 2,by simp,by unfold sep; decide⟩
theorem p044_l25 : strong {pt 1} {pt 0,pt 2} ∧ strong {pt 0,pt 2} {pt 1} :=
  ⟨⟨pt 1,rfl,pt 2,by simp,by unfold sep; decide⟩,⟨pt 0,by simp,pt 1,rfl,by unfold sep; decide⟩⟩
theorem exercise_1_2_22_b : ∃ F G H, strong F G ∧ strong G H ∧ ¬strong F H :=
  ⟨_,_,_,p044_l25.1,p044_l25.2,weakOf (singleCons _)⟩
theorem example_1_2_24 : weak {box 1 5 (by norm_num),box (3/2) 2 (by norm_num)}
    {box 4 8 (by norm_num),box 2 3 (by norm_num)} := by norm_num [weak_iff,box]
def lowEnd (F : Fam) (x : ℚ) := ∃ I ∈ F, I.fst = x
def highEnd (F : Fam) (x : ℚ) := ∃ I ∈ F, I.snd = x
theorem proposition_1_2_26_1 : strong F G ↔ ∃ x y, highEnd F x ∧ lowEnd G y ∧ x < y := by
  constructor
  · rintro ⟨I,i,J,j,t⟩; exact ⟨_,_,⟨I,i,rfl⟩,⟨J,j,rfl⟩,t⟩
  · rintro ⟨_,_,⟨I,i,rfl⟩,⟨J,j,rfl⟩,t⟩; exact ⟨I,i,J,j,t⟩
theorem proposition_1_2_26_2 : weak F G ↔ ∀ x y, lowEnd F x → highEnd G y → x ≤ y := by
  rw [weak_iff]; constructor
  · rintro h _ _ ⟨I,i,rfl⟩ ⟨J,j,rfl⟩; exact h _ i _ j
  · exact fun h I i J j => h _ _ ⟨I,i,rfl⟩ ⟨J,j,rfl⟩
theorem corollary_1_2_27 : compatible F G ↔ weak F G ∧ weak G F :=
  ⟨fun h => ⟨weakOf h,weakOf (compatibleFlip h)⟩,fun h _ i _ j =>
    proposition_1_2_2.mpr ⟨weak_iff.mp h.1 _ i _ j,weak_iff.mp h.2 _ j _ i⟩⟩
theorem proposition_1_2_26_3 : compatible F G ↔ (∀ x y, lowEnd F x → highEnd G y → x ≤ y) ∧
    (∀ x y, lowEnd G x → highEnd F y → x ≤ y) := by rw [corollary_1_2_27,proposition_1_2_26_2,proposition_1_2_26_2]

abbrev wide := box 0 1 (by norm_num)
theorem exercise_1_2_28 : weak {pt 1} {wide} ∧ weak {wide} {pt 0} ∧ ¬weak {pt 1} {pt 0} := by
  simp only [singleWeak]; decide
theorem p046_l30 (a : sep I J) : ¬meet I J := fun h => (p040_l20.mp h).1 a
abbrev p047_l33 := @p040_l20
abbrev p046_l10 := @corollary_1_2_27

private abbrev a := box (-2) 5 (by norm_num)
private abbrev b := box (1/2) 2 (by norm_num)
private abbrev c := box 1 7 (by norm_num)
private abbrev d := box (1/4) 3 (by norm_num)
private abbrev P : Fam := {a,b}
private abbrev R : Fam := {c,d}
private def results (f : Q → Q → Q) := [(f a c).toProd,(f a d).toProd,(f b c).toProd,(f b d).toProd]
theorem exercise_1_2_1 :
    results plus = [(-1,12),(-7/4,8),(3/2,9),(3/4,5)] ∧
    results diff = [(-9,4),(-5,19/4),(-13/2,1),(-5/2,7/4)] ∧
    results times = [(-14,35),(-6,15),(1/2,14),(1/8,6)] ∧
    [(recip c (.inl (by decide +kernel))).toProd,(recip d (.inl (by decide +kernel))).toProd] = [(1/7,1),(1/3,4)] ∧
    [(mag a).toProd,(mag b).toProd] = [(0,5),(1/2,2)] ∧
    results upper = [(1,7),(1/4,5),(1,7),(1/2,3)] ∧
    consistent P ∧ consistent R ∧ consistent (liftTwo plus P R) ∧ consistent (liftTwo diff P R) ∧
    consistent (liftTwo times P R) ∧ consistent (inverseFam R) ∧ consistent (liftOne mag P) ∧
    consistent (liftTwo upper P R) := by
  have p : consistent P := common_cons (x := 1) (by norm_num [common,P,a,b,box])
  have r : consistent R := common_cons (x := 1) (by norm_num [common,R,c,d,box])
  obtain ⟨s,_,t,_,u,v,_⟩ := proposition_1_2_13 p r
  obtain ⟨_,o,_,k,_⟩ := proposition_1_2_13 r r
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,p,r,s,
    by rw [p042_l14]; exact (proposition_1_2_13 p o).1,t,k,u,v⟩
theorem exercise_1_2_2 (x : ℚ) : common {box (-2) (7/2) (by norm_num),box (-3/2) 3 (by norm_num),
    box (-4/3) (5/3) (by norm_num),box (-5/3) 2 (by norm_num)} x ↔ -4/3 ≤ x ∧ x ≤ 5/3 := by
  simp [common,box]; grind
theorem exercise_1_2_3 : let X := box (-1) 1 (by norm_num);
    consistent {X,wide,pt 0} ∧ X ≠ wide ∧ wide ≠ pt 0 ∧ X ≠ pt 0 ∧
    (∀ I ∈ ({X,wide,pt 0,pt (-1),pt 1} : Fam), I ≤ X) ∧ ¬consistent {pt (-1),pt 1} := by
  refine ⟨common_cons (x := 0) (by norm_num [common,wide,pt,box,NonemptyInterval.pure]),
    by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · simp only [Set.forall_mem_insert,Set.mem_singleton_iff, forall_eq]; decide +kernel
  · intro h
    exact (show ¬(1 : ℚ) ≤ -1 by norm_num) (cross (h (pt 1) (by simp) (pt (-1)) (by simp)))
theorem exercise_1_2_4 (h : ({box (-2) 0 (by norm_num),box 1 3 (by norm_num)} : Fam) ⊆ F) :
    ¬consistent F := fun k => (show ¬(1:ℚ) ≤ 0 by norm_num)
      (cross (k (box 1 3 (by norm_num)) (h (by simp)) (box (-2) 0 (by norm_num)) (h (by simp))))

def sparse : Fam := {I | ∃ n : ℕ, 0 < n ∧ I.fst = 1/(n:ℚ)^2 ∧ I.snd = 1/n}
theorem exercise_1_2_5 : ¬consistent sparse := fun h => (show ¬(1:ℚ) ≤ 1/2 by norm_num)
  (cross (h (pt 1) ⟨1,by decide +kernel,by norm_num [pt,NonemptyInterval.pure]⟩
    (box (1/4) (1/2) (by norm_num)) ⟨2,by decide +kernel,by norm_num [box]⟩))
def aroundOne : Fam := {I | ∃ n : ℕ, I.fst = (n:ℚ)/(n+1) ∧ I.snd = ((n:ℚ)+2)/(n+1)}
theorem exercise_1_2_6 : consistent aroundOne := by
  apply common_cons (x := 1); rintro I ⟨n,e,f⟩
  rw [NonemptyInterval.mem_def,e,f,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> linarith

def cubeFam : Fam := {I | I.fst^3 ≤ 2 ∧ 2 ≤ I.snd^3}
lemma cubeStrict : StrictMono (fun x : ℚ => x^3) := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
theorem exercise_1_2_7 : consistent cubeFam := fun _ i _ j => proposition_1_2_2.mpr
  ⟨cubeStrict.le_iff_le.mp (i.1.trans j.2),cubeStrict.le_iff_le.mp (j.1.trans i.2)⟩
theorem exercise_1_2_8 (I J : Q) : (sep I J ∨ sep J I ∨ meet I J) ∧ ¬(sep I J ∧ sep J I) ∧
    (meet I J → ¬sep I J ∧ ¬sep J I) := by
  have a := I.fst_le_snd; have b := J.fst_le_snd
  simp only [p040_l20,sep]; grind
theorem exercise_1_2_9 (h : meet I J) : smallest (fun A => ∀ x : ℚ, x ∈ I → x ∈ J → x ∈ A) (cut h) :=
  ⟨fun x a b => (cut_mem h x).mpr ⟨a,b⟩,fun {_} p => (proposition_1_1_6 _ _).1.mpr fun x a =>
    p x ((cut_mem h x).mp a).1 ((cut_mem h x).mp a).2⟩
abbrev exercise_1_2_10 := exercise_1_2_22_b
abbrev exercise_1_2_11 := @proposition_1_2_21
theorem exercise_1_2_12 : consistent {wide} ∧ consistent {pt 0} ∧ consistent {pt 1} ∧
    weak {wide} {pt 0} ∧ strong {pt 0} {pt 1} ∧ ¬strong {wide} {pt 1} :=
  ⟨singleCons _,singleCons _,singleCons _,exercise_1_2_28.2.1,singleStrong.mpr (by unfold sep; decide),
    singleWeak.mpr (by decide +kernel)⟩
abbrev exercise_1_2_13_a (f : consistent F) (g : consistent G) (h : consistent H) :=
  (proposition_1_2_18 f g h).1
abbrev exercise_1_2_13_b (f : consistent F) (g : consistent G) (h : consistent H) :=
  (proposition_1_2_18 f g h).2.1
abbrev exercise_1_2_13_c (f : consistent F) (g : consistent G) (h : consistent H) :=
  (proposition_1_2_18 f g h).2.2.1
abbrev exercise_1_2_13_d (f : consistent F) (g : consistent G) := (proposition_1_2_18 f g f).2.2.2
abbrev exercise_1_2_14 := exercise_1_2_28
def possible (I J : Q) := sep I J ∨ meet I J
theorem exercise_1_2_15_a : (possible I J ↔ I.fst ≤ J.snd) ∧
    (possible I J ↔ ∃ x ∈ I, ∃ y ∈ J, x ≤ y) := by
  have p : possible I J ↔ I.fst ≤ J.snd := by
    have a := I.fst_le_snd; have b := J.fst_le_snd
    rw [possible,proposition_1_2_2,sep]; grind
  exact ⟨p,p.trans ⟨fun h => ⟨_,left I,_,right J,h⟩,fun ⟨_,a,_,b,k⟩ => a.1.trans (k.trans b.2)⟩⟩
theorem exercise_1_2_15_b : (possible (pt 1) wide ∧ possible wide (pt 0) ∧ ¬possible (pt 1) (pt 0)) ∧
    (possible zeroI I → possible zeroI J → possible zeroI (times I J)) := by
  simp only [exercise_1_2_15_a.1]
  exact ⟨by decide +kernel,fun a b => (mul_nonneg a b).trans (prodMem (right I) (right J)).2⟩
theorem exercise_1_2_15_c : weak F G ↔ ∀ I ∈ F, ∀ J ∈ G, possible I J := by
  simp only [exercise_1_2_15_a.1,weak_iff]

abbrev MeasurementGap := @p044_l03
abbrev StrongFamilyOrder := @strong
abbrev WeakFamilyOrder := @weak
abbrev StrongAsymmetry := @proposition_1_2_20
abbrev StrongTransitive := @proposition_1_2_21
abbrev StrongSelf := @exercise_1_2_22_a
abbrev TwoDirections := @p044_l25
abbrev StrongNontransitive := @exercise_1_2_22_b
abbrev TwoWeakFamilies := @example_1_2_24
abbrev FamilyLowerBound := @lowEnd
abbrev FamilyUpperBound := @highEnd
abbrev StrongEndpointTest := @proposition_1_2_26_1
abbrev WeakEndpointTest := @proposition_1_2_26_2
abbrev MutualWeak := @corollary_1_2_27
abbrev CompatibleEndpointTest := @proposition_1_2_26_3
abbrev WeakNontransitive := @exercise_1_2_28
abbrev DisjointDiagram := @p046_l30
abbrev OverlapExcludesOrder := @p047_l33
abbrev ProofWritingExample := @p046_l10
abbrev CalculateFamilies := @exercise_1_2_1
abbrev FourfoldIntersection := @exercise_1_2_2
abbrev SubintervalFamilies := @exercise_1_2_3
abbrev NoRepair := @exercise_1_2_4
abbrev ReciprocalPowers := @exercise_1_2_5
abbrev AllContainOne := @exercise_1_2_6
abbrev CubicConsistency := @exercise_1_2_7
abbrev IntervalAlternatives := @exercise_1_2_8
abbrev LeastIntersection := @exercise_1_2_9
abbrev BrokenStrictChain := @exercise_1_2_10
abbrev ValidStrictChain := @exercise_1_2_11
abbrev MixedChainFailure := @exercise_1_2_12
abbrev BrokenWeakChain := @exercise_1_2_14
abbrev PossibleOrder := @possible
abbrev PossibleOrderCriteria := @exercise_1_2_15_a
abbrev PossibleOrderLaws := @exercise_1_2_15_b
abbrev PossibleOrderFamilies := @exercise_1_2_15_c

abbrev FamilyProductRegroup := @exercise_1_2_13_a
abbrev FamilyDistribution := @exercise_1_2_13_b
abbrev FamilySumRegroup := @exercise_1_2_13_c
abbrev FamilyProductMagnitude := @exercise_1_2_13_d

end Bridger.RealAnalysisConstructive.Chapter01
