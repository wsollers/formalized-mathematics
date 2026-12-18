import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Dixon

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Chapter01 Chapter02 Chapter03
variable {U V : Set ℂ} {A B : List (ℤ × Track U)} {f : ℂ → ℂ} {p q : ℂ} {r : ℝ}

def definition_4_2_4 (A B : List (ℤ × Track U)) (V : Set ℂ) :=
  ∀ z ∉ V, Winding A z = Winding B z
abbrev Homologous {U} := @definition_4_2_4 U

theorem p098_l41 : Homologous A B V ↔ NullIn (difference A B) V := by
  simp only [Homologous,definition_4_2_4,NullIn,definition_4_2_1,windSub,sub_eq_zero]
abbrev NullDifferenceCriterion := @p098_l41

lemma appendCycle (a : Cycle A) (b : Cycle B) : Cycle (A ++ B) := by
  obtain ⟨C,e,j⟩ := a
  obtain ⟨D,g,k⟩ := b
  refine ⟨C ++ D,fun f c => ?_,fun w hw => (List.mem_append.mp hw).elim (j w) (k w)⟩
  rw [(p059_l03 _ _ 0 _).1,(p059_l03 C D 0 _).1,e f c,g f c]

lemma scaleCycle (n : ℤ) (a : Cycle A) : Cycle (scale n A) := by
  obtain ⟨C,e,j⟩ := a
  refine ⟨scale n C,fun f c => ?_,?_⟩
  · rw [(p059_l03 A [] n _).2,(p059_l03 C [] n _).2,e f c]
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact j v hv

lemma windScale (A : List (ℤ × Track U)) (n : ℤ) (z : ℂ) :
    Winding (scale n A) z = n * Winding A z := by
  simp only [Winding,definition_4_1_1,(p059_l03 A [] n _).2]; ring

lemma windAdd (A B : List (ℤ × Track U)) (z : ℂ) :
    Winding (A ++ B) z = Winding A z + Winding B z := by
  simp only [Winding,definition_4_1_1,(p059_l03 _ _ 0 _).1,mul_add]

theorem p112_l05 (a : Cycle A) (b : Cycle B) :
    Cycle (difference (A ++ B) (A ++ B)) ∧ NullIn (difference (A ++ B) (A ++ B)) U := by
  refine ⟨appendCycle (appendCycle a b) (scaleCycle _ (appendCycle a b)),?_⟩
  intro z _
  rw [windSub,sub_self]
abbrev OppositeTraversalsCancel := @p112_l05

lemma traceAdd (A B : List (ℤ × Track U)) : trace (A ++ B) = trace A ∪ trace B := by
  ext x; simp [trace,or_and_right,exists_or]

lemma traceScale (A : List (ℤ × Track U)) (n : ℤ) : trace (scale n A) = trace A := by
  ext x; simp [trace,scale]

lemma roundTrace (hr : 0 < r) (m : sphere p r ⊆ U) :
    trace (roundChain hr m) = sphere p r := by
  simp [trace,roundChain,circleTrack,Track.trace,(p056_l47 p hr).2.1]

theorem corollary_4_2_5 (o : IsOpen V) (d : Holomorphic f V) (a : Cycle A) (b : Cycle B)
    (m : trace A ⊆ V) (l : trace B ⊆ V) (k : Homologous A B V) : Along A f = Along B f := by
  have h := theorem_4_2_3 o d (appendCycle a (scaleCycle (-1) b))
    (by rw [traceAdd,traceScale]; exact union_subset m l) (p098_l41.mp k)
  exact sub_eq_zero.mp ((subtractAlong A B f).symm.trans h)
abbrev DeformHomologousCycles := @corollary_4_2_5

abbrev Punctured := ({0}ᶜ : Set ℂ)
def generator := roundChain one_pos unitInPuncture

lemma genIndex : Winding generator 0 = 1 :=
  (exercise_4_1_6 one_pos unitInPuncture).1 (mem_ball_self one_pos)

theorem exercise_4_2_3 {A : List (ℤ × Track Punctured)} (a : Cycle A) :
    ∃ n : ℤ, Homologous A (scale n generator) Punctured := by
  obtain ⟨n,e⟩ := proposition_4_1_2 (p := 0) a (fun k => traceSubset A k rfl)
  refine ⟨n,fun z hz => ?_⟩
  simp [Punctured] at hz
  rw [hz,windScale,genIndex,mul_one,e]
abbrev PuncturedPlaneGenerator := @exercise_4_2_3

def Cycles (U : Set ℂ) := {A : List (ℤ × Track U) // Cycle A}

theorem exercise_4_2_4_a (U : Set ℂ) :
    Equivalence (fun a b : Cycles U => Homologous a.val b.val U) :=
  ⟨fun _ _ _ => rfl,fun h z hz => (h z hz).symm,fun h k z hz => (h z hz).trans (k z hz)⟩
abbrev HomologyEquivalence := exercise_4_2_4_a

def profile (A : List (ℤ × Track U)) (z : ↥(Uᶜ)) := Winding A z

def H1 (U : Set ℂ) : AddSubgroup (↥(Uᶜ) → ℂ) where
  carrier := {x | ∃ A : List (ℤ × Track U), Cycle A ∧ profile A = x}
  zero_mem' := ⟨[],⟨[],fun _ _ => rfl,by simp⟩,by
    funext z; simp [profile,Winding,definition_4_1_1,p058_l113]⟩
  add_mem' := by
    rintro _ _ ⟨A,a,rfl⟩ ⟨B,b,rfl⟩
    exact ⟨A ++ B,appendCycle a b,funext fun z => windAdd A B _⟩
  neg_mem' := by
    rintro _ ⟨A,a,rfl⟩
    exact ⟨scale (-1) A,scaleCycle (-1) a,by funext z; simp [profile,windScale]⟩

def classOf (a : Cycle A) : H1 U := ⟨profile A,A,a,rfl⟩

theorem exercise_4_2_4_b (U : Set ℂ) :
    Function.Surjective (fun x : Cycles U => classOf x.property) ∧
    ∀ {A B : List (ℤ × Track U)} (a : Cycle A) (b : Cycle B),
      (classOf a = classOf b ↔ Homologous A B U) ∧
      classOf (appendCycle a b) = classOf a + classOf b := by
  constructor
  · rintro ⟨x,A,a,rfl⟩; exact ⟨⟨A,a⟩,rfl⟩
  · intro A B a b
    refine ⟨⟨fun e z hz => congrFun (congrArg Subtype.val e) ⟨z,hz⟩,
      fun k => Subtype.ext (funext fun z => k _ z.property)⟩,
      Subtype.ext (funext fun z => windAdd A B _)⟩
abbrev HomologyGroupByProfiles := exercise_4_2_4_b

def circles : ℤ →+ H1 Punctured where
  toFun n := classOf (scaleCycle n (roundCycle one_pos unitInPuncture))
  map_zero' := by apply Subtype.ext; funext; simp [classOf,profile,windScale]
  map_add' n k := by apply Subtype.ext; funext; simp [classOf,profile,windScale,add_mul]

def exercise_4_2_4_c : H1 Punctured ≃+ ℤ := by
  refine (AddEquiv.ofBijective circles ⟨?_,?_⟩).symm
  · intro i j e
    have t := congrFun (congrArg Subtype.val e) (⟨0,by simp [Punctured]⟩ : ↥(Puncturedᶜ))
    change Winding (scale i generator) 0 = Winding (scale j generator) 0 at t
    rw [windScale,windScale,genIndex,mul_one,mul_one] at t
    exact_mod_cast t
  · rintro ⟨x,A,a,rfl⟩
    obtain ⟨n,e⟩ := exercise_4_2_3 a
    exact ⟨n,Subtype.ext (funext fun z => (e _ z.property).symm)⟩
abbrev PuncturedFirstHomology := exercise_4_2_4_c

theorem exercise_4_2_6 (o : IsOpen U) (a : Cycle A) (k : NullIn A U)
    (x : p ∈ U \ trace A) (y : q ∈ U \ trace A)
    (i j : ℤ) (hi : Winding A p = i) (hj : Winding A q = j)
    (hr : 0 < r) (l : r < dist p q) (P : closedBall p r ⊆ U) (Q : closedBall q r ⊆ U)
    (d : Holomorphic f (U \ {p,q})) :
    Along A f = i * circleIntegral f p r + j * circleIntegral f q r := by
  have m := sphere_subset_closedBall.trans P
  have n := sphere_subset_closedBall.trans Q
  let C := roundChain hr m
  let D := roundChain hr n
  have e : Homologous A (scale i C ++ scale j D) (U \ {p,q}) := by
    intro z hz
    rw [windAdd,windScale,windScale]
    have X := exercise_4_1_6 (z := z) hr m
    have Y := exercise_4_1_6 (z := z) hr n
    by_cases h : z ∈ U
    · have b : z ∈ ({p,q} : Set ℂ) := by by_contra u; exact hz ⟨h,u⟩
      rcases b with rfl|b
      · simp [C,D,hi,X.1 (mem_ball_self hr),Y.2 (not_le.mpr l)]
      · have e : z = q := b
        subst z
        simp [C,D,hj,Y.1 (mem_ball_self hr),X.2 (not_le.mpr (by rwa [dist_comm]))]
    · simp [C,D,k z h,X.2 (fun t => h (P t)),Y.2 (fun t => h (Q t))]
  have T : trace A ⊆ U \ {p,q} := fun z hz => ⟨traceSubset _ hz,by
    simp [ne_of_mem_of_not_mem hz x.2,ne_of_mem_of_not_mem hz y.2]⟩
  have M : trace (scale i C ++ scale j D) ⊆ U \ {p,q} := by
    rw [traceAdd,traceScale,traceScale,show trace C = _ from roundTrace hr m,
      show trace D = _ from roundTrace hr n]
    intro z hz
    refine ⟨union_subset m n hz,?_⟩
    simp only [mem_union,mem_sphere] at hz
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl) <;> simp [dist_comm p q,hr.ne'] at hz <;> linarith [dist_comm p q]
  have t := corollary_4_2_5 (o.sdiff (Set.finite_insert p (finite_singleton q)).isClosed)
    d a (appendCycle (scaleCycle i (roundCycle hr m)) (scaleCycle j (roundCycle hr n))) T M e
  rw [t,(p059_l03 _ _ 0 _).1,(p059_l03 _ [] i _).2,(p059_l03 _ [] j _).2,
    roundAlong,roundAlong]
abbrev TwoPunctureFormula := @exercise_4_2_6

def definition_4_3_1 (U : Set ℂ) :=
  PlaneDomain U ∧ ∀ A : List (ℤ × Track U), Cycle A → NullIn A U
abbrev Simply := definition_4_3_1

theorem exercise_4_3_3 (o : PlaneDomain U) : Simply U ↔ Subsingleton (H1 U) := by
  constructor
  · intro s
    have e (x : H1 U) : x = 0 := by
      obtain ⟨⟨A,a⟩,rfl⟩ := (exercise_4_2_4_b U).1 x
      exact Subtype.ext (funext fun z => s.2 A a _ z.property)
    exact ⟨fun x y => (e x).trans (e y).symm⟩
  · intro h
    exact ⟨o,fun _ a z hz =>
      congrFun (congrArg Subtype.val (h.elim (classOf a) 0)) ⟨z,hz⟩⟩
abbrev TrivialHomologyCriterion := @exercise_4_3_3

theorem exercise_4_3_1_a (o : IsOpen U) (s : StarLike U) : Simply U := by
  refine ⟨⟨o,exercise_3_2_15 s⟩,fun _ a p n => ?_⟩
  rw [Winding,definition_4_1_1,theorem_3_2_13 o s ((p027_l15 o).mp (poleHolo n)) a,mul_zero]
abbrev StarIsSimplyConnected := @exercise_4_3_1_a

theorem exercise_4_3_1_b : ¬ Simply Punctured :=
  fun h => one_ne_zero (genIndex.symm.trans (h.2 _ (roundCycle one_pos unitInPuncture) 0
    (by simp [Punctured])))
abbrev PunctureObstruction := exercise_4_3_1_b

theorem theorem_4_3_2 (s : Simply U) (d : Holomorphic f U) (h : Cycle A) : Along A f = 0 :=
  theorem_4_2_3 s.1.1 d h (traceSubset A) (s.2 A h)
abbrev SimplyConnectedCauchy := @theorem_4_3_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
