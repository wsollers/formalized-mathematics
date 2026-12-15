import Bridger.RealAnalysisConstructive.Chapter01.IntervalExercises
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.ModEq

namespace Bridger.RealAnalysisConstructive.Chapter01
variable {I J K : Q}

theorem proposition_1_2_2 : meet I J ↔ I.fst ≤ J.snd ∧ J.fst ≤ I.snd := by
  constructor
  · rintro ⟨x,a,b⟩; exact ⟨a.1.trans b.2,b.1.trans a.2⟩
  · rintro ⟨a,b⟩
    exact ⟨max I.fst J.fst,⟨le_max_left _ _,max_le I.fst_le_snd b⟩,
      ⟨le_max_right _ _,max_le a J.fst_le_snd⟩⟩

lemma meet_flip (h : meet I J) : meet J I := proposition_1_2_2.mpr (proposition_1_2_2.mp h).symm
lemma cross (h : meet I J) : I.fst ≤ J.snd := (proposition_1_2_2.mp h).1
lemma meetSelf (A : Q) : meet A A := ⟨_,left A,left A⟩

def cut (h : meet I J) := box (max I.fst J.fst) (min I.snd J.snd)
  (le_min (max_le I.fst_le_snd (cross (meet_flip h))) (max_le (cross h) J.fst_le_snd))

lemma cut_mem (h : meet I J) (x : ℚ) : x ∈ cut h ↔ x ∈ I ∧ x ∈ J := by
  simp only [NonemptyInterval.mem_def,cut,box,max_le_iff,le_min_iff]; tauto

theorem p039_l32 (h : meet I J) (a : I ≤ J) : cut h = I := by
  simp [p029_l31,cut,box,max_eq_left a.1,min_eq_left a.2]
theorem p040_l03 (h : meet I J) (a : J.fst < I.fst) (b : I.snd > J.snd) :
    (cut h).toProd = (I.fst,J.snd) := by simp [cut,box,max_eq_left a.le,min_eq_right b.le]
theorem p040_l10 (h : meet I J) (a : I.snd = J.fst) : cut h = pt I.snd := by
  have b := I.fst_le_snd; have c := J.fst_le_snd
  simp only [p029_l31,cut,box,pt,NonemptyInterval.pure]; grind
theorem p040_l20 : meet I J ↔ ¬sep I J ∧ ¬sep J I := by simp [proposition_1_2_2,sep,and_comm]

abbrev Fam := Set Q
def compatible (F G : Fam) := ∀ I ∈ F, ∀ J ∈ G, meet I J
def consistent (F : Fam) := ∀ I ∈ F, ∀ J ∈ F, meet I J
variable {F G H U V : Fam}

theorem proposition_1_2_4 (S : Finset Q) (h : S.Nonempty) (a : consistent ↑S) :
    ∃ I ∈ S, ∃ J ∈ S, (∀ K ∈ S, K.fst ≤ I.fst ∧ J.snd ≤ K.snd) ∧ I.fst ≤ J.snd ∧
      ∀ x : ℚ, (I.fst ≤ x ∧ x ≤ J.snd) ↔ ∀ K ∈ S, x ∈ K := by
  obtain ⟨I,i,u⟩ := S.exists_max_image (·.fst) h
  obtain ⟨J,j,v⟩ := S.exists_min_image (·.snd) h
  exact ⟨I,i,J,j,fun K k => ⟨u K k,v K k⟩,cross (a I i J j),fun x =>
    ⟨fun p K k => ⟨(u K k).trans p.1,p.2.trans (v K k)⟩,fun p => ⟨(p I i).1,(p J j).2⟩⟩⟩
def intersectionOf (S : Finset Q) (A : Q) := ∀ x : ℚ, x ∈ A ↔ ∀ K ∈ S, x ∈ K
theorem remark_1_2_6 (S : Finset Q) (i : I ∈ S) (j : J ∈ S)
    (e : ∀ K ∈ S, K.fst ≤ I.fst ∧ J.snd ≤ K.snd) (h : meet I J) : intersectionOf S (cut h) :=
  fun x => (cut_mem h x).trans ⟨fun a K k => ⟨(e K k).1.trans a.1.1,a.2.2.trans (e K k).2⟩,
    fun a => ⟨a I i,a J j⟩⟩

theorem p040_l34 (a : sep I J ∨ sep J I) (x : ℚ) : ¬(x ∈ I ∧ x ∈ J) :=
  fun h => a.elim (p040_l20.mp (show meet I J from ⟨x,h⟩)).1 (p040_l20.mp (show meet I J from ⟨x,h⟩)).2
theorem example_1_2_7 : ¬meet (box (-16) (-14) (by norm_num)) (box (-12) (-8) (by norm_num)) := by
  rw [proposition_1_2_2]; decide

def common (F : Fam) (x : ℚ) := ∀ I ∈ F, x ∈ I
lemma common_cons {x : ℚ} (h : common F x) : consistent F := fun _ i _ j => ⟨x,h _ i,h _ j⟩
theorem p041_l14 :
    ¬consistent {box (-16) (-14) (by norm_num), box (-12) (-8) (by norm_num)} ∧
    (let S : Fam := {box (-1) 4 (by norm_num),box 1 7 (by norm_num),box (3/2) 3 (by norm_num)}
     common S 2 ∧ common S (5/2) ∧ common S 3) := by
  refine ⟨fun h => example_1_2_7 (h (box (-16) (-14) (by norm_num)) (by simp)
    (box (-12) (-8) (by norm_num)) (by simp)),?_⟩
  norm_num [common,box]

theorem proposition_1_2_9 (h : F.Finite) (a : consistent F) : ∃ x, common F x := by
  classical
  by_cases b : F.Nonempty
  · obtain ⟨I,i,J,j,e,k,r⟩ := proposition_1_2_4 h.toFinset (by simpa using b) (by simpa using a)
    exact ⟨I.fst,fun K t => (r _).mp ⟨le_rfl,k⟩ K (by simpa using t)⟩
  · exact ⟨0,fun K t => (b ⟨K,t⟩).elim⟩

theorem p041_l28 (x : ℚ) (a : x ∈ I) (b : x ∈ J) :
    x ∈ cut (show meet I J from ⟨x,a,b⟩) ∧ I.fst ≤ x ∧ x ≤ J.snd :=
  ⟨(cut_mem _ _).mpr ⟨a,b⟩,a.1,b.2⟩

def closureQ (F : Fam) : Fam := {A | ∃ S : Finset Q, S.Nonempty ∧ ↑S ⊆ F ∧ intersectionOf S A}
theorem proposition_1_2_10 (a : consistent F) : consistent (closureQ F) ∧ F ⊆ closureQ F := by
  classical
  constructor
  · rintro I ⟨S,_,s,h⟩ J ⟨T,_,t,k⟩
    have u : (↑(S ∪ T) : Fam) ⊆ F := by rw [Finset.coe_union]; exact Set.union_subset s t
    obtain ⟨x,p⟩ := proposition_1_2_9 (S ∪ T).finite_toSet (fun _ i _ j => a _ (u i) _ (u j))
    exact ⟨x,(h x).mpr (fun _ i => p _ (Finset.mem_union_left _ i)),
      (k x).mpr (fun _ i => p _ (Finset.mem_union_right _ i))⟩
  · intro I i; exact ⟨{I},by simp,by simpa,by simp [intersectionOf]⟩

def liftTwo (f : Q → Q → Q) (F G : Fam) : Fam := {K | ∃ I ∈ F, ∃ J ∈ G, f I J = K}
def liftOne (f : Q → Q) (F : Fam) : Fam := f '' F
def invertibleFam (F : Fam) := ∃ I ∈ F, away I
def inverseFam (F : Fam) : Fam := {K | ∃ I ∈ F, ∃ h : away I, recip I h = K}
theorem p042_l14 (F G : Fam) : liftTwo diff F G = liftTwo plus F (liftOne opp G) := by
  ext K; constructor
  · rintro ⟨I,i,J,j,rfl⟩; exact ⟨I,i,_,⟨J,j,rfl⟩,rfl⟩
  · rintro ⟨I,i,_,⟨J,j,rfl⟩,rfl⟩; exact ⟨I,i,J,j,rfl⟩

lemma liftCompatible {f : Q → Q → Q} {g : ℚ → ℚ → ℚ} (h : ∀ I J, covers g I J (f I J))
    (a : compatible F U) (b : compatible G V) : compatible (liftTwo f F G) (liftTwo f U V) := by
  rintro _ ⟨I,i,J,j,rfl⟩ _ ⟨K,k,L,l,rfl⟩
  obtain ⟨x,p,q⟩ := a I i K k
  obtain ⟨y,r,s⟩ := b J j L l
  exact ⟨_,h _ _ x p y r,h _ _ x q y s⟩

theorem proposition_1_2_17 (a : compatible F U) (b : compatible G V) :
    compatible (liftTwo plus F G) (liftTwo plus U V) ∧ compatible (liftOne opp F) (liftOne opp U) ∧
    compatible (liftTwo times F G) (liftTwo times U V) ∧ compatible (inverseFam F) (inverseFam U) ∧
    compatible (liftOne mag F) (liftOne mag U) ∧ compatible (liftTwo upper F G) (liftTwo upper U V) ∧
    compatible (liftTwo lower F G) (liftTwo lower U V) := by
  refine ⟨liftCompatible (g := (· + ·)) (fun X Y => (proposition_1_1_17_1 X Y).1) a b, ?_,
    liftCompatible (g := (· * ·)) (fun X Y => (proposition_1_1_17_3 X Y).1) a b,?_,?_,
    liftCompatible (g := max) (fun X Y => (proposition_1_1_33 X Y).1.1) a b,
    liftCompatible (g := min) (fun X Y => (proposition_1_1_33 X Y).2.1) a b⟩
  · rintro _ ⟨I,i,rfl⟩ _ ⟨J,j,rfl⟩
    obtain ⟨x,p,q⟩ := a I i J j; exact ⟨_,oppMem p,oppMem q⟩
  · rintro _ ⟨I,i,u,rfl⟩ _ ⟨J,j,v,rfl⟩
    obtain ⟨x,p,q⟩ := a I i J j
    exact ⟨_,(proposition_1_1_21 I u).1 x p,(proposition_1_1_21 J v).1 x q⟩
  · rintro _ ⟨I,i,rfl⟩ _ ⟨J,j,rfl⟩
    obtain ⟨x,p,q⟩ := a I i J j
    exact ⟨_,(proposition_1_1_29 I).1 x p,(proposition_1_1_29 J).1 x q⟩

theorem proposition_1_2_13 (a : consistent F) (b : consistent G) :
    consistent (liftTwo plus F G) ∧ consistent (liftOne opp F) ∧ consistent (liftTwo times F G) ∧
    consistent (inverseFam F) ∧ consistent (liftOne mag F) ∧ consistent (liftTwo upper F G) ∧
    consistent (liftTwo lower F G) := proposition_1_2_17 (F := F) (U := F) (G := G) (V := G) a b

theorem example_1_2_15 :
    ¬consistent {box 1 3 (by norm_num),box 4 9 (by norm_num)} ∧
    common {box 1.2 1.7 (by norm_num),box 1.3 1.5 (by norm_num),box 1.4 1.5 (by norm_num),
      box 1.25 1.5 (by norm_num),box 1.4 1.45 (by norm_num)} 1.414 := by
  constructor
  · intro h
    have t := cross (h (box 4 9 (by norm_num)) (by simp) (box 1 3 (by norm_num)) (by simp))
    norm_num [box] at t
  · norm_num [common,box]
theorem p043_l03 : consistent F ↔ compatible F F := Iff.rfl
theorem proposition_1_2_16 (a : consistent F) (b : consistent G) : compatible F G ↔ consistent (F ∪ G) := by
  constructor
  · rintro h I (i|i) J (j|j)
    · exact a _ i _ j
    · exact h _ i _ j
    · exact meet_flip (h _ j _ i)
    · exact b _ i _ j
  · exact fun h I i J j => h I (.inl i) J (.inr j)
theorem p043_l10 {a b c d k : ℤ} (h : a ≡ b [ZMOD k]) (u : c ≡ d [ZMOD k]) :
    a+c ≡ b+d [ZMOD k] ∧ a-c ≡ b-d [ZMOD k] ∧ a*c ≡ b*d [ZMOD k] := ⟨h.add u,h.sub u,h.mul u⟩

lemma commonThree (h : consistent F) (i : I ∈ F) (j : J ∈ F) (k : K ∈ F) :
    ∃ x : ℚ, x ∈ I ∧ x ∈ J ∧ x ∈ K := by
  have a := h _ i _ j
  have b := proposition_1_2_2.mp (h _ i _ k)
  have c := proposition_1_2_2.mp (h _ j _ k)
  obtain ⟨x,p,q⟩ := (proposition_1_2_2 (I := cut a) (J := K)).mpr
    ⟨max_le b.1 c.1,le_min b.2 c.2⟩
  exact ⟨x,((cut_mem a x).mp p).1,((cut_mem a x).mp p).2,q⟩

theorem proposition_1_2_18 (a : consistent F) (b : consistent G) (c : consistent H) :
    compatible (liftTwo times F (liftTwo times G H)) (liftTwo times (liftTwo times F G) H) ∧
    compatible (liftTwo times F (liftTwo plus G H)) (liftTwo plus (liftTwo times F G) (liftTwo times F H)) ∧
    compatible (liftTwo plus F (liftTwo plus G H)) (liftTwo plus (liftTwo plus F G) H) ∧
    compatible (liftOne mag (liftTwo times F G)) (liftTwo times (liftOne mag F) (liftOne mag G)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨I,i,_,⟨J,j,K,k,rfl⟩,rfl⟩ _ ⟨_,⟨X,u,Y,v,rfl⟩,Z,w,rfl⟩
    obtain ⟨x,p,q⟩ := a _ i _ u; obtain ⟨y,r,s⟩ := b _ j _ v; obtain ⟨z,t,l⟩ := c _ k _ w
    exact ⟨_,prodMem p (prodMem r t),by rw [← mul_assoc]; exact prodMem (prodMem q s) l⟩
  · rintro _ ⟨I,i,_,⟨J,j,K,k,rfl⟩,rfl⟩ _ ⟨_,⟨X,u,Y,v,rfl⟩,_,⟨X',u',Z,w,rfl⟩,rfl⟩
    obtain ⟨x,p,q,q'⟩ := commonThree a i u u'
    obtain ⟨y,r,s⟩ := b _ j _ v; obtain ⟨z,t,l⟩ := c _ k _ w
    exact ⟨_,prodMem p (sumMem r t),by rw [mul_add]; exact sumMem (prodMem q s) (prodMem q' l)⟩
  · rintro _ ⟨I,i,_,⟨J,j,K,k,rfl⟩,rfl⟩ _ ⟨_,⟨X,u,Y,v,rfl⟩,Z,w,rfl⟩
    obtain ⟨x,p,q⟩ := a _ i _ u; obtain ⟨y,r,s⟩ := b _ j _ v; obtain ⟨z,t,l⟩ := c _ k _ w
    exact ⟨_,sumMem p (sumMem r t),by rw [← add_assoc]; exact sumMem (sumMem q s) l⟩
  · rintro _ ⟨_,⟨I,i,J,j,rfl⟩,rfl⟩ _ ⟨_,⟨X,u,rfl⟩,_,⟨Y,v,rfl⟩,rfl⟩
    obtain ⟨x,p,q⟩ := a _ i _ u; obtain ⟨y,r,s⟩ := b _ j _ v
    refine ⟨|x*y|,(proposition_1_1_29 _).1 _ (prodMem p r),?_⟩
    rw [abs_mul]; exact prodMem ((proposition_1_1_29 _).1 _ q) ((proposition_1_1_29 _).1 _ s)

abbrev CrossEndpoints := @proposition_1_2_2
abbrev CommonPart := @cut
abbrev NestedIntersection := @p039_l32
abbrev PartialIntersection := @p040_l03
abbrev EndpointIntersection := @p040_l10
abbrev NoSeparation := @p040_l20
abbrev IntervalFamily := @Fam
abbrev CompatibleFamilies := @compatible
abbrev ConsistentFamily := @consistent
abbrev FiniteMeeting := @proposition_1_2_4
abbrev FiniteIntersection := @intersectionOf
abbrev ExtremePair := @remark_1_2_6
abbrev IncompatibleReadings := @p040_l34
abbrev ConflictingAges := @example_1_2_7
abbrev ThreeCommonValues := @p041_l14
abbrev FiniteCommonPoint := @proposition_1_2_9
abbrev CombinedMeasurement := @p041_l28
abbrev IntersectionClosure := @proposition_1_2_10
abbrev BinaryFamilies := @liftTwo
abbrev UnaryFamilies := @liftOne
abbrev InvertibleFamily := @invertibleFam
abbrev InverseFamily := @inverseFam
abbrev FamilyDifference := @p042_l14
abbrev ArithmeticCompatibility := @proposition_1_2_17
abbrev ArithmeticConsistency := @proposition_1_2_13
abbrev CompatibleDecimals := @example_1_2_15
abbrev SelfCompatibility := @p043_l03
abbrev CompatibleUnion := @proposition_1_2_16
abbrev IntegerAnalogy := @p043_l10
abbrev FamilyAlgebra := @proposition_1_2_18

end Bridger.RealAnalysisConstructive.Chapter01
