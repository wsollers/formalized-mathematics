import Bridger.RealAnalysisConstructive.Chapter01.FamilyOrder
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.Archimedean.Basic

namespace Bridger.RealAnalysisConstructive.Chapter01
variable {F G H : Fam} {I J : Q}

theorem p049_l25 : width (box 3.1415 3.1416 (by norm_num)) < width (box 3.14 3.15 (by norm_num)) ∧
    width (box 1000 1000.01 (by norm_num)) = 0.01 ∧
    width (box 1000 1000.01 (by norm_num)) < width (box 0.1 0.2 (by norm_num)) := by norm_num [width,box]
def fine (F : Fam) := ∀ e : ℚ, 0 < e → ∃ I ∈ F, width I < e
theorem p050_l06 (a : (I.fst : ℝ) ≤ Real.sqrt 2) (b : Real.sqrt 2 ≤ (I.snd : ℝ)) : 0 < width I := by
  apply sub_pos.mpr
  exact lt_of_le_of_ne I.fst_le_snd fun h => irrational_sqrt_two ⟨I.fst,le_antisymm a (by rwa [h])⟩
theorem p050_l25 (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  exact ⟨fun h p k _ => by simpa [sq] using h p k,fun h p k d =>
    h p k (dvd_trans (dvd_mul_right p p) d) (by simpa [sq] using d)⟩

lemma bigNat (x : ℚ) : ∃ n : ℕ, 0 < n ∧ x < n := by
  obtain ⟨n,h⟩ := exists_nat_gt (max x 0)
  exact ⟨n,by exact_mod_cast (le_max_right x 0).trans_lt h,(le_max_left _ _).trans_lt h⟩
lemma natAtLeast {n : ℕ} (h : 0 < n) : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n from h)

theorem example_1_3_2 : fine {I | ∃ n : ℕ, 0 < n ∧ I.fst = 1/(n:ℚ)^2 ∧ I.snd = 3/n} ∧
    (3:ℚ)/4501 - 1/4501^2 < 1/1500 := by
  refine ⟨?_,by norm_num⟩
  intro e h
  obtain ⟨n,a,b⟩ := bigNat (3/e)
  have k := natAtLeast a
  have p : (0:ℚ) < n := by positivity
  have t : 1/(n:ℚ)^2 ≤ 3/n := by field_simp; nlinarith
  refine ⟨box _ _ t,⟨n,a,rfl,rfl⟩,?_⟩
  change 3/(n:ℚ) - 1/(n:ℚ)^2 < e
  exact (sub_lt_self _ (by positivity)).trans ((div_lt_iff₀ p).mpr (by linarith [(div_lt_iff₀ h).mp b]))

theorem proposition_1_3_3 (f : fine F) (a : weak F G) (b : strong G H) : strong F H := by
  obtain ⟨J,j,K,k,t⟩ := b
  obtain ⟨I,i,u⟩ := f (K.fst-J.snd) (sub_pos.mpr t)
  exact ⟨I,i,K,k,by unfold width at u; unfold sep; linarith [weak_iff.mp a _ i _ j]⟩
abbrev remark_1_3_4 := exercise_1_2_12
theorem proposition_1_3_5 (f : fine F) (a : weak G F) (b : strong H G) : strong H F := by
  obtain ⟨K,k,J,j,t⟩ := b
  obtain ⟨I,i,u⟩ := f (J.fst-K.snd) (sub_pos.mpr t)
  exact ⟨K,k,I,i,by unfold width at u; unfold sep; linarith [weak_iff.mp a _ j _ i]⟩
theorem proposition_1_3_6 (g : fine G) (a : weak F G) (b : weak G H) : weak F H :=
  fun k => a (proposition_1_3_3 g b k)
theorem remark_1_3_7 (g : fine G) (a : weak F G) (b : weak G H) : weak F H := by
  apply weak_iff.mpr
  intro I i K k
  by_contra! t
  obtain ⟨J,j,u⟩ := g _ (sub_pos.mpr t)
  unfold width at u; linarith [weak_iff.mp a _ i _ j,weak_iff.mp b _ j _ k]
theorem corollary_1_3_8 (g : fine G) (a : compatible F G) (b : compatible G H) : compatible F H :=
  corollary_1_2_27.mpr ⟨proposition_1_3_6 g (weakOf a) (weakOf b),
    proposition_1_3_6 g (weakOf (compatibleFlip b)) (weakOf (compatibleFlip a))⟩
theorem corollary_1_3_9 (g : fine G) (a : compatible F G) : consistent F :=
  corollary_1_3_8 g a (compatibleFlip a)
def ratFam (x : ℚ) : Fam := {pt x}
def good (F : Fam) := fine F ∧ consistent F
theorem remark_1_3_11 (x : ℚ) : good (ratFam x) :=
  ⟨fun e h => ⟨pt x,rfl,by change x-x < e; simpa⟩,singleCons _⟩
theorem p052_l09 (F : Fam) (x : ℚ) :
    (strong F (ratFam x) ↔ ∃ I ∈ F, I.snd < x) ∧ (strong (ratFam x) F ↔ ∃ I ∈ F, x < I.fst) ∧
    (weak F (ratFam x) ↔ ∀ I ∈ F, I.fst ≤ x) ∧ (weak (ratFam x) F ↔ ∀ I ∈ F, x ≤ I.snd) := by
  simp [strong,weak_iff,ratFam,pt,NonemptyInterval.pure,sep]
def saturate (F : Fam) : Fam := {I | ∀ J ∈ F, meet I J}
theorem proposition_1_3_12 : (weak (ratFam I.fst) F ∧ weak F (ratFam I.snd)) ↔ I ∈ saturate F := by
  rw [(p052_l09 _ _).2.2.2,(p052_l09 _ _).2.2.1]
  exact ⟨fun h _ j => proposition_1_2_2.mpr ⟨h.1 _ j,h.2 _ j⟩,
    fun h => ⟨fun _ j => cross (h _ j),fun _ j => cross (meet_flip (h _ j))⟩⟩
theorem corollary_1_3_13 (a : consistent F) (i : I ∈ F) :
    weak (ratFam I.fst) F ∧ weak F (ratFam I.snd) := proposition_1_3_12.mpr (a _ i)
theorem corollary_1_3_14 (f : fine F) (i : I ∈ saturate F) (j : J ∈ saturate F) : meet I J := by
  have a := proposition_1_3_12.mpr i; have b := proposition_1_3_12.mpr j
  exact proposition_1_2_2.mpr ⟨(singleWeak (I := pt I.fst) (J := pt J.snd)).mp (proposition_1_3_6 f a.1 b.2),
    (singleWeak (I := pt J.fst) (J := pt I.snd)).mp (proposition_1_3_6 f b.1 a.2)⟩
theorem p052_l30 (a : ¬consistent F) (h : F ⊆ G) : ¬consistent G := fun k => a fun _ i _ j => k _ (h i) _ (h j)

lemma satSubset (a : consistent F) : F ⊆ saturate F := fun _ i => a _ i
theorem exercise_1_3_7_a (f : good F) : good (saturate F) := by
  refine ⟨?_,fun _ i _ j => corollary_1_3_14 f.1 i j⟩
  intro e h; obtain ⟨I,i,t⟩ := f.1 e h; exact ⟨I,satSubset f.2 i,t⟩
theorem exercise_1_3_7_b (F : Fam) : compatible F (saturate F) := fun _ i _ j => meet_flip (j _ i)
theorem exercise_1_3_7_c (f : fine F) (g : fine G) (a : compatible F G) : compatible (saturate F) (saturate G) :=
  corollary_1_3_8 f (compatibleFlip (exercise_1_3_7_b _)) (corollary_1_3_8 g a (exercise_1_3_7_b _))
theorem exercise_1_3_7_d (a : consistent G) (u : F ⊆ G) : G ⊆ saturate F := fun _ i _ j => a _ i _ (u j)
theorem p053_l03 (f : good F) (g : good G) : compatible F G ↔ compatible (saturate F) (saturate G) :=
  ⟨exercise_1_3_7_c f.1 g.1,fun h _ i _ j => h _ (satSubset f.2 i) _ (satSubset g.2 j)⟩

theorem proposition_1_3_17 (f : fine F) (g : fine G) : fine (liftTwo plus F G) ∧ fine (liftOne opp F) ∧
    fine (liftOne mag F) ∧ fine (liftTwo upper F G) ∧ fine (liftTwo lower F G) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e h
    obtain ⟨I,i,p⟩ := f (e/2) (by positivity); obtain ⟨J,j,q⟩ := g (e/2) (by positivity)
    exact ⟨_,⟨I,i,J,j,rfl⟩,by rw [proposition_1_1_23]; linarith⟩
  · intro e h; obtain ⟨I,i,p⟩ := f e h
    exact ⟨_,⟨I,i,rfl⟩,by rwa [proposition_1_1_24]⟩
  · intro e h; obtain ⟨I,i,p⟩ := f e h
    exact ⟨_,⟨I,i,rfl⟩,(proposition_1_1_30 I).trans_lt p⟩
  · intro e h; obtain ⟨I,i,p⟩ := f e h; obtain ⟨J,j,q⟩ := g e h
    exact ⟨_,⟨I,i,J,j,rfl⟩,(proposition_1_1_34 I J).1.trans_lt (max_lt p q)⟩
  · intro e h; obtain ⟨I,i,p⟩ := f e h; obtain ⟨J,j,q⟩ := g e h
    exact ⟨_,⟨I,i,J,j,rfl⟩,(proposition_1_1_34 I J).2.trans_lt (max_lt p q)⟩

def localized (F : Fam) (X : Q) := ∀ e : ℚ, 0 < e → ∃ I ∈ F, I ≤ X ∧ width I < e
lemma toFine (h : localized F I) : fine F := by
  intro e p; obtain ⟨K,k,_,q⟩ := h e p; exact ⟨K,k,q⟩
lemma memUp {x : ℚ} (h : I ≤ J) (a : x ∈ I) : x ∈ J := (proposition_1_1_6 _ _).1.mp h _ a
lemma timesMono {X Y : Q} (h : I ≤ X) (k : J ≤ Y) : times I J ≤ times X Y :=
  prodSubset _ _ _ fun _ p _ q => prodMem (memUp h p) (memUp k q)
def radius (X : Q) := |X.fst| + |X.snd| + 1
lemma radiusPos (X : Q) : 0 < radius X := by unfold radius; positivity
theorem p053_l37_counterexample : max zeroI.snd (-zeroI.fst) = 0 := by decide
theorem p053_l37_corrected (I J : Q) {e s t : ℚ} (p : 0 < e) (a : 0 < s) (b : 0 < t) (h : s+t = 1) :
    0 < radius I ∧ 0 < radius J ∧ 0 < s*e/radius J ∧ 0 < t*e/radius I ∧
    radius J*(s*e/radius J) + radius I*(t*e/radius I) = e := by
  have u := radiusPos I; have v := radiusPos J
  refine ⟨u,v,by positivity,by positivity,?_⟩
  rw [mul_div_cancel₀ _ v.ne',mul_div_cancel₀ _ u.ne',← add_mul,h,one_mul]
lemma radiusBounds (h : I ≤ J) : bounded I (radius J) := by
  unfold bounded radius
  constructor <;> linarith [neg_le_abs J.fst,le_abs_self J.snd,h.1,h.2,abs_nonneg J.snd,abs_nonneg J.fst]

theorem proposition_1_3_18 (f : localized F I) (g : localized G J) : localized (liftTwo times F G) (times I J) := by
  intro e h
  have a := radiusPos I; have b := radiusPos J
  obtain ⟨X,x,u,p⟩ := f (e/2/radius J) (by positivity)
  obtain ⟨Y,y,v,q⟩ := g (e/2/radius I) (by positivity)
  refine ⟨_,⟨X,x,Y,y,rfl⟩,timesMono u v,(proposition_1_1_27 X Y a b (radiusBounds u) (radiusBounds v)).trans_lt ?_⟩
  linarith [(lt_div_iff₀ b).mp p,(lt_div_iff₀ a).mp q]

lemma invMono (h : I ≤ J) (i : away I) (j : away J) : recip I i ≤ recip J j :=
  (proposition_1_1_21 _ i).2 fun x a => (proposition_1_1_21 _ j).1 x (memUp h a)
theorem proposition_1_3_19 (f : localized F I) (i : away I) : localized (inverseFam F) (recip I i) := by
  intro e h
  rcases i with p|p
  · obtain ⟨J,j,u,q⟩ := f (e*I.fst^2) (by positivity)
    have v : away J := .inl (p.trans_le u.1)
    exact ⟨_,⟨J,j,v,rfl⟩,invMono u v _,(proposition_1_1_25 J p u.1).trans_lt ((div_lt_iff₀ (by positivity)).mpr q)⟩
  · have n := sq_pos_of_ne_zero p.ne
    obtain ⟨J,j,u,q⟩ := f (e*I.snd^2) (by positivity)
    have v : away J := .inr (u.2.trans_lt p)
    exact ⟨_,⟨J,j,v,rfl⟩,invMono u v _,(proposition_1_1_26 J p u.2).trans_lt ((div_lt_iff₀ n).mpr q)⟩

def pad (X : Q) (c : ℚ) (p : 0 < c) := box (X.fst-c) (X.snd+c) (by linarith [X.fst_le_snd])
theorem lemma_1_3_20 (f : good F) (i : I ∈ F) {c : ℚ} (p : 0 < c) : localized F (pad I c p) := by
  intro e h
  obtain ⟨J,j,w⟩ := f.1 _ (lt_min h p)
  have a := proposition_1_2_2.mp (f.2 _ i _ j)
  obtain ⟨u,v⟩ := lt_min_iff.mp w
  refine ⟨J,j,?_,u⟩
  unfold width at v; simp only [NonemptyInterval.le_def,pad,box]; constructor <;> linarith [a.1,a.2]
theorem p054_l25 (f : good F) (a : invertibleFam F) : ∃ X, away X ∧ localized F X := by
  obtain ⟨I,i,p|p⟩ := a
  · refine ⟨_,.inl ?_,lemma_1_3_20 f i (half_pos p)⟩
    change 0 < I.fst-I.fst/2; linarith
  · refine ⟨_,.inr ?_,lemma_1_3_20 f i (half_pos (neg_pos.mpr p))⟩
    change I.snd + -I.snd/2 < 0; linarith

lemma localize (f : good F) : ∃ X, localized F X := by
  obtain ⟨I,i,_⟩ := f.1 1 one_pos
  exact ⟨_,lemma_1_3_20 f i one_pos⟩
theorem proposition_1_3_21 (f : good F) (g : good G) :
    good (liftTwo plus F G) ∧ good (liftOne opp F) ∧ good (liftTwo times F G) ∧ good (liftOne mag F) ∧
    good (liftTwo upper F G) ∧ good (liftTwo lower F G) ∧ (invertibleFam F → good (inverseFam F)) := by
  obtain ⟨a,b,c,d,e,k,l⟩ := proposition_1_2_13 f.2 g.2
  obtain ⟨u,v,w,x,y⟩ := proposition_1_3_17 f.1 g.1
  obtain ⟨I,i⟩ := localize f; obtain ⟨J,j⟩ := localize g
  refine ⟨⟨u,a⟩,⟨v,b⟩,⟨toFine (proposition_1_3_18 i j),c⟩,⟨w,e⟩,⟨x,k⟩,⟨y,l⟩,?_⟩
  intro p; obtain ⟨X,t,q⟩ := p054_l25 f p; exact ⟨toFine (proposition_1_3_19 q t),d⟩

abbrev ComparingAccuracy := @p049_l25
abbrev ArbitraryPrecision := @fine
abbrev NoExactRootReading := @p050_l06
abbrev UniversalSquarefree := @p050_l25
abbrev ReciprocalScale := @example_1_3_2
abbrev LeftPrecisionBridge := @proposition_1_3_3
abbrev PrecisionEssential := @remark_1_3_4
abbrev RightPrecisionBridge := @proposition_1_3_5
abbrev FineMiddleWeak := @proposition_1_3_6
abbrev FineMiddleCompatibility := @corollary_1_3_8
abbrev FineNeighbourConsistency := @corollary_1_3_9
abbrev RationalFamily := @ratFam
abbrev RationalPrecision := @remark_1_3_11
abbrev RationalComparisons := @p052_l09
abbrev MaximalEnclosures := @saturate
abbrev RationalSandwich := @proposition_1_3_12
abbrev OwnSandwich := @corollary_1_3_13
abbrev EnclosuresMeet := @corollary_1_3_14
abbrev InconsistentExtensions := @p052_l30
abbrev SaturationGood := @exercise_1_3_7_a
abbrev SaturationCompatible := @exercise_1_3_7_b
abbrev SaturationRespectsCompatibility := @exercise_1_3_7_c
abbrev SaturationMaximal := @exercise_1_3_7_d
abbrev SaturationCriterion := @p053_l03
abbrev FineLifts := @proposition_1_3_17
abbrev LocalProduct := @proposition_1_3_18
abbrev LocalInverse := @proposition_1_3_19
abbrev BufferedPrecision := @lemma_1_3_20
abbrev SignedBuffer := @p054_l25
abbrev GoodArithmetic := @proposition_1_3_21

abbrev ReproduceWeakTransitivity := @remark_1_3_7
abbrev VanishingRadius := @p053_l37_counterexample
abbrev PositiveRadiusBudget := @p053_l37_corrected

end Bridger.RealAnalysisConstructive.Chapter01
