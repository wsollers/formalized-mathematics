import Bridger.RealAnalysisConstructive.Chapter01.Overspreads

namespace Bridger.RealAnalysisConstructive.Chapter01

variable {I J K : RBox} {X Y Z : Number} {S T : RFam} {U V : Q}

def sumBox (I J : RBox) : RBox := ⟨I.lo+J.lo,I.hi+J.hi,by
  simp only [realLe,valAdd]; exact add_le_add (realLe.mp I.ordered) (realLe.mp J.ordered)⟩
def negBox (I : RBox) : RBox := ⟨-I.hi,-I.lo,by simpa [realLe] using I.ordered⟩
def twoBoxes (f : RBox → RBox → RBox) (S T : RFam) : RFam := {K | ∃ I ∈ S, ∃ J ∈ T, f I J = K}
def hull4 (A B C D : Number) : RBox :=
  ⟨minR (minR A B) (minR C D),maxR (maxR A B) (maxR C D),by
    simp only [realLe,valMin,valMax]; grind⟩
def prodBox (I J : RBox) := hull4 (I.lo*J.lo) (I.lo*J.hi) (I.hi*J.lo) (I.hi*J.hi)
def separatedR (I : RBox) := 0 < I.lo ∨ I.hi < 0
lemma invEnds (p : separatedR I) : apart I.lo ∧ apart I.hi := by
  rcases p with a|a
  · exact ⟨.inr a,.inr (proposition_1_3_5 I.hi.valid.1 I.ordered a)⟩
  · exact ⟨.inl (proposition_1_3_3 I.lo.valid.1 I.ordered a),.inl a⟩
lemma invCmp {a b : ℝ} (h : a ≤ b) (t : 0 < a ∨ b < 0) : b⁻¹ ≤ a⁻¹ :=
  t.elim (fun p => inv_anti₀ p h) (fun p => (inv_le_inv_of_neg p (h.trans_lt p)).mpr h)
def inverseBox (I : RBox) (p : separatedR I) : RBox :=
  ⟨invR I.hi (invEnds p).2,invR I.lo (invEnds p).1,by
    rw [realLe,valInv,valInv]; exact invCmp (realLe.mp I.ordered) (by simpa [separatedR,realLt] using p)⟩
def inverseR (S : RFam) : RFam := {K | ∃ I ∈ S, ∃ p, inverseBox I p = K}

lemma fineTransfer {F : Fam} (f : fine F) (h : F ⊆ limitBoxes S) : fineR S := by
  apply remark_1_7_6.mpr
  intro e p; obtain ⟨U,u,k⟩ := f e p; obtain ⟨I,i,a,b⟩ := h u
  have w : (U.snd:ℝ)-U.fst < e := by unfold width at k; exact_mod_cast k
  refine ⟨I,i,?_⟩; simp only [realLe,realLt,lengthR,valSub,valEmbed] at a b ⊢; linarith
lemma shadow (h : converges S X) : good (limitBoxes S) := by
  obtain ⟨f,a⟩ := p081_l04.mp h; exact ⟨p079_l19 f,p078_l52 (commonCons a)⟩
lemma limitNeg (h : converges S X) : converges (negBox '' S) (-X) := by
  apply p081_l04.mpr
  refine ⟨fineTransfer (proposition_1_3_21 (shadow h) (shadow h)).2.1.1 ?_,?_⟩
  · rintro _ ⟨U,⟨I,i,a,b⟩,rfl⟩
    exact ⟨negBox I,⟨I,i,rfl⟩,by simpa [spreads,negBox,opp,box,realLe] using And.intro b a⟩
  · rintro _ ⟨I,i,rfl⟩
    have k := (p081_l04.mp h).2 I i
    simpa [memVal,negBox] using And.intro (realLe.mp k.2) (realLe.mp k.1)
lemma limitAdd (a : converges S X) (b : converges T Y) : converges (twoBoxes sumBox S T) (X+Y) := by
  refine p081_l04.mpr ⟨fineTransfer (proposition_1_3_21 (shadow a) (shadow b)).1.1 ?_,?_⟩
  · rintro _ ⟨U,⟨I,i,u,v⟩,V,⟨J,j,w,x⟩,rfl⟩
    refine ⟨sumBox I J,⟨I,i,J,j,rfl⟩,?_⟩
    simp only [spreads,plus,box,sumBox,realLe,valEmbed,valAdd,Rat.cast_add] at u v w x ⊢
    exact ⟨add_le_add u w,add_le_add v x⟩
  · rintro _ ⟨I,i,J,j,rfl⟩
    obtain ⟨u,v⟩ := memVal.mp ((p081_l04.mp a).2 I i)
    obtain ⟨w,x⟩ := memVal.mp ((p081_l04.mp b).2 J j)
    simp only [memVal,sumBox,valAdd]; exact ⟨add_le_add u w,add_le_add v x⟩

lemma mixR (x : X ∈ I) (p : I.lo * Y ∈ K) (q : I.hi * Y ∈ K) : X*Y ∈ K := by
  have h : between X I.lo I.hi := by
    simp only [memVal,between,realLe,valMin,valMax] at *; grind
  have t := corollary_1_5_45 _ _ _ Y h
  simp only [between,realLe,memVal,valMin,valMax,valMul] at t p q ⊢
  rw [mul_comm (val Y) (val X),mul_comm (val Y) (val I.lo),mul_comm (val Y) (val I.hi)] at t
  grind
lemma rowR (y : Y ∈ J) (p : X*J.lo ∈ K) (q : X*J.hi ∈ K) : X*Y ∈ K := by
  have k (A B : Number) : A*B ∈ K ↔ B*A ∈ K := by simp only [memVal,valMul,mul_comm (val A) (val B)]
  exact (k _ _).mpr (mixR y ((k _ _).mp p) ((k _ _).mp q))
theorem p082_l28 (x : X ∈ I) (y : Y ∈ J) : X*Y ∈ prodBox I J := by
  apply mixR x <;> apply rowR y <;> simp only [memVal,prodBox,hull4,valMin,valMax] <;> grind
lemma spreadVal : spreads U I ↔ (U.fst:ℝ) ≤ val I.lo ∧ val I.hi ≤ U.snd := by
  simp only [spreads,realLe,valEmbed]
lemma spreadProduct (a : spreads U I) (b : spreads V J) : spreads (times U V) (prodBox I J) := by
  obtain ⟨p,q⟩ := spreadVal.mp a; obtain ⟨r,s⟩ := spreadVal.mp b
  have u := realLe.mp I.ordered; have v := realLe.mp J.ordered
  have l : brackets U (val I.lo) := ⟨p,u.trans q⟩
  have m : brackets U (val I.hi) := ⟨p.trans u,q⟩
  have n : brackets V (val J.lo) := ⟨r,v.trans s⟩
  have o : brackets V (val J.hi) := ⟨r.trans v,s⟩
  have w := mulBox l n; have x := mulBox l o; have y := mulBox m n; have z := mulBox m o
  simp only [brackets,spreadVal,prodBox,hull4,valMin,valMax,valMul,le_min_iff,max_le_iff] at w x y z ⊢
  tauto
lemma limitProd (a : converges S X) (b : converges T Y) : converges (twoBoxes prodBox S T) (X*Y) := by
  refine p081_l04.mpr ⟨fineTransfer (proposition_1_3_21 (shadow a) (shadow b)).2.2.1.1 ?_,?_⟩
  · rintro _ ⟨U,⟨I,i,u⟩,V,⟨J,j,v⟩,rfl⟩
    exact ⟨prodBox I J,⟨I,i,J,j,rfl⟩,spreadProduct u v⟩
  · rintro _ ⟨I,i,J,j,rfl⟩
    exact p082_l28 ((p081_l04.mp a).2 _ i) ((p081_l04.mp b).2 _ j)
lemma spreadInv (h : away U) (a : spreads U I) : ∃ p, spreads (recip U h) (inverseBox I p) := by
  obtain ⟨u,v⟩ := spreadVal.mp a
  have d := realLe.mp I.ordered
  have t : (0:ℝ) < U.fst ∨ (U.snd:ℝ) < 0 := by unfold away at h; exact_mod_cast h
  have p : separatedR I := by simp only [separatedR,realLt,valZero]; grind
  refine ⟨p,?_⟩
  simp only [spreadVal,recip,box,inverseBox,valInv,Rat.cast_div,Rat.cast_one,one_div,Rat.cast_inv]
  exact ⟨invCmp v (by grind),invCmp u (by grind)⟩
lemma limitInverse (b : converges T Y) (h : apart Y) : converges (inverseR T) (invR Y h) := by
  have k : invertibleFam (limitBoxes T) := by
    obtain ⟨t,u⟩ := b
    apply (p057_l33 (limit T t)).mp
    rcases h with a|a
    · left; rw [realLt,← realEq.mp u]; exact realLt.mp a
    · right; rw [realLt,← realEq.mp u]; exact realLt.mp a
  have f := ((proposition_1_3_21 (shadow b) (shadow b)).2.2.2.2.2.2 k).1
  refine p081_l04.mpr ⟨fineTransfer f ?_,?_⟩
  · rintro _ ⟨U,⟨I,i,u⟩,a,rfl⟩; obtain ⟨p,v⟩ := spreadInv a u
    exact ⟨inverseBox I p,⟨I,i,p,rfl⟩,v⟩
  · rintro _ ⟨I,i,p,rfl⟩
    obtain ⟨u,v⟩ := memVal.mp ((p081_l04.mp b).2 I i)
    have d : 0 < val I.lo ∨ val I.hi < 0 := by simpa [separatedR,realLt] using p
    simp only [memVal,inverseBox,valInv]
    exact ⟨invCmp v (by grind),invCmp u (by grind)⟩
theorem proposition_1_8_9 (a : converges S X) (b : converges T Y) :
    converges (twoBoxes sumBox S T) (X+Y) ∧ converges (twoBoxes sumBox S (negBox '' T)) (X-Y) ∧
    converges (twoBoxes prodBox S T) (X*Y) ∧
    (unitR Y → ∃ h, converges (twoBoxes prodBox S (inverseR T)) (divR X Y h)) := by
  refine ⟨limitAdd a b,limitAdd a (limitNeg b),limitProd a b,?_⟩
  intro t; have h := (proposition_1_5_18 Y X).1.mp t
  exact ⟨h,limitProd a (limitInverse b h)⟩
abbrev exercise_1_8_4 := @proposition_1_8_9

abbrev RectangleProducts := @p082_l28
abbrev LimitArithmetic := @proposition_1_8_9
abbrev LimitOperations := @exercise_1_8_4

end Bridger.RealAnalysisConstructive.Chapter01
