import Bridger.RealAnalysisConstructive.Chapter01.Approximation

namespace Bridger.RealAnalysisConstructive.Chapter01

def cubeTwo : Number := ⟨cubeFam,example_1_3_16.1⟩
abbrev p076_l18 := @p058_l47
structure RBox where
  lo : Number
  hi : Number
  ordered : lo ≤ hi
instance : Membership Number RBox := ⟨fun I X => I.lo ≤ X ∧ X ≤ I.hi⟩
abbrev RFam := Set RBox
def liftQ (I : Q) : RBox := ⟨embed I.fst,embed I.snd,embeddedLe.mpr I.fst_le_snd⟩
def pointR (X : Number) : RBox := ⟨X,X,identR X⟩
def lengthR (I : RBox) := I.hi - I.lo
def meetsR (I J : RBox) := ∃ X : Number, X ∈ I ∧ X ∈ J
def sepR (I J : RBox) := I.hi < J.lo
def strongR (S T : RFam) := ∃ I ∈ S, ∃ J ∈ T, sepR I J
def weakR (S T : RFam) := ¬strongR T S
def allR (S : RFam) (X : Number) := ∀ I ∈ S, X ∈ I
variable {I J : RBox} {S T : RFam} {X Y : Number}

lemma memR : X ∈ I ↔ I.lo ≤ X ∧ X ≤ I.hi := Iff.rfl
lemma memVal : X ∈ I ↔ val I.lo ≤ val X ∧ val X ≤ val I.hi := and_congr realLe realLe
theorem p076_l27 (U : Q) (h : U ∈ cubeFam) : (∀ r : ℚ, ¬cubeTwo ≈ embed r) ∧ cubeTwo ∈ liftQ U :=
  ⟨p058_l27.2,memberBounds (A := cubeTwo) h⟩
lemma squareVal {q : ℚ} (p : 0 < q) :
    0 < val (squareR q p) ∧ val (squareR q p)^2 = q := by
  obtain ⟨u,v⟩ := p058_l47 (n := 2) (by decide) p
  exact ⟨by simpa [squareR] using realLt.mp u,v⟩
def sqrtTwo := squareR 2 (by norm_num)
def sqrtThree := squareR 3 (by norm_num)
lemma twoBounds : 0 < val sqrtTwo ∧ val sqrtTwo ^ 2 = 2 := by
  simpa [sqrtTwo] using squareVal (q := 2) (by norm_num)
lemma threeBounds : 0 < val sqrtThree ∧ val sqrtThree ^ 2 = 3 := by
  simpa [sqrtThree] using squareVal (q := 3) (by norm_num)
theorem p076_l52 : sqrtTwo*embed (1/2) ∈ liftQ (box (1/2) (3/4) (by norm_num)) := by
  norm_num [memVal,liftQ,box]; constructor <;> nlinarith [twoBounds.1,twoBounds.2]
theorem proposition_1_7_2 : meetsR I J ↔ I.lo ≤ J.hi ∧ J.lo ≤ I.hi := by
  constructor
  · rintro ⟨x,a,b⟩; exact ⟨chainR a.1 b.2,chainR b.1 a.2⟩
  · rintro ⟨a,b⟩
    have p := realLe.mp I.ordered; have q := realLe.mp J.ordered
    refine ⟨maxR I.lo J.lo,?_,?_⟩ <;> simp only [memVal,valMax,realLe] at * <;> grind
theorem p077_l05 : X ∈ I ∧ X ∈ J ↔ maxR I.lo J.lo ≤ X ∧ X ≤ minR I.hi J.hi := by
  simp only [memR,realLe,valMax,valMin,max_le_iff,le_min_iff]; tauto
lemma weakEndpoints : weakR S T ↔ ∀ I ∈ S, ∀ J ∈ T, I.lo ≤ J.hi :=
  ⟨fun h I i J j p => h ⟨J,j,I,i,p⟩,fun h ⟨J,j,I,i,p⟩ => h I i J j p⟩
theorem proposition_1_7_3 : weakR {pointR I.lo} S ∧ weakR S {pointR I.hi} ↔ ∀ J ∈ S, meetsR I J := by
  simp only [weakEndpoints,Set.mem_singleton_iff,forall_eq,pointR,proposition_1_7_2]
  exact ⟨fun h J j => ⟨h.1 J j,h.2 J j⟩,fun h => ⟨fun J j => (h J j).1,fun J j => (h J j).2⟩⟩
theorem remark_1_7_4 (U V : Q) : meetsR (liftQ U) (liftQ V) ↔ meet U V := by
  simp only [proposition_1_7_2,liftQ,embeddedLe,proposition_1_2_2]
theorem p077_l17 : (1:Number) ≤ sqrtTwo ∧ sqrtTwo ≤ embed 2 ∧
    ¬∃ r : ℚ, 1 ≤ embed r ∧ embed r ≤ sqrtTwo ∧ sqrtTwo ≤ embed r ∧ embed r ≤ embed 2 := by
  have a := twoBounds.1; have b := twoBounds.2
  refine ⟨by norm_num [realLe]; nlinarith,by norm_num [realLe]; nlinarith,?_⟩
  rintro ⟨r,_,l,u,_⟩
  have k : val sqrtTwo = Real.sqrt 2 := by
    rw [← b, Real.sqrt_sq a.le]
  exact irrational_sqrt_two ⟨r,(valEmbed r).symm.trans ((le_antisymm (realLe.mp l) (realLe.mp u)).trans k)⟩
def consistentR (S : RFam) := ∀ I ∈ S, ∀ J ∈ S, meetsR I J
def fineR (S : RFam) := ∀ E : Number, 0 < E → ∃ I ∈ S, lengthR I < E
lemma commonCons {S : RFam} {X : Number} (h : allR S X) : consistentR S :=
  fun I i J j => ⟨X,h I i,h J j⟩
theorem remark_1_7_6 : fineR S ↔ ∀ e : ℚ, 0 < e → ∃ I ∈ S, lengthR I < embed e := by
  constructor
  · exact fun f e p => f _ (embeddedLt.mpr p)
  · intro f E p; obtain ⟨e,a,b⟩ := corollary_1_6_3 p
    obtain ⟨I,i,k⟩ := f e a; exact ⟨I,i,strictR k b⟩
theorem proposition_1_7_7 (f : fineR S) (a : allR S X) (b : allR S Y) : X ≈ Y := by
  apply corollary_1_6_6.mpr
  intro e p
  obtain ⟨I,i,k⟩ := remark_1_7_6.mp f e p
  exact chainR (corollary_1_5_27 _ _ _ _ (b I i).1 (b I i).2 (a I i).1 (a I i).2) (weakenR k)
def spreads (U : Q) (I : RBox) := embed U.fst ≤ I.lo ∧ I.hi ≤ embed U.snd
theorem p078_l20 (U : Q) : spreads U I ↔ ∀ X : Number, X ∈ I → X ∈ liftQ U :=
  ⟨fun h _ t => ⟨chainR h.1 t.1,chainR t.2 h.2⟩,
   fun h => ⟨(h I.lo ⟨identR _,I.ordered⟩).1,(h I.hi ⟨I.ordered,identR _⟩).2⟩⟩
theorem p078_l25 :
    let U := box 0 1 (by norm_num)
    fineR {pointR 0} ∧ consistentR {pointR 0} ∧ (∀ I ∈ ({pointR 0} : RFam), spreads U I) ∧ ¬fine {U} := by
  intro U
  refine ⟨fun E p => ⟨pointR 0,rfl,by simpa [realLt,lengthR,pointR] using p⟩,?_,?_,?_⟩
  · apply commonCons (X := 0); simp [allR,memR,pointR,realLe]
  · simp [spreads,pointR,U,box,realLe]
  · intro f; obtain ⟨I,i,k⟩ := f 1 one_pos
    have t : I = U := i; subst I; norm_num [width,U,box] at k
def limitBoxes (S : RFam) : Fam := {U | ∃ I ∈ S, spreads U I}
theorem p078_l52 (a : consistentR S) : consistent (limitBoxes S) := by
  rintro U ⟨I,i,u⟩ V ⟨J,j,v⟩
  obtain ⟨x,y⟩ := proposition_1_7_2.mp (a I i J j)
  exact proposition_1_2_2.mpr ⟨embeddedLe.mp (chainR u.1 (chainR x v.2)),
    embeddedLe.mp (chainR v.1 (chainR y u.2))⟩
theorem p079_l03 (I : RBox) {e : ℚ} (p : 0 < e) :
    ∃ U V : Q, I.lo ∈ liftQ U ∧ I.hi ∈ liftQ V ∧ width U < e/3 ∧ width V < e/3 ∧
      (V.snd:ℝ)-U.fst < e/3 + val (lengthR I) + e/3 := by
  obtain ⟨r,s,a,b,c⟩ := proposition_1_6_1 I.lo (show 0 < e/3 by positivity)
  obtain ⟨u,v,d,f,g⟩ := proposition_1_6_1 I.hi (show 0 < e/3 by positivity)
  refine ⟨box r s (embeddedLt.mp (strictR a b)).le,box u v (embeddedLt.mp (strictR d f)).le,
    ⟨weakenR a,weakenR b⟩,⟨weakenR d,weakenR f⟩,c,g,?_⟩
  have t : (s:ℝ)-r < e/3 := by exact_mod_cast c
  have w : (v:ℝ)-u < e/3 := by exact_mod_cast g
  simp only [lengthR,valSub,box,realLt,valEmbed] at b d ⊢; linarith
theorem p079_l19 (f : fineR S) : fine (limitBoxes S) := by
  intro e p
  obtain ⟨I,i,k⟩ := remark_1_7_6.mp f (e/3) (by positivity)
  obtain ⟨U,V,x,y,_,_,t⟩ := p079_l03 I p
  have a : U.fst ≤ V.snd := embeddedLe.mp (chainR x.1 (chainR I.ordered y.2))
  refine ⟨box U.fst V.snd a,⟨I,i,x.1,y.2⟩,?_⟩
  norm_num [realLt] at k
  change V.snd-U.fst < e
  exact_mod_cast (show (V.snd:ℝ)-U.fst < e by linarith)
def limR (S : RFam) (f : fineR S) (a : consistentR S) : Number :=
  ⟨limitBoxes S,p079_l19 f,p078_l52 a⟩
theorem theorem_1_7_10 (f : fineR S) (a : consistentR S) :
    allR S (limR S f a) ∧ ∀ X, allR S X → X ≈ limR S f a := by
  have h : allR S (limR S f a) := by
    intro I i; constructor
    · apply weak_iff.mpr; rintro U u V ⟨J,j,v⟩
      have t := chainR (proposition_1_7_2.mp (a _ i _ j)).1 v.2
      exact weak_iff.mp t U u (pt V.snd) rfl
    · apply weak_iff.mpr; rintro U ⟨J,j,u⟩ V v
      have t := chainR u.1 (proposition_1_7_2.mp (a _ i _ j)).2
      exact weak_iff.mp t (pt U.fst) rfl V v
  exact ⟨h,fun _ b => proposition_1_7_7 f b h⟩

abbrev CubicPresentation := @cubeTwo
abbrev RationalRootConstruction := @p076_l18
abbrev RealInterval := @RBox
abbrev RealSeparation := @sepR
abbrev IrrationalMembership := @p076_l27
abbrev HalfRootInterval := @p076_l52
abbrev RealOverlap := @proposition_1_7_2
abbrev RealIntersection := @p077_l05
abbrev RealFamilyBounds := @proposition_1_7_3
abbrev RationalOverlap := @remark_1_7_4
abbrev IrrationalContact := @p077_l17
abbrev RealConsistency := @consistentR
abbrev RealFineness := @fineR
abbrev RationalTestsForFineness := @remark_1_7_6
abbrev CommonPointUnique := @proposition_1_7_7
abbrev Overspread := @spreads
abbrev PoorSelection := @p078_l25
abbrev LimitBoxes := @limitBoxes
abbrev OverspreadConsistency := @p078_l52
abbrev ThreeThirds := @p079_l03
abbrev OverspreadFineness := @p079_l19
abbrev Completeness := @theorem_1_7_10

abbrev LiftedContainment := @p078_l20

end Bridger.RealAnalysisConstructive.Chapter01
