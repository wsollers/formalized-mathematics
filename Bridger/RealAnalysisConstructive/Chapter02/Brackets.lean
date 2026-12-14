import Bridger.RealAnalysisConstructive.Chapter02.Slopes
import Bridger.RealAnalysisConstructive.Chapter01.Completeness

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set Chapter01

theorem lemma_2_2_2 {r s u v x z : ℝ} (a : x ∈ Icc r s) (b : z ∈ Icc u v)
    (c : (Icc r s ∩ Icc u v).Nonempty) : |z-x| ≤ (s-r)+(v-u) := by
  obtain ⟨w,⟨i,j⟩,k,l⟩ := c
  exact abs_le.mpr ⟨by linarith [a.2,b.1],by linarith [a.1,b.2]⟩

theorem p092_l18 {r s v : ℝ} (a : r ≤ s) (b : s ≤ v) :
    Icc r s ∩ Icc s v = {s} ∧ |v-r| = (s-r)+(v-s) := by
  refine ⟨?_,by rw [abs_of_nonneg (sub_nonneg.mpr (a.trans b))]; ring⟩
  ext x
  simp only [mem_inter_iff,mem_Icc,mem_singleton_iff]
  exact ⟨fun h => le_antisymm h.1.2 h.2.1,by rintro rfl; exact ⟨⟨a,le_rfl⟩,le_rfl,b⟩⟩

theorem p092_l05 {e : ℝ} (p : 0 < e) :
    ∃ x z x' z' : ℝ, z < x ∧ x' < z' ∧ |x-x'| < e ∧ |z-z'| < e ∧
      |x-z| < e := by
  refine ⟨e/4,0,0,e/4,by linarith,by linarith,?_,?_,?_⟩ <;>
    apply abs_lt.mpr <;> constructor <;> linarith

abbrev Panel := ℝ × ℝ
def span (I : Panel) := I.2-I.1
def Within (I J : Panel) := J.1 ≤ I.1 ∧ I.2 ≤ J.2
def Traps (f : ℝ → ℝ) (z : ℝ) (I : Panel) := I.1 ≤ I.2 ∧ z ∈ Icc (f I.1) (f I.2)
def Fine (S : Set Panel) := ∀ e : ℝ, 0 < e → ∃ I ∈ S, span I < e
def Coherent (S : Set Panel) := ∀ I ∈ S, ∀ J ∈ S, I.1 ≤ J.2
def Common (S : Set Panel) (x : ℝ) := ∀ I ∈ S, x ∈ Icc I.1 I.2

def overspread (S : Set Panel) : Fam :=
  {q | ∃ I ∈ S, (q.fst : ℝ) ≤ I.1 ∧ I.2 ≤ (q.snd : ℝ)}

lemma rationalCover {r s e : ℝ} (a : r ≤ s) (t : s-r < e) :
    ∃ q : Q, (q.fst : ℝ) ≤ r ∧ s ≤ (q.snd : ℝ) ∧ (q.snd : ℝ)-q.fst < e := by
  obtain ⟨u,h,k⟩ := exists_rat_btwn (show s-e < r by linarith)
  obtain ⟨v,l,m⟩ := exists_rat_btwn (show s < (u:ℝ)+e by linarith)
  have uv : u ≤ v := by exact_mod_cast (k.le.trans (a.trans l.le))
  exact ⟨box u v uv,k.le,l.le,show (v:ℝ)-u < e by linarith⟩

lemma coverGood {S : Set Panel} (h : Fine S) (k : Coherent S) : good (overspread S) := by
  constructor
  · intro e p
    obtain ⟨I,i,t⟩ := h e (by exact_mod_cast p)
    obtain ⟨q,a,b,c⟩ := rationalCover (k I i I i) t
    exact ⟨q,⟨I,i,a,b⟩,by unfold width; exact_mod_cast c⟩
  · rintro I ⟨X,x,a,b⟩ J ⟨Y,y,c,d⟩
    have u : I.fst ≤ J.snd := by exact_mod_cast (a.trans ((k X x Y y).trans d))
    have v : J.fst ≤ I.snd := by exact_mod_cast (c.trans ((k Y y X x).trans b))
    exact ⟨max I.fst J.fst,⟨le_max_left _ _,max_le I.fst_le_snd v⟩,
      le_max_right _ _,max_le u J.fst_le_snd⟩

def complete (S : Set Panel) (h : Fine S) (k : Coherent S) : Number :=
  ⟨overspread S,coverGood h k⟩

lemma commonValue {S : Set Panel} (h : Fine S) (k : Coherent S) :
    Common S (val (complete S h k)) := by
  let x := val (complete S h k)
  intro I i
  have a := k I i I i
  have aux : ∀ e : ℝ, I.2-I.1 < e → I.2-e < x ∧ x < I.1+e := by
    intro e p
    obtain ⟨q,l,r,w⟩ := rationalCover a p
    obtain ⟨u,v⟩ := inside (A := complete S h k) (I := q) ⟨I,i,l,r⟩
    change (q.fst:ℝ) ≤ x at u
    change x ≤ (q.snd:ℝ) at v
    constructor <;> linarith
  change I.1 ≤ x ∧ x ≤ I.2
  constructor
  · by_contra! le
    linarith [(aux (I.2-x) (by linarith)).1]
  · by_contra! le
    linarith [(aux (x-I.1) (by linarith)).2]

lemma Common.coherent {S : Set Panel} {x : ℝ} (a : Common S x) : Coherent S :=
  fun I i J j => (a I i).1.trans (a J j).2

lemma Common.value {S : Set Panel} {x : ℝ} (a : Common S x) (h : Fine S) (k : Coherent S) :
    val (complete S h k) = x := by
  apply represented
  rintro _ ⟨I,i,l,r⟩
  exact ⟨l.trans (a I i).1,(a I i).2.trans r⟩

def name (x : ℝ) : Number :=
  complete {(x,x)} (fun _ e => ⟨(x,x),rfl,by simpa [span] using e⟩)
    (by rintro _ rfl _ rfl; exact le_rfl)

@[simp] lemma name_val (x : ℝ) : val (name x) = x := by
  apply represented
  rintro _ ⟨_,rfl,l,r⟩
  exact ⟨l,r⟩

def mid (a b : ℝ) := (a+b)/2
def firstQ (a b : ℝ) := (3*a+b)/4
def lastQ (a b : ℝ) := (a+3*b)/4

inductive Side | left | right | center

def compareBoxes (I J : Q) : Side :=
  if I.snd < J.fst then .right else if J.snd < I.fst then .left else .center

def selectHalf (a b : ℝ) : Side → Panel
  | .left => (a,mid a b)
  | .right => (mid a b,b)
  | .center => (firstQ a b,lastQ a b)

theorem p093_l04 {a b : ℝ} (h : a ≤ b) (s : Side) :
    Within (selectHalf a b s) (a,b) ∧ span (selectHalf a b s) = (b-a)/2 := by
  cases s <;> simp only [selectHalf,Within,span,mid,firstQ,lastQ] <;>
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

def Decision (u z e : ℝ) : Side → Prop
  | .left => z < u
  | .right => u < z
  | .center => |z-u| < e

theorem p093_l36 {I J : Q} {x z e : ℝ} (i : brackets I x) (j : brackets J z)
    (w : ((I.snd:ℝ)-I.fst)+((J.snd:ℝ)-J.fst) < e) :
    Decision x z e (compareBoxes I J) := by
  unfold compareBoxes
  split
  · next h => exact i.2.trans_lt ((show (I.snd:ℝ) < J.fst by exact_mod_cast h).trans_le j.1)
  split
  · next h => exact j.2.trans_lt ((show (J.snd:ℝ) < I.fst by exact_mod_cast h).trans_le i.1)
  next a b =>
    have l : (J.fst : ℝ) ≤ I.snd := by exact_mod_cast le_of_not_gt a
    have r : (I.fst : ℝ) ≤ J.snd := by exact_mod_cast le_of_not_gt b
    exact lt_of_le_of_lt (lemma_2_2_2 i j ⟨max (I.fst:ℝ) J.fst,
      ⟨le_max_left _ _,max_le (i.1.trans i.2) l⟩,le_max_right _ _,max_le r (j.1.trans j.2)⟩) w

theorem comparePresented (X Z : Number) {e : ℝ} (p : 0 < e) :
    ∃ I ∈ X.boxes, ∃ J ∈ Z.boxes, ((I.snd:ℝ)-I.fst)+((J.snd:ℝ)-J.fst) < e ∧
      Decision (val X) (val Z) e (compareBoxes I J) := by
  obtain ⟨I,i,u⟩ := small X (half_pos p)
  obtain ⟨J,j,v⟩ := small Z (half_pos p)
  exact ⟨I,i,J,j,by linarith,p093_l36 (inside i) (inside j) (by linarith)⟩

lemma epsilonTri (x z : ℝ) {e : ℝ} (p : 0 < e) : ∃ s, Decision x z e s := by
  obtain ⟨I,_,J,_,_,h⟩ := comparePresented (name x) (name z) p
  exact ⟨compareBoxes I J, by simpa only [name_val] using h⟩

variable {f : ℝ → ℝ} {A B L a b z : ℝ}

theorem p094_l28 (l : Lower f A B L) (p : 0 < L) (u : A ≤ a) (o : a < b) (v : b ≤ B) :
    let m := mid a b; let s := firstQ a b; let t := lastQ a b; let e := L*(b-a)/4
    f a ≤ f s ∧ f s ≤ f m-e ∧ f m+e ≤ f t ∧ f t ≤ f b ∧ 0 < e := by
  have step : ∀ x y : ℝ, A ≤ x → y ≤ B → y-x = (b-a)/4 → L*(b-a)/4 ≤ f y-f x := by
    intro x y h k d
    have H := l h (show x ≤ y by linarith) k
    rw [d] at H; linarith
  have h := step a (firstQ a b) u (by unfold firstQ; linarith) (by unfold firstQ; ring)
  have i := step (firstQ a b) (mid a b) (by unfold firstQ; linarith)
    (by unfold mid; linarith) (by unfold firstQ mid; ring)
  have j := step (mid a b) (lastQ a b) (by unfold mid; linarith)
    (by unfold lastQ; linarith) (by unfold mid lastQ; ring)
  have k := step (lastQ a b) b (by unfold lastQ; linarith) v (by unfold lastQ; ring)
  have ep : 0 < L*(b-a)/4 := by have := sub_pos.mpr o; positivity
  dsimp only; exact ⟨by linarith,by linarith,by linarith,by linarith,ep⟩

theorem p094_l46 (l : Lower f A B L) (p : 0 < L) (u : A ≤ a) (o : a < b) (v : b ≤ B)
    (d : |z-f (mid a b)| < L*(b-a)/4) : z ∈ Icc (f (firstQ a b)) (f (lastQ a b)) := by
  obtain ⟨_,i,j,_,_⟩ := p094_l28 l p u o v
  exact ⟨by linarith [(abs_lt.mp d).1],by linarith [(abs_lt.mp d).2]⟩

theorem p095_l03 (l : Lower f A B L) (p : 0 < L) (u : A ≤ a) (o : a < b) (v : b ≤ B)
    (h : z ∈ Icc (f a) (f b)) {s : Side} (d : Decision (f (mid a b)) z (L*(b-a)/4) s) :
    Traps f z (selectHalf a b s) := by
  cases s with
  | left => exact ⟨show a ≤ mid a b by unfold mid; linarith,h.1,le_of_lt d⟩
  | right => exact ⟨show mid a b ≤ b by unfold mid; linarith,le_of_lt d,h.2⟩
  | center => exact ⟨show firstQ a b ≤ lastQ a b by unfold firstQ lastQ; linarith,
      p094_l46 l p u o v d⟩

theorem p094_l52 (F : Rule) (X Z : Number) (d : val X ∈ F.domain)
    (rep : ∀ W : Number, ∀ i : val W ∈ F.domain, val (F.run W i) = f (val W))
    (m : val X = mid a b) (l : Lower f A B L) (p : 0 < L)
    (u : A ≤ a) (o : a < b) (v : b ≤ B) (h : val Z ∈ Icc (f a) (f b)) :
    ∃ I ∈ (F.run X d).boxes, ∃ J ∈ Z.boxes,
      ((I.snd:ℝ)-I.fst) + ((J.snd:ℝ)-J.fst) < L*(b-a)/4 ∧
      Traps f (val Z) (selectHalf a b (compareBoxes I J)) := by
  obtain ⟨I,i,J,j,w,t⟩ := comparePresented (F.run X d) Z (p094_l28 l p u o v).2.2.2.2
  rw [rep X d,m] at t
  exact ⟨I,i,J,j,w,p095_l03 l p u o v h t⟩

abbrev RuleBasedCut := @p094_l52
abbrev OverlapDistance := @lemma_2_2_2
abbrev TouchingDiagram := @p092_l18
abbrev ReversedEstimates := @p092_l05
abbrev ThreeHalfIntervals := @p093_l04
abbrev RationalDecision := @p093_l36
abbrev QuarterSeparation := @p094_l28
abbrev MiddleTraps := @p094_l46
abbrev PresentedComparison := @comparePresented
abbrev SelectAndTrap := @p095_l03
abbrev CompletePanels := @complete
abbrev CommonPanelPoint := @commonValue

end
end Bridger.RealAnalysisConstructive.Chapter02
