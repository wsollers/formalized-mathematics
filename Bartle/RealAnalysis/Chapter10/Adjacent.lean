import Bartle.RealAnalysis.Chapter10.GaugeIntegral

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology
open scoped Classical
variable {a b c d u v L K : ℝ} {P Q : Panels} {f δ γ : ℝ → ℝ}

theorem p292_l42 (i : Fine (p160_l63 c δ γ) P) {I} (j : I ∈ P) (t : c ∈ I.span) : I.tag = c := by
  have H := inWindow.mp (i I j t)
  unfold p160_l63 at H
  split_ifs at H with h e
  · linarith [le_abs_self (c-I.tag),H.trans (min_le_right _ _)]
  · exact e
  linarith [neg_le_abs (c-I.tag),H.trans (min_le_right _ _)]

theorem p292_l46 (f : ℝ → ℝ) (p : Chain a b P) (i : Fine (p160_l63 c δ γ) P)
    (l : a < c) (r : c < b) : ∃ U V, Chain a c U ∧ Chain c b V ∧ Fine δ U ∧ Fine γ V ∧
      S f P = S f U + S f V := by
  have left {u v T} (q : Chain u v T) (m : v ≤ c) (j : Fine (p160_l63 c δ γ) T) : Fine δ T := by
    apply example_5_5_4_a q j; intro t ht
    rcases (ht.2.trans m).eq_or_lt with rfl|h <;> simp [p160_l63, *]
  have right {u v T} (q : Chain u v T) (m : c ≤ u) (j : Fine (p160_l63 c δ γ) T) : Fine γ T := by
    apply example_5_5_4_a q j; intro t ht
    rcases (m.trans ht.1).eq_or_lt with rfl|h
    · simp [p160_l63]
    simp [p160_l63,h.ne',h.not_gt]
  induction p with
  | @single a b t h ht =>
    have e : t = c := p292_l42 (I := ⟨a,b,t⟩) i (by simp) (show c ∈ Icc a b from ⟨l.le,r.le⟩)
    subst t
    refine ⟨[⟨a,c,c⟩],[⟨c,b,c⟩],.single l ⟨l.le,le_rfl⟩,.single r ⟨le_rfl,r.le⟩,
      oneFine.mpr ?_,oneFine.mpr ?_,by simp; ring⟩
    · intro x hx; have H := inWindow.mp (oneFine.mp i (show x ∈ Icc a b from ⟨hx.1,hx.2.trans r.le⟩))
      exact inWindow.mpr (H.trans (by simp [p160_l63]))
    intro x hx; have H := inWindow.mp (oneFine.mp i (show x ∈ Icc a b from ⟨l.le.trans hx.1,hx.2⟩))
    exact inWindow.mpr (H.trans (by simp [p160_l63]))
  | @join a b d P Q p q hp hq =>
    obtain ⟨j,k⟩ := fineAppend.mp i
    rcases lt_trichotomy d c with h|rfl|h
    · obtain ⟨U,V,s,t,m,n,e⟩ := hq k h r
      exact ⟨_,_,.join p s,t,fineAppend.mpr ⟨left p h.le j,m⟩,n,by rw [sAppend,sAppend,e,add_assoc]⟩
    · exact ⟨_,_,p,q,left p le_rfl j,right q le_rfl k,sAppend ..⟩
    obtain ⟨U,V,s,t,m,n,e⟩ := hp j l h
    exact ⟨_,_,s,.join t q,m,fineAppend.mpr ⟨n,right q h.le k⟩,by rw [sAppend,sAppend,e,add_assoc]⟩

theorem HasG.join (l : a ≤ c) (r : c ≤ b) (h : HasG f a c L) (k : HasG f c b K) :
    HasG f a b (L+K) := by
  rcases l.eq_or_lt with rfl|l
  · rwa [theorem_10_1_2 le_rfl h (selfG f _),zero_add]
  rcases r.eq_or_lt with rfl|r
  · rwa [theorem_10_1_2 le_rfl k (selfG f _),add_zero]
  apply (strictG (l.trans r)).mpr; intro e he
  obtain ⟨δ,d,D⟩ := (strictG l).mp h _ (half_pos he)
  obtain ⟨γ,g,H⟩ := (strictG r).mp k _ (half_pos he)
  refine ⟨_,(exercise_5_5_7 l r d g).1,fun P p i => ?_⟩
  obtain ⟨U,V,s,t,m,n,E⟩ := p292_l46 f p i l r
  rw [E]; exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp (D _ s m),abs_lt.mp (H _ t n)])

theorem theorem_10_1_8 (l : a < c) (r : c < b) :
    (G f a b ↔ G f a c ∧ G f c b) ∧
    ∀ L K, HasG f a c L → HasG f c b K → HasG f a b (L+K) := by
  refine ⟨⟨?_,?_⟩,fun _ _ => HasG.join l.le r.le⟩
  · intro H; have T := (theorem_10_1_6 (l.trans r)).mp H
    constructor
    · apply (theorem_10_1_6 l).mpr; intro e he
      obtain ⟨δ,d,D⟩ := T e he
      obtain ⟨U,p,i⟩ := theorem_5_5_5 r (δ := δ) fun x hx => d x ⟨l.le.trans hx.1,hx.2⟩
      refine ⟨δ,fun x hx => d x ⟨hx.1,hx.2.trans r.le⟩,fun P Q u v m n => ?_⟩
      simpa using D _ _ (.join u p) (.join v p) (fineAppend.mpr ⟨m,i⟩) (fineAppend.mpr ⟨n,i⟩)
    apply (theorem_10_1_6 r).mpr; intro e he
    obtain ⟨δ,d,D⟩ := T e he
    obtain ⟨U,p,i⟩ := theorem_5_5_5 l (δ := δ) fun x hx => d x ⟨hx.1,hx.2.trans r.le⟩
    refine ⟨δ,fun x hx => d x ⟨l.le.trans hx.1,hx.2⟩,fun P Q u v m n => ?_⟩
    simpa using D _ _ (.join p u) (.join p v) (fineAppend.mpr ⟨i,m⟩) (fineAppend.mpr ⟨i,n⟩)
  rintro ⟨⟨_,h⟩,⟨_,k⟩⟩; exact ⟨_,HasG.join l.le r.le h k⟩

theorem G.subinterval (h : G f a b) (l : a ≤ c) (m : c ≤ d) (r : d ≤ b) : G f c d := by
  rcases m.eq_or_lt with rfl|m
  · exact ⟨_,selfG f _⟩
  have s : G f c b := by
    rcases l.eq_or_lt with rfl|l
    · exact h
    exact ((theorem_10_1_8 l (m.trans_le r)).1.mp h).2
  rcases r.eq_or_lt with rfl|r
  · exact s
  exact ((theorem_10_1_8 m r).1.mp s).1

def raw (f : ℝ → ℝ) (a b : ℝ) := if h : G f a b then h.choose else 0
def GI (f : ℝ → ℝ) (a b : ℝ) := if a ≤ b then raw f a b else -raw f b a
abbrev GO (f : ℝ → ℝ) (a b : ℝ) := G f (min a b) (max a b)

theorem G.val (h : G f a b) (l : a ≤ b) : HasG f a b (GI f a b) := by
  simpa [GI,l,raw,h] using h.choose_spec

theorem HasG.val (h : HasG f a b L) (l : a ≤ b) : GI f a b = L :=
  theorem_10_1_2 l (G.val ⟨_,h⟩ l) h

@[simp] theorem giSelf (f : ℝ → ℝ) (a : ℝ) : GI f a a = 0 := (selfG f _).val le_rfl

theorem giRev (f : ℝ → ℝ) (a b : ℝ) : GI f b a = -GI f a b := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp [GI,h.le,h.not_ge]
  · simp
  simp [GI,h.le,h.not_ge]

theorem G.cut (h : G f a b) (l : a ≤ c) (r : c ≤ b) : GI f a b = GI f a c + GI f c b :=
  (HasG.join l r ((h.subinterval le_rfl l r).val l) ((h.subinterval l r le_rfl).val r)).val (l.trans r)

theorem p293_l27 (p : Chain a b P) (h : G f a b) :
    (∀ I ∈ P, G f I.l I.r) ∧ GI f a b = (P.map fun I => GI f I.l I.r).sum := by
  induction p with
  | single l t => simpa using h
  | join p q hp hq =>
    obtain ⟨u,v⟩ := (theorem_10_1_8 (chainLt p) (chainLt q)).1.mp h
    simpa [h.cut (chainLt p).le (chainLt q).le,(hp u).2,(hq v).2,List.forall_mem_append,or_imp,forall_and] using
      And.intro (hp u).1 (hq v).1

theorem p293_l28 (h : GO f a c) (k : GO f c b) : GO f a b ∧ GI f a b = GI f a c+GI f c b := by
  have merge {x y z : ℝ} (l : x ≤ y) (r : y ≤ z) (p : G f x y) (q : G f y z) : G f x z :=
    ⟨_,HasG.join l r (p.val l) (q.val r)⟩
  unfold GO at *
  rcases le_total a c with l|l <;> rcases le_total c b with r|r <;>
    simp only [min_eq_left,min_eq_right,max_eq_left,max_eq_right,l,r] at h k
  · exact ⟨by simpa [min_eq_left (l.trans r),max_eq_right (l.trans r)] using merge l r h k,
      (merge l r h k).cut l r⟩
  · rcases le_total a b with m|m
    · simp only [min_eq_left m,max_eq_right m]; exact ⟨h.subinterval le_rfl m r,by linarith [h.cut m r,giRev f b c]⟩
    simp only [min_eq_right m,max_eq_left m]; exact ⟨k.subinterval le_rfl m l,by linarith [k.cut m l,giRev f a b,giRev f b c]⟩
  · rcases le_total a b with m|m
    · simp only [min_eq_left m,max_eq_right m]; exact ⟨k.subinterval l m le_rfl,by linarith [k.cut l m,giRev f c a]⟩
    simp only [min_eq_right m,max_eq_left m]; exact ⟨h.subinterval r m le_rfl,by linarith [h.cut r m,giRev f c a,giRev f a b]⟩
  simp only [min_eq_right (r.trans l),max_eq_left (r.trans l)]
  exact ⟨merge r l k h,by linarith [(merge r l k h).cut r l,giRev f a b,giRev f a c,giRev f c b]⟩

abbrev p295_l30 (f : ℝ → ℝ) (a : ℝ) := GI f a

theorem G.increment (h : G f a b) (l : a ≤ u) (m : u ≤ v) (r : v ≤ b) :
    HasG f u v (GI f a v-GI f a u) := by
  rw [(h.subinterval le_rfl (l.trans m) r).cut l m,add_sub_cancel_left]
  exact (h.subinterval l m r).val m

abbrev GaugeAdjacentIntervals := @theorem_10_1_8
abbrev ForceCutTag := @p292_l42
abbrev SplitPreservingSums := @p292_l46
abbrev GaugeFiniteAdditivity := @p293_l27
abbrev OrientedGaugeValue := @GI
abbrev GaugeAnyTwoIntervals := @p293_l28
abbrev IndefiniteGaugeIntegral := @p295_l30

end
end Bartle.RealAnalysis.Chapter10
