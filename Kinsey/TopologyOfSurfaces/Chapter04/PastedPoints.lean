import Kinsey.TopologyOfSurfaces.Chapter04.PolygonFans

/-! Which points of a pile of polygons become equal when the sides are pasted: inner points stay
apart, inner points of sides meet only the matching points of sides with the same label, and
corners meet exactly when a chain of pasted sides and common corners links them. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- Two sides of one polygon share at most a corner. -/
lemma rim_same {N i j : ℕ} (hi : i < N) (hj : j < N) {s t : I} (h : side N i s = side N j t) :
    (i = j ∧ s = t) ∨ (s = 1 ∧ t = 0 ∧ (i+1)%N = j) ∨ (s = 0 ∧ t = 1 ∧ (j+1)%N = i) := by
  rw [← sector_rim,← sector_rim] at h
  have e0 (t : I) : (Bary.span 0 1 t).val 0 = 1-t.val := by simp [Bary.span]
  have e1 (t : I) : (Bary.span 0 1 t).val 1 = t.val := by simp [Bary.span]
  have e2 (t : I) : (Bary.span 0 1 t).val 2 = 0 := by simp [Bary.span]
  obtain ⟨-,k⟩ := sector_same hi hj h
  rw [e2,e0,e1,e1,e0] at k
  rcases k with k | ⟨k,q⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact absurd k zero_ne_one
  · exact .inl ⟨k,Subtype.ext ((e1 s).symm.trans ((congrArg (fun a : Bary.Tri => a.val 1) q).trans (e1 t)))⟩
  · exact .inr (.inl ⟨Subtype.ext (by change s.val = 1; linarith),Subtype.ext b,c⟩)
  · exact .inr (.inr ⟨Subtype.ext a,Subtype.ext (by change t.val = 1; linarith),c⟩)

lemma toward_inner (a : Bool) (t : I) : (toward a t ≠ 0 ∧ toward a t ≠ 1) ↔ t ≠ 0 ∧ t ≠ 1 := by
  have h0 : unitInterval.symm t = 0 ↔ t = 1 :=
    ⟨fun h => by rw [← unitInterval.symm_symm t,h,unitInterval.symm_zero],fun h => by rw [h,unitInterval.symm_one]⟩
  have h1 : unitInterval.symm t = 1 ↔ t = 0 :=
    ⟨fun h => by rw [← unitInterval.symm_symm t,h,unitInterval.symm_one],fun h => by rw [h,unitInterval.symm_zero]⟩
  cases a
  · change (unitInterval.symm t ≠ 0 ∧ unitInterval.symm t ≠ 1) ↔ _
    rw [ne_eq,ne_eq,h0,h1,and_comm]
  · rfl

/-- The end of a side, chosen by a truth value. -/
def tip (b : Bool) : I := if b then 1 else 0

lemma toward_tip (a b : Bool) : toward a (tip b) = tip (!(a ^^ b)) := by
  cases a <;> cases b <;> simp [toward,tip]

private lemma turned : ∀ b p q : Bool, (b ^^ (p ^^ q)) = !(q ^^ !(p ^^ b)) := by decide

lemma tip_inj {a b : Bool} (h : tip a = tip b) : a = b := by
  cases a <;> cases b <;> simp_all [tip]

lemma tip_or {t : I} (h : ¬ (t ≠ 0 ∧ t ≠ 1)) : ∃ b, t = tip b := by
  by_cases z : t = 0
  · exact ⟨false,z⟩
  · exact ⟨true,by_contra fun o => h ⟨z,o⟩⟩

variable (W : List Word)

/-- A side of a polygon with one of its ends. -/
abbrev Spot := Slice W × Bool

def rimAt (f : Slice W) (s : I) : Fin W.length × D := (f.1,side (W.get f.1).length f.2 s)
def spotPoint (x : Spot W) : Fin W.length × D := rimAt W x.1 (tip x.2)
/-- The vertex at an end of a side. -/
def place (x : Spot W) : Pasted W := Quot.mk _ (spotPoint W x)
/-- The vertex where a side starts. -/
def nook (f : Slice W) : Pasted W := place W (f,false)

/-- Ends that meet at once: at a corner of a polygon, or on two sides with the same label. -/
inductive Beside : Spot W → Spot W → Prop
  | turn (f) : Beside (f,true) (follow W f,false)
  | glue {f g} (b) (h : (letter W f).label = (letter W g).label) :
      Beside (f,b) (g,b ^^ ((letter W f).along ^^ (letter W g).along))

variable {W}

lemma rimAt_same {f g : Slice W} {s t : I} (h : rimAt W f s = rimAt W g t) :
    (f = g ∧ s = t) ∨ (s = 1 ∧ t = 0 ∧ follow W f = g) ∨ (s = 0 ∧ t = 1 ∧ follow W g = f) := by
  obtain ⟨j,i⟩ := f
  obtain ⟨k,l⟩ := g
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  change j = k at h1
  subst h1
  rcases rim_same i.isLt l.isLt h2 with ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact .inl ⟨congrArg (Sigma.mk j) (Fin.ext a),b⟩
  · exact .inr (.inl ⟨a,b,congrArg (Sigma.mk j) (Fin.ext c)⟩)
  · exact .inr (.inr ⟨a,b,congrArg (Sigma.mk j) (Fin.ext c)⟩)

lemma rimAt_follow (f : Slice W) : rimAt W f 1 = rimAt W (follow W f) 0 := by
  refine Prod.ext rfl ?_
  change side _ _ 1 = side _ _ 0
  have h := ray_next f.2.isLt 1
  rw [ray_one,ray_one] at h
  refine (show side _ _ 1 = post _ ((f.2.val:ℝ)+1) from rfl).trans (h.trans ?_)
  change post _ _ = post _ (_+(0:ℝ))
  rw [add_zero]
  rfl

lemma pairing_iff {x y : Fin W.length × D} : pairing W x y ↔ ∃ f g t,
    (letter W f).label = (letter W g).label ∧ x = rimAt W f (toward (letter W f).along t) ∧
      y = rimAt W g (toward (letter W g).along t) := by
  have lift {x : Fin W.length × D} {c t} (h : Marks (W.get x.1) x.2 c t) : ∃ f : Slice W,
      (letter W f).label = c ∧ x = rimAt W f (toward (letter W f).along t) := by
    obtain ⟨j,z⟩ := x
    obtain ⟨i,b,hi,hz⟩ := h
    obtain ⟨n,hn⟩ := List.getElem?_eq_some_iff.mp hi
    have hb : (letter W ⟨j,i,n⟩).along = b := congrArg Mark.along hn
    exact ⟨⟨j,i,n⟩,congrArg Mark.label hn,Prod.ext rfl (by rw [hb]; exact hz)⟩
  constructor
  · rintro ⟨c,t,hx,hy⟩
    obtain ⟨f,hf,ef⟩ := lift hx
    obtain ⟨g,hg,eg⟩ := lift hy
    exact ⟨f,g,t,hf.trans hg.symm,ef,eg⟩
  · rintro ⟨f,g,t,h,rfl,rfl⟩
    exact ⟨_,t,⟨f.2,_,letter_at W f,rfl⟩,⟨g.2,_,h ▸ letter_at W g,rfl⟩⟩

lemma pairing_symm {x y : Fin W.length × D} (h : pairing W x y) : pairing W y x := by
  obtain ⟨c,t,a,b⟩ := h
  exact ⟨c,t,b,a⟩

/-- A set-valued label that can only grow along a pasted pair is constant on pasted points. -/
lemma label_const {A : Type*} (P : Fin W.length × D → Set A) (h : ∀ x y, pairing W x y → P x ⊆ P y)
    {x y} (e : (Quot.mk (pairing W) x) = Quot.mk _ y) : P x = P y :=
  congrArg (Quot.lift P fun _ _ r => (h _ _ r).antisymm (h _ _ (pairing_symm r))) e

lemma side_norm (N i : ℕ) (t : I) : ‖(side N i t).val‖ = 1 := by
  rw [side,← ray_one]
  exact ray_norm _ _ _

lemma inner_apart {x y : Fin W.length × D} (hx : ‖x.2.val‖ < 1)
    (e : (Quot.mk (pairing W) x) = Quot.mk _ y) : x = y := by
  have := label_const (fun x => {y | y = x ∧ ‖x.2.val‖ < 1}) (fun x y r z hz => by
    obtain ⟨f,g,t,_,rfl,_⟩ := pairing_iff.mp r
    exact absurd hz.2 (side_norm _ _ _).not_lt) e
  exact (this.le ⟨rfl,hx⟩).1

lemma edge_apart {f : Slice W} {s : I} (hs : s ≠ 0 ∧ s ≠ 1) {y : Fin W.length × D}
    (e : (Quot.mk (pairing W) (rimAt W f s)) = Quot.mk _ y) : ∃ g, (letter W f).label = (letter W g).label ∧
      y = rimAt W g (toward (letter W g).along (toward (letter W f).along s)) := by
  have := label_const (A := ℕ × I) (fun x => {p | ∃ f s, x = rimAt W f s ∧ (s ≠ 0 ∧ s ≠ 1) ∧
      p = ((letter W f).label,toward (letter W f).along s)}) (fun x y r p hp => by
    obtain ⟨f,g,t,h,rfl,rfl⟩ := pairing_iff.mp r
    obtain ⟨f',s,hf,hs,rfl⟩ := hp
    obtain ⟨rfl,rfl⟩ : f = f' ∧ _ = s := by
      rcases rimAt_same hf with a | ⟨_,b,_⟩ | ⟨_,b,_⟩
      exacts [a,absurd b hs.1,absurd b hs.2]
    refine ⟨g,_,rfl,(toward_inner _ _).mpr ((toward_inner _ _).mp hs),?_⟩
    rw [toward_twice,toward_twice,h]) e
  obtain ⟨g,t,hg,_,ht⟩ := this.le ⟨f,s,rfl,hs,rfl⟩
  obtain ⟨a,b⟩ := Prod.mk.inj ht
  exact ⟨g,a,by rw [hg,b,toward_twice]⟩

lemma spot_same {x : Spot W} {f : Slice W} {s : I} (h : rimAt W f s = spotPoint W x) :
    ∃ b, s = tip b ∧ Quot.mk (Beside W) x = Quot.mk _ (f,b) := by
  obtain ⟨g,b⟩ := x
  rcases rimAt_same h with ⟨rfl,a⟩ | ⟨a,b',rfl⟩ | ⟨a,b',rfl⟩
  · exact ⟨b,a,rfl⟩
  · obtain rfl : b = false := tip_inj b'
    exact ⟨true,a,(Quot.sound (.turn f)).symm⟩
  · obtain rfl : b = true := tip_inj b'
    exact ⟨false,a,Quot.sound (.turn g)⟩

lemma spot_apart {x : Spot W} {y : Fin W.length × D} (e : place W x = Quot.mk _ y) :
    ∃ x', y = spotPoint W x' ∧ Quot.mk (Beside W) x = Quot.mk _ x' := by
  have := label_const (A := Quot (Beside W)) (fun y => {q | ∃ x', y = spotPoint W x' ∧ q = Quot.mk _ x'})
      (fun x y r p hp => by
    obtain ⟨f,g,t,h,rfl,rfl⟩ := pairing_iff.mp r
    obtain ⟨x',hx,rfl⟩ := hp
    obtain ⟨b,hb,q⟩ := spot_same hx
    refine ⟨_,?_,q.trans (Quot.sound (.glue b h))⟩
    rw [← toward_twice (letter W f).along t,hb,toward_tip,toward_tip]
    exact congrArg (fun b => rimAt W g (tip b)) (turned _ _ _).symm) e
  exact this.le ⟨x,rfl,rfl⟩

/-- Ends of sides give the same vertex exactly when a chain of immediate meetings links them. -/
theorem place_iff {x y : Spot W} : place W x = place W y ↔ Quot.mk (Beside W) x = Quot.mk _ y := by
  constructor
  · intro h
    obtain ⟨x',hx,q⟩ := spot_apart h
    obtain ⟨b,hb,q'⟩ := spot_same (x := x') (f := y.1) (s := tip y.2) hx
    obtain rfl := tip_inj hb
    exact q.trans q'
  · refine fun h => congrArg (Quot.lift (place W) ?_) h
    rintro _ _ (f | @⟨f,g,b,h⟩)
    · exact congrArg (Quot.mk _) (rimAt_follow f)
    · refine Quot.sound (pairing_iff.mpr ⟨f,g,toward (letter W f).along (tip b),h,?_,?_⟩)
      · rw [toward_twice]; rfl
      · rw [toward_tip,toward_tip]
        exact congrArg (fun b => rimAt W g (tip b)) (turned _ _ _)

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
