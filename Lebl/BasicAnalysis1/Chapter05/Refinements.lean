import Lebl.BasicAnalysis1.Chapter05.Partitions

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set
variable {a b c m M δ : ℝ} {f : ℝ → ℝ}

def Part.short (p : Part a b) (t δ : ℝ) := p.all fun x y => x < t → t < y → y-x ≤ δ
def Part.fine (p : Part a b) (δ : ℝ) := p.all fun x y => y-x < δ

theorem Part.short_zero (p : Part a b) (t : ℝ) : p.short t 0 ↔ p.avoids t := by
  induction p with
  | point => exact Iff.rfl
  | cell h => simp only [short,avoids,all]; grind
  | join _ _ l r => exact and_congr l r

theorem Part.fine_short (p : Part a b) (h : p.fine δ) (t : ℝ) : p.short t δ := by
  induction p with
  | point => trivial
  | cell => exact fun _ _ => le_of_lt h
  | join _ _ l r => exact ⟨l h.1,r h.2⟩

@[simp] theorem Part.joinL (p : Part a b) (q : Part b c) : (p.join q).L f = p.L f + q.L f := rfl
@[simp] theorem Part.joinU (p : Part a b) (q : Part b c) : (p.join q).U f = p.U f + q.U f := rfl

-- Inserting one cut changes each sum by at most range times crossing width.
theorem Part.cut (p : Part a b) (h : Bounds f a b m M) (hc : c ∈ Icc a b)
    (hd : 0 ≤ δ) (w : p.short c δ) :
    ∃ r : Part a c, ∃ s : Part c b,
      (∀ t, p.short t δ → r.short t δ ∧ s.short t δ) ∧
      p.L f ≤ r.L f + s.L f ∧ r.U f + s.U f ≤ p.U f ∧
      r.L f + s.L f ≤ p.L f + (M-m)*δ ∧ p.U f ≤ r.U f + s.U f + (M-m)*δ := by
  have e := h a (left_mem_Icc.mpr p.le)
  have z := mul_nonneg (sub_nonneg.mpr (e.1.trans e.2)) hd
  clear e
  induction p with
  | point x =>
    obtain rfl := le_antisymm hc.1 hc.2
    exact ⟨.point x,.point x,fun _ _ => ⟨trivial,trivial⟩,by simp [L,U,sum,z]⟩
  | @cell x y hxy =>
    rcases hc.1.eq_or_lt with eq|l
    · subst c
      exact ⟨.point x,.cell hxy,fun _ ht => ⟨trivial,ht⟩,by simp [L,U,sum,z]⟩
    rcases hc.2.eq_or_lt with eq|r
    · subst c
      exact ⟨.cell hxy,.point y,fun _ ht => ⟨ht,trivial⟩,by simp [L,U,sum,z]⟩
    let q := (cell l).join (cell r)
    have u := proposition_5_1_2 (Bd.localBounds ⟨m,M,h⟩) q
    have v := proposition_5_1_2 h q
    have i := proposition_5_1_2 h (cell hxy)
    have j := mul_le_mul_of_nonneg_left (w l r)
      (sub_nonneg.mpr ((h x ⟨le_rfl,hxy.le⟩).1.trans (h x ⟨le_rfl,hxy.le⟩).2))
    refine ⟨.cell l,.cell r,fun t ht => ⟨fun u v => ?_,fun u v => ?_⟩,u.1,u.2.2,?_,?_⟩
    · linarith [ht u (v.trans r)]
    · linarith [ht (l.trans u) v]
    · change q.L f ≤ _
      linarith [v.2.1,v.2.2,i.1]
    · change _ ≤ q.U f + _
      linarith [v.1,v.2.1,i.2.2]
  | @join x y z p q ih jh =>
    rcases le_total c y with l|r
    · obtain ⟨u,v,k,i,j,r,s⟩ := ih (h.sub le_rfl q.le) ⟨hc.1,l⟩ w.1
      refine ⟨u,v.join q,fun t ht => ⟨(k t ht.1).1,(k t ht.1).2,ht.2⟩,?_⟩
      simp only [joinL,joinU]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]
    · obtain ⟨u,v,k,i,j,l,s⟩ := jh (h.sub p.le le_rfl) ⟨r,hc.2⟩ w.2
      refine ⟨p.join u,v,fun t ht => ⟨⟨ht.1,(k t ht.2).1⟩,(k t ht.2).2⟩,?_⟩
      simp only [joinL,joinU]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

theorem Part.split (p : Part a b) (h : Bd f a b) (hc : c ∈ Icc a b) :
    ∃ r : Part a c, ∃ s : Part c b, p.L f ≤ r.L f + s.L f ∧ r.U f + s.U f ≤ p.U f := by
  obtain ⟨m,M,h⟩ := h
  obtain ⟨r,s,_,i,j,_⟩ := p.cut h hc (sub_nonneg.mpr p.le)
    (p.test fun _ _ x _ y _ _ => sub_le_sub y x)
  exact ⟨r,s,i,j⟩

theorem p184_l81 (p q : Part a b) (h : Bd f a b) : p.L f ≤ q.U f := by
  induction p with
  | point x =>
    obtain ⟨m,M,h⟩ := h
    obtain ⟨i,j,_⟩ := proposition_5_1_2 h q
    simpa [Part.L,Part.sum] using i.trans j
  | cell e =>
    obtain ⟨i,j,_⟩ := proposition_5_1_2 h.localBounds q
    exact i.trans j
  | join p r l u =>
    obtain ⟨s,t,i,j⟩ := q.split h ⟨p.le,r.le⟩
    exact (add_le_add (l s (h.sub le_rfl r.le)) (u t (h.sub p.le le_rfl))).trans j
abbrev ArbitraryLowerBelowArbitraryUpper := @p184_l81

theorem Part.compare (p : Part a b) (h : Bounds f a b m M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : Part a b) (δ : ℝ), 0 ≤ δ →
      (∀ t ∈ p.knots, q.short t δ) →
      p.L f ≤ q.L f + K*δ ∧ q.U f ≤ p.U f + K*δ := by
  induction p with
  | point x =>
    refine ⟨0,le_rfl,fun q _ _ _ => ?_⟩
    obtain ⟨i,_,j⟩ := proposition_5_1_2 h q
    simpa [L,U,sum] using And.intro i j
  | cell e =>
    refine ⟨0,le_rfl,fun q _ _ _ => ?_⟩
    obtain ⟨i,_,j⟩ := proposition_5_1_2 (Bd.localBounds ⟨m,M,h⟩) q
    simpa [L,U,sum] using And.intro i j
  | @join x y z p r l u =>
    obtain ⟨A,hA,l⟩ := l (h.sub le_rfl r.le)
    obtain ⟨B,hB,u⟩ := u (h.sub p.le le_rfl)
    have e := h y ⟨p.le,r.le⟩
    refine ⟨A+B+(M-m),by linarith [e.1,e.2],fun q d hd w => ?_⟩
    rw [join_knots] at w
    obtain ⟨s,t,k,_,_,i,j⟩ := q.cut h ⟨p.le,r.le⟩ hd
      (w y (.inl ⟨⟨p.le,le_rfl⟩,p.outside y (.inr le_rfl)⟩))
    obtain ⟨l₁,l₂⟩ := l s d hd fun v hv => (k v (w v (.inl hv))).1
    obtain ⟨u₁,u₂⟩ := u t d hd fun v hv => (k v (w v (.inr hv))).2
    rw [joinL,joinU]; constructor <;> linarith

theorem proposition_5_1_7 (h : Bd f a b) (p q : Part a b) (e : Refines p q) :
    p.L f ≤ q.L f ∧ q.U f ≤ p.U f := by
  obtain ⟨m,M,h⟩ := h
  obtain ⟨_,_,k⟩ := p.compare h
  simpa using k q 0 le_rfl fun t ht => (q.short_zero t).mpr (e ht).2
abbrev RefinementNarrowsSums := @proposition_5_1_7

theorem Part.knotsDetermine (p q : Part a b) (h : Bd f a b) (e : p.knots = q.knots) :
    p.L f = q.L f ∧ p.U f = q.U f := by
  obtain ⟨i,j⟩ := proposition_5_1_7 h p q e.subset
  obtain ⟨k,l⟩ := proposition_5_1_7 h q p e.symm.subset
  exact ⟨le_antisymm i k,le_antisymm l j⟩

theorem exercise_5_1_4 (h : Bd f a b) (p q : Part a b) (e : Refines p q) :
    q.U f ≤ p.U f := (proposition_5_1_7 h p q e).2
abbrev UpperSumUnderRefinement := @exercise_5_1_4

theorem proposition_5_1_8 (h : Bounds f a b m M) (e : a ≤ b) :
    m*(b-a) ≤ lower f a b ∧ lower f a b ≤ upper f a b ∧ upper f a b ≤ M*(b-a) := by
  have bnd : Bd f a b := ⟨m,M,h⟩
  let p := single e
  obtain ⟨l,_,r⟩ := proposition_5_1_2 h p
  obtain ⟨u,v⟩ := bnd.inside p
  refine ⟨l.trans u,csSup_le ⟨_,p,rfl⟩ ?_,v.trans r⟩
  rintro _ ⟨s,rfl⟩
  refine le_csInf ⟨_,p,rfl⟩ ?_
  rintro _ ⟨t,rfl⟩
  exact p184_l81 s t bnd
abbrev DarbouxIntegralBounds := @proposition_5_1_8

theorem Bd.order (h : Bd f a b) (e : a ≤ b) : lower f a b ≤ upper f a b := by
  obtain ⟨_,_,h⟩ := h
  exact (proposition_5_1_8 h e).2.1

end Lebl.BasicAnalysis1.Chapter05
