import Bridger.RealAnalysisConstructive.Chapter02.Brackets

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set Chapter01

variable {A B L K a b z : ℝ} {f g : ℝ → ℝ}

def Step (f : ℝ → ℝ) (A B z : ℝ) :=
  ∀ a b, A ≤ a → a < b → b ≤ B → z ∈ Icc (f a) (f b) →
    ∃ J, Within J (a,b) ∧ Traps f z J ∧ span J ≤ (b-a)/2

theorem p091_l31 (cmp : ∀ m, f m ≤ z ∨ z ≤ f m) : Step f A B z := by
  intro a b _ o _ h
  rcases cmp (mid a b) with d|d
  · exact ⟨_,(p093_l04 o.le .right).1,
      ⟨show mid a b ≤ b by unfold mid; linarith,d,h.2⟩,(p093_l04 o.le .right).2.le⟩
  · exact ⟨_,(p093_l04 o.le .left).1,
      ⟨show a ≤ mid a b by unfold mid; linarith,h.1,d⟩,(p093_l04 o.le .left).2.le⟩

theorem p092_l46 (p : 0 < L) (h : Lower f A B L) (z : ℝ) :
    ∀ a b, A ≤ a → a < b → b ≤ B → z ∈ Icc (f a) (f b) →
      ∃ J, Within J (a,b) ∧ Traps f z J ∧ span J = (b-a)/2 := by
  intro a b u o v d
  obtain ⟨s,t⟩ := epsilonTri (f (mid a b)) z (p094_l28 h p u o v).2.2.2.2
  exact ⟨_,(p093_l04 o.le s).1,p095_l03 h p u o v d t,(p093_l04 o.le s).2⟩

structure Chain (f : ℝ → ℝ) (A B z : ℝ) where
  box : ℕ → Panel
  start : box 0 = (A,B)
  traps : ∀ n, Traps f z (box n)
  nestedStep : ∀ n, Within (box (n+1)) (box n)
  shrink : ∀ n, span (box (n+1)) ≤ span (box n)/2

lemma iterateCuts (o : A ≤ B) (t : z ∈ Icc (f A) (f B)) (exactCut : Prop)
    (tag : Panel → Prop) (initial : tag (A,B))
    (cut : ∀ a b, A ≤ a → a ≤ b → b ≤ B → z ∈ Icc (f a) (f b) → tag (a,b) →
      ∃ J, Within J (a,b) ∧ Traps f z J ∧ tag J ∧ span J ≤ (b-a)/2 ∧
        (exactCut → span J = (b-a)/2)) :
    ∃ c : Chain f A B z, ∀ n, exactCut →
      span (c.box (n+1)) = span (c.box n)/2 := by
  let T := {I : Panel // Within I (A,B) ∧ Traps f z I ∧ tag I}
  have advance (I : T) : ∃ J : T, Within J.val I.val ∧ span J.val ≤ span I.val/2 ∧
      (exactCut → span J.val = span I.val/2) := by
    obtain ⟨⟨a,b⟩,⟨l,r⟩,⟨u,v⟩,w⟩ := I
    obtain ⟨J,i,j,d,k,m⟩ := cut a b l u r v w
    exact ⟨⟨J,⟨le_trans l i.1,le_trans i.2 r⟩,j,d⟩,i,k,m⟩
  choose nextI hn using advance
  let seq : ℕ → T := fun n => nextI^[n] ⟨(A,B),⟨le_rfl,le_rfl⟩,⟨o,t⟩,initial⟩
  have eq (n : ℕ) : seq (n+1) = nextI (seq n) := Function.iterate_succ_apply' _ _ _
  refine ⟨⟨fun n => (seq n).val,rfl,fun n => (seq n).property.2.1,
    fun n => by rw [eq]; exact (hn (seq n)).1,
    fun n => by rw [eq]; exact (hn (seq n)).2.1⟩,?_⟩
  intro n h
  change span (seq (n+1)).val = span (seq n).val/2
  rw [eq]; exact (hn (seq n)).2.2 h

theorem p095_l17 (o : A ≤ B) (t : z ∈ Icc (f A) (f B)) (p : 0 < L) (l : Lower f A B L) :
    ∃ c : Chain f A B z, ∀ n, span (c.box n) = (B-A)/2^n := by
  have h := p092_l46 p l z
  obtain ⟨c,H⟩ := iterateCuts o t True (fun I => I.1 = I.2 ∨ I.1 < I.2) o.eq_or_lt (by
    intro a b u _ w r tag
    change a = b ∨ a < b at tag
    rcases tag with e|v
    · subst b
      exact ⟨(a,a),⟨le_rfl,le_rfl⟩,⟨le_rfl,r⟩,.inl rfl,by simp [span],by simp [span]⟩
    obtain ⟨J,i,j,k⟩ := h a b u v w r
    exact ⟨J,i,j,.inr (by unfold span at k; linarith),k.le,fun _ => k⟩)
  refine ⟨c,?_⟩
  intro n
  induction n with
  | zero => simp [c.start,span]
  | succ n ih => rw [H n trivial,ih,pow_succ]; ring

variable (c : Chain f A B z)

lemma Chain.nested {m n : ℕ} (h : m ≤ n) : Within (c.box n) (c.box m) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n _ ih => exact ⟨ih.1.trans (c.nestedStep n).1,(c.nestedStep n).2.trans ih.2⟩

lemma Chain.dom (n : ℕ) : Within (c.box n) (A,B) := by
  simpa only [c.start] using c.nested (Nat.zero_le n)

lemma Chain.rate (n : ℕ) : span (c.box n) ≤ (B-A)/2^n := by
  induction n with
  | zero => simp [c.start,span]
  | succ n ih =>
    apply (c.shrink n).trans
    calc
      _ ≤ ((B-A)/2^n)/2 := by linarith
      _ = _ := by rw [pow_succ]; ring

theorem p095_l18 : Fine (range c.box) ∧ Coherent (range c.box) := by
  constructor
  · intro e p
    have o : 0 ≤ B-A := sub_nonneg.mpr (by simpa [c.start] using (c.traps 0).1)
    obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (show 0 < e/(B-A+1) by positivity)
      (show (1:ℝ)/2 < 1 by norm_num)
    refine ⟨_,⟨n,rfl⟩,(c.rate n).trans_lt ?_⟩
    have r := (lt_div_iff₀ (by positivity : 0 < B-A+1)).mp k
    rw [div_pow,one_pow] at r
    rw [div_eq_inv_mul]
    rw [one_div] at r
    nlinarith [show 0 < ((2:ℝ)^n)⁻¹ by positivity]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases le_total i j with h|h
    · exact (c.nested h).1.trans (c.traps j).1
    · exact (c.traps i).1.trans (c.nested h).2

def Chain.answer := complete (range c.box) (p095_l18 c).1 (p095_l18 c).2

theorem p095_l21 (n : ℕ) : val c.answer ∈ Icc (c.box n).1 (c.box n).2 :=
  commonValue (p095_l18 c).1 (p095_l18 c).2 _ ⟨n,rfl⟩

theorem p095_l23 (k : 0 < K) (h : Upper f A B K) (l : leftLip f A B) (n : ℕ) :
    f (val c.answer) ∈ Icc (f (c.box n).1) (f (c.box n).2) ∧
      f (c.box n).2 - f (c.box n).1 ≤ K*(B-A)/2^n := by
  obtain ⟨i,j⟩ := c.dom n
  obtain ⟨u,v⟩ := p095_l21 c n
  have m := (exercise_2_1_5 l).1
  have t : val c.answer ∈ Icc A B := ⟨i.trans u,v.trans j⟩
  exact ⟨⟨m ⟨i,u.trans t.2⟩ t u,m t ⟨t.1.trans v,j⟩ v⟩,
    (h i (u.trans v) j).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (c.rate n) k.le)⟩

theorem p095_l27 (k : 0 < K) (h : Upper f A B K) (n : ℕ) :
    |f (val c.answer)-z| ≤ K*span (c.box n) ∧ K*span (c.box n) ≤ K*(B-A)/2^n := by
  obtain ⟨u,v⟩ := p095_l21 c n
  obtain ⟨l,r⟩ := c.dom n
  obtain ⟨_,a,b⟩ := c.traps n
  have i := h l u (v.trans r)
  have j := h (l.trans u) v r
  refine ⟨abs_le.mpr ?_,by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (c.rate n) k.le⟩
  unfold span
  constructor <;> linarith [mul_le_mul_of_nonneg_left u k.le,mul_le_mul_of_nonneg_left v k.le]

theorem p095_l31 (k : 0 < K) (h : Upper f A B K) :
    val c.answer ∈ Icc A B ∧ f (val c.answer) = z := by
  refine ⟨by simpa [c.start] using p095_l21 c 0,?_⟩
  by_contra ne
  obtain ⟨_,⟨n,rfl⟩,w⟩ := (p095_l18 c).1 _ (div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) k)
  exact (p095_l27 c k h n).1.not_gt (by rw [mul_comm]; exact (lt_div_iff₀ k).mp w)

lemma assemble {C D : ℝ} (s : ∀ z ∈ Icc C D, ∃ x ∈ Icc A B, f x = z) :
    ∃ g, SectionOn f g A B C D := by
  classical
  choose x hx using (fun z : Icc C D => s z z.property)
  refine ⟨fun z => if h : z ∈ Icc C D then x ⟨z,h⟩ else A,?_,?_⟩
  · intro z h; dsimp only; rw [dif_pos h]; exact (hx ⟨z,h⟩).1
  · intro z h; dsimp only; rw [dif_pos h]; exact (hx ⟨z,h⟩).2

lemma inverseBounds {C D : ℝ} (h : Bi f A B L K) (s : SectionOn f g A B C D) :
    Bi g C D K⁻¹ L⁻¹ := by
  apply of_bounds (inv_pos.mpr h.top) (by simpa only [one_div] using one_div_le_one_div_of_le h.pos h.ord)
  intro x y a t b
  have X : x ∈ Icc C D := ⟨a,t.trans b⟩
  have Y : y ∈ Icc C D := ⟨a.trans t,b⟩
  have o : g x ≤ g y := by
    by_contra! d
    have q := h.strict (s.1 Y) (s.1 X) d
    rw [s.2 X,s.2 Y] at q; exact t.not_gt q
  have l := h.lo (s.1 X).1 o (s.1 Y).2
  have r := h.hi (s.1 X).1 o (s.1 Y).2
  rw [s.2 X,s.2 Y] at l r
  exact ⟨(inv_mul_le_iff₀ h.top).mpr r,(le_inv_mul_iff₀ h.pos).mpr l⟩

theorem theorem_2_2_1 (o : A ≤ B) (h : Bi f A B L K) :
    ∃ g, SectionOn f g A B (f A) (f B) ∧ Bi g (f A) (f B) K⁻¹ L⁻¹ := by
  have s : ∀ z ∈ Icc (f A) (f B), ∃ x ∈ Icc A B, f x = z := by
    intro z t
    obtain ⟨c,_⟩ := p095_l17 o t h.pos h.lo
    exact ⟨_,p095_l31 c h.top h.hi⟩
  obtain ⟨g,r⟩ := assemble s
  exact ⟨g,r,inverseBounds h r⟩

theorem corollary_2_2_3 (h : Bi f A B L K) (s : SectionOn f g A B (f A) (f B)) :
    Mutual f g A B := by
  have m : MapsTo f (Icc A B) (Icc (f A) (f B)) := by
    intro x t
    exact ⟨h.strict.monotoneOn ⟨le_rfl,t.1.trans t.2⟩ t t.1,
      h.strict.monotoneOn t ⟨t.1.trans t.2,le_rfl⟩ t.2⟩
  exact ⟨s,m,fun _ t => h.strict.injOn (s.1 (m t)) t (s.2 (m t))⟩

theorem p086_l22 (o : A ≤ B) (h : Bi f A B L K) (t : z ∈ Icc (f A) (f B)) :
    ∃! x, x ∈ Icc A B ∧ f x = z := by
  obtain ⟨g,s,_⟩ := theorem_2_2_1 o h
  exact ⟨g z,⟨s.1 t,s.2 t⟩,fun x r => h.strict.injOn r.1 (s.1 t) (r.2.trans (s.2 t).symm)⟩

theorem exercise_2_2_8 (o : A ≤ B) (h : Bi f A B L K) :
    ∃ g, Mutual f g A B ∧ Bi g (f A) (f B) K⁻¹ L⁻¹ := by
  have m : ∀ w ∈ Icc (f A) (f B), ∃ x ∈ Icc A B, f x = w := by
    intro w i
    obtain ⟨chain,_⟩ := p095_l17 o i h.pos h.lo
    exact ⟨_,p095_l31 chain h.top h.hi⟩
  obtain ⟨g,s⟩ := assemble m
  exact ⟨g,corollary_2_2_3 h s,inverseBounds h s⟩

theorem exercise_2_2_9 (o : A ≤ B) (k : K < 0) (l : L ≤ K)
    (u : Lower f A B L) (v : Upper f A B K) :
    Bi (fun x => -f x) A B (-K) (-L) ∧
    ∃ g, SectionOn f g A B (f B) (f A) ∧ Lower g (f B) (f A) K⁻¹ ∧ Upper g (f B) (f A) L⁻¹ := by
  have h : Bi (fun x => -f x) A B (-K) (-L) := by
    apply of_bounds (neg_pos.mpr k) (neg_le_neg l)
    intro x y a t b; constructor <;> linarith [u a t b,v a t b]
  obtain ⟨g,s,t⟩ := theorem_2_2_1 o h
  have aux {z : ℝ} (r : z ∈ Icc (f B) (f A)) : -z ∈ Icc (-f A) (-f B) :=
    ⟨neg_le_neg r.2,neg_le_neg r.1⟩
  refine ⟨h,fun x => g (-x),⟨fun _ i => s.1 (aux i),?_⟩,?_,?_⟩
  · intro x i; exact neg_injective (s.2 (aux i))
  · intro x y a b c
    have e := t.hi (neg_le_neg c) (neg_le_neg b) (neg_le_neg a)
    rw [inv_neg] at e; dsimp only; linarith
  · intro x y a b c
    have e := t.lo (neg_le_neg c) (neg_le_neg b) (neg_le_neg a)
    rw [inv_neg] at e; dsimp only; linarith

theorem theorem_2_2_4 (o : A ≤ B) (k : K < 0) (l : L ≤ K)
    (u : Lower f A B L) (v : Upper f A B K) :
    ∃ g, SectionOn f g A B (f B) (f A) ∧ Lower g (f B) (f A) K⁻¹ ∧ Upper g (f B) (f A) L⁻¹ :=
  (exercise_2_2_9 o k l u v).2

abbrev CrossingDiagram := @p086_l22
abbrev InvertIncreasing := @theorem_2_2_1
abbrev ExactComparisonCut := @p091_l31
abbrev RefineByComparison := @p092_l46
abbrev ExactDyadicWidth := @p095_l17
abbrev NestedCompleteness := @p095_l18
abbrev InverseEnclosure := @p095_l21
abbrev ImageEnclosure := @p095_l23
abbrev ImageAccuracy := @p095_l27
abbrev ExactTarget := @p095_l31
abbrev InverseSlopes := @inverseBounds
abbrev ReverseComposite := @corollary_2_2_3
abbrev InvertDecreasing := @theorem_2_2_4
abbrev ShortInversion := @exercise_2_2_8
abbrev NegatedInverse := @exercise_2_2_9

end
end Bridger.RealAnalysisConstructive.Chapter02
