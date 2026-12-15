import Bridger.RealAnalysisConstructive.Chapter02.Inverse

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set

variable {f g : ℝ → ℝ} {A B K a b z P Q : ℝ}

def PosSide (f : ℝ → ℝ) (B : ℝ) :=
  ∀ E, 0 < E → E ≤ B → leftLip f E B
def NegSide (f : ℝ → ℝ) (A : ℝ) :=
  ∀ F, A ≤ F → F < 0 → leftLip f A F

inductive Mark : ℝ → ℝ → Prop
  | neg {a b : ℝ} : a < b → b < 0 → Mark a b
  | pos {a b : ℝ} : 0 < a → a < b → Mark a b
  | left {a : ℝ} : a < 0 → Mark a 0
  | right {b : ℝ} : 0 < b → Mark 0 b
  | both {a b : ℝ} : a < 0 → 0 < b → Mark a b

lemma standardCut (h : leftLip f a b) (o : a < b) (d : z ∈ Icc (f a) (f b))
    (s : b < 0 ∨ 0 < a) :
    ∃ J, Within J (a,b) ∧ Traps f z J ∧ Mark J.1 J.2 ∧ span J ≤ (b-a)/2 := by
  obtain ⟨L,p,l⟩ := h
  obtain ⟨J,i,j,k⟩ := p092_l46 p l z a b le_rfl o le_rfl d
  have m : J.1 < J.2 := by unfold span at k; linarith
  exact ⟨J,i,j,s.elim (fun t => .neg m (i.2.trans_lt t)) (fun t => .pos (t.trans_le i.1) m),k.le⟩

lemma positiveCut (h : PosSide f B) (u : 0 < b) (v : b ≤ B) (d : z ≤ f b) :
    z < f (b/2) ∨ Traps f z (b/2,b) ∨ Traps f z (b/4,3*b/4) := by
  obtain ⟨L,p,l⟩ := h (b/4) (by linarith) (by linarith)
  obtain ⟨s,r⟩ := epsilonTri (f (b/2)) z (show 0 < L*b/4 by positivity)
  cases s with
  | left => exact .inl r
  | right => exact .inr (.inl ⟨show b/2 ≤ b by linarith,le_of_lt r,d⟩)
  | center =>
    have i := l le_rfl (show b/4 ≤ b/2 by linarith) (by linarith)
    have j := l (show b/4 ≤ b/2 by linarith) (show b/2 ≤ 3*b/4 by linarith) (by linarith)
    change |z-f (b/2)| < L*b/4 at r
    exact .inr (.inr ⟨show b/4 ≤ 3*b/4 by linarith,
      show f (b/4) ≤ z by linarith [(abs_lt.mp r).1],
      show z ≤ f (3*b/4) by linarith [(abs_lt.mp r).2]⟩)

lemma negativeCut (h : NegSide f A) (u : a < 0) (v : A ≤ a) (d : f a ≤ z) :
    f (a/2) < z ∨ Traps f z (a,a/2) ∨ Traps f z (3*a/4,a/4) := by
  obtain ⟨L,p,l⟩ := h (a/4) (by linarith) (by linarith)
  obtain ⟨s,r⟩ := epsilonTri (f (a/2)) z (show 0 < L*(-a)/4 by have := neg_pos.mpr u; positivity)
  cases s with
  | right => exact .inl r
  | left => exact .inr (.inl ⟨show a ≤ a/2 by linarith,d,le_of_lt r⟩)
  | center =>
    have i := l (show A ≤ 3*a/4 by linarith) (show 3*a/4 ≤ a/2 by linarith) (by linarith)
    have j := l (show A ≤ a/2 by linarith) (show a/2 ≤ a/4 by linarith) le_rfl
    change |z-f (a/2)| < L*(-a)/4 at r
    exact .inr (.inr ⟨show 3*a/4 ≤ a/4 by linarith,
      show f (3*a/4) ≤ z by linarith [(abs_lt.mp r).1],
      show z ≤ f (a/4) by linarith [(abs_lt.mp r).2]⟩)

theorem exercise_2_2_10 (n : NegSide f A) (p : PosSide f B) (u : A ≤ a) (v : b ≤ B)
    (d : z ∈ Icc (f a) (f b)) (mark : Mark a b) :
    ∃ J, Within J (a,b) ∧ Traps f z J ∧ Mark J.1 J.2 ∧ span J ≤ (b-a)/2 := by
  cases mark with
  | neg o r =>
    obtain ⟨L,k,h⟩ := n b (u.trans o.le) r
    exact standardCut ⟨L,k,fun _ _ i => h (u.trans i)⟩ o d (.inl r)
  | pos l o =>
    obtain ⟨L,k,h⟩ := p a l (o.le.trans v)
    exact standardCut ⟨L,k,fun _ _ i j m => h i j (m.trans v)⟩ o d (.inr l)
  | left l =>
    rcases negativeCut n l u d.1 with e|e|e
    · exact ⟨(a/2,0),⟨show a ≤ a/2 by linarith,le_rfl⟩,
        ⟨show a/2 ≤ 0 by linarith,e.le,d.2⟩,.left (show a/2 < 0 by linarith),by dsimp [span]; linarith⟩
    · refine ⟨(a,a/2),⟨?_,?_⟩,e,.neg ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith
    · refine ⟨(3*a/4,a/4),⟨?_,?_⟩,e,.neg ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith
  | right o =>
    rcases positiveCut p o v d.2 with j|j|j
    · exact ⟨(0,b/2),⟨le_rfl,show b/2 ≤ b by linarith⟩,
        ⟨show 0 ≤ b/2 by linarith,d.1,j.le⟩,.right (show 0 < b/2 by linarith),by dsimp [span]; linarith⟩
    · refine ⟨(b/2,b),⟨?_,?_⟩,j,.pos ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith
    · refine ⟨(b/4,3*b/4),⟨?_,?_⟩,j,.pos ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith
  | both l r =>
    rcases negativeCut n l u d.1 with e|e|e
    · rcases positiveCut p r v d.2 with j|j|j
      · refine ⟨(a/2,b/2),⟨?_,?_⟩,⟨?_,e.le,j.le⟩,.both ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith
      · refine ⟨(b/2,b),⟨?_,?_⟩,j,.pos ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith
      · refine ⟨(b/4,3*b/4),⟨?_,?_⟩,j,.pos ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith
    · refine ⟨(a,a/2),⟨?_,?_⟩,e,.neg ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith
    · refine ⟨(3*a/4,a/4),⟨?_,?_⟩,e,.neg ?_ ?_,?_⟩ <;> (try dsimp only [span]) <;> linarith

lemma localSection (o : A ≤ B) (initial : Mark A B) (n : NegSide f A) (p : PosSide f B)
    (k : 0 < K) (h : Upper f A B K) : ∃ g, SectionOn f g A B (f A) (f B) := by
  apply assemble
  intro z t
  obtain ⟨c,_⟩ := iterateCuts o t False (fun I => Mark I.1 I.2) initial (by
    intro a b u _ w r m
    obtain ⟨J,i,j,bm,e⟩ := exercise_2_2_10 n p u w r m
    exact ⟨J,i,j,bm,e,False.elim⟩)
  exact ⟨_,p095_l31 c k h⟩

lemma localBi (h : leftLip f A B) (k : 0 < K) (u : Upper f A B K)
    (r : SectionOn f g A B P Q) : twoSided g P Q := by
  obtain ⟨L,p,l⟩ := h
  have e : Bi f A B (min L K) K :=
    ⟨lt_min p k,min_le_right _ _,fun _ _ i j m =>
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr j)).trans (l i j m),u⟩
  exact ⟨_,_,inverseBounds e r⟩

lemma localRight (a : A ≤ 0) (b : 0 ≤ B) (p : PosSide f B) (k : 0 < K)
    (u : Upper f A B K) (e : f 0 = 0) (v : 0 < P) (w : P ≤ f B)
    (s : SectionOn f g 0 B P (f B)) : twoSided g P (f B) := by
  have m {z : ℝ} (t : z ∈ Icc P (f B)) : P/K ≤ g z := by
    apply (div_le_iff₀ k).mpr
    have h := u a (s.1 t).1 (s.1 t).2
    rw [s.2 t,e] at h; nlinarith [t.1]
  have i := m (left_mem_Icc.mpr w)
  have j := (s.1 (left_mem_Icc.mpr w)).2
  exact localBi (p _ (div_pos v k) (i.trans j)) k
    (fun _ _ x y z => u (a.trans ((div_pos v k).le.trans x)) y z)
    ⟨fun _ t => ⟨m t,(s.1 t).2⟩,s.2⟩

theorem theorem_2_2_7 (o : 0 ≤ B) (e : f 0 = 0) (d : 0 < f B) (p : PosSide f B)
    (k : 0 < K) (u : Upper f 0 B K) :
    ∃ g, SectionOn f g 0 B 0 (f B) ∧ ∀ P, 0 < P → P ≤ f B → twoSided g P (f B) := by
  have b : 0 < B := o.lt_of_ne (by intro t; rw [← t,e] at d; exact d.false)
  obtain ⟨g,s⟩ := localSection o (.right b) (fun _ a b => (b.not_ge a).elim) p k u
  rw [e] at s
  refine ⟨g,s,?_⟩
  intro P v w
  have sub : Icc P (f B) ⊆ Icc 0 (f B) := Icc_subset_Icc v.le le_rfl
  exact localRight le_rfl o p k u e v w ⟨fun _ t => s.1 (sub t),fun _ t => s.2 (sub t)⟩

theorem theorem_2_2_8_corrected (a : A < 0) (b : 0 < B) (e : f 0 = 0)
    (n : NegSide f A) (p : PosSide f B) (k : 0 < K) (u : Upper f A B K)
    (sign : ∀ x ∈ Icc A B, (x ≤ 0 → f x ≤ 0) ∧ (0 ≤ x → 0 ≤ f x)) :
    ∃ g, SectionOn f g A B (f A) (f B) ∧
      (∀ P, 0 < P → P ≤ f B → twoSided g P (f B)) ∧
      (∀ Q, f A ≤ Q → Q < 0 → twoSided g (f A) Q) := by
  obtain ⟨g,s⟩ := localSection (a.trans b).le (.both a b) n p k u
  have l := (sign A ⟨le_rfl,(a.trans b).le⟩).1 a.le
  have r := (sign B ⟨(a.trans b).le,le_rfl⟩).2 b.le
  refine ⟨g,s,?_,?_⟩
  · intro P v w
    have sub : Icc P (f B) ⊆ Icc (f A) (f B) := Icc_subset_Icc (l.trans v.le) le_rfl
    refine localRight a.le b.le p k u e v w ⟨?_,fun _ t => s.2 (sub t)⟩
    intro z t
    refine ⟨?_,(s.1 (sub t)).2⟩
    by_contra! d
    have h := (sign _ (s.1 (sub t))).1 d.le
    rw [s.2 (sub t)] at h; linarith [t.1]
  · intro Q v w
    have sub : Icc (f A) Q ⊆ Icc (f A) (f B) := Icc_subset_Icc le_rfl (w.le.trans r)
    have bound {z : ℝ} (t : z ∈ Icc (f A) Q) : g z ≤ Q/K := by
      have i := sub t
      have j : g z ≤ 0 := by
        by_contra! d
        have h := (sign _ (s.1 i)).2 d.le
        rw [s.2 i] at h; linarith [t.2]
      have h := u (s.1 i).1 j b.le
      rw [e,s.2 i] at h
      exact (le_div_iff₀ k).mpr (by nlinarith [t.2])
    have m := (s.1 (sub (right_mem_Icc.mpr v))).1.trans (bound (right_mem_Icc.mpr v))
    have q := div_neg_of_neg_of_pos w k
    exact localBi (n _ m q) k (fun _ _ i j t => u i j (t.trans (q.trans b).le))
      ⟨fun _ t => ⟨(s.1 (sub t)).1,bound t⟩,fun _ t => s.2 (sub t)⟩

theorem p097_l18 (a : A < 0) (b : 0 < B) (e : f 0 = 0)
    (n : NegSide f A) (p : PosSide f B) (k : 0 < K) (u : Upper f A B K) :
    ∃ g, SectionOn f g A B (f A) (f B) ∧
      (∀ P, 0 < P → P ≤ f B → twoSided g P (f B)) ∧
      (∀ Q, f A ≤ Q → Q < 0 → twoSided g (f A) Q) := by
  obtain ⟨r,R⟩ := localSection b.le (.right b) (fun _ i j => (j.not_ge i).elim) p k
    (fun _ _ i j m => u (a.le.trans i) j m)
  obtain ⟨l,L⟩ := localSection a.le (.left a) n (fun _ i j => (i.not_ge j).elim) k
    (fun _ _ i j m => u i j (m.trans b.le))
  rw [e] at L R
  let g := fun z : ℝ => if z < 0 then l z else r z
  have left {Q : ℝ} (w : Q < 0) : SectionOn f g A 0 (f A) Q := by
    have s : Icc (f A) Q ⊆ Icc (f A) 0 := Icc_subset_Icc le_rfl w.le
    constructor <;> intro x t <;> simp only [g,if_pos (lt_of_le_of_lt t.2 w)]
    · exact L.1 (s t)
    · exact L.2 (s t)
  have right : SectionOn f g 0 B 0 (f B) := by
    constructor <;> intro x t <;> simp only [g,if_neg (not_lt.mpr t.1)]
    · exact R.1 t
    · exact R.2 t
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · intro z t
    by_cases w : z < 0
    · obtain ⟨i,j⟩ := (left w).1 (right_mem_Icc.mpr t.1)
      exact ⟨i,j.trans b.le⟩
    · obtain ⟨i,j⟩ := right.1 (show z ∈ Icc 0 (f B) from ⟨le_of_not_gt w,t.2⟩)
      exact ⟨a.le.trans i,j⟩
  · intro z t
    by_cases w : z < 0
    · exact (left w).2 (right_mem_Icc.mpr t.1)
    · exact right.2 ⟨le_of_not_gt w,t.2⟩
  · intro P v w
    have sub : Icc P (f B) ⊆ Icc 0 (f B) := Icc_subset_Icc v.le le_rfl
    exact localRight a.le b.le p k u e v w ⟨fun _ t => right.1 (sub t),fun _ t => right.2 (sub t)⟩
  · intro Q v w
    have s := left w
    have bound {z : ℝ} (t : z ∈ Icc (f A) Q) : g z ≤ Q/K := by
      have h := u (s.1 t).1 (s.1 t).2 b.le
      rw [e,s.2 t] at h
      exact (le_div_iff₀ k).mpr (by nlinarith [t.2])
    have m := (s.1 (right_mem_Icc.mpr v)).1.trans (bound (right_mem_Icc.mpr v))
    have q := div_neg_of_neg_of_pos w k
    exact localBi (n _ m q) k (fun _ _ i j t => u i j (t.trans (q.trans b).le))
      ⟨fun _ t => ⟨(s.1 t).1,bound t⟩,s.2⟩

def plateau (x : ℝ) := if x ≤ -2 then x+1 else if x ≤ -1 then -1 else x

theorem theorem_2_2_8_counterexample :
    plateau (-3) = -2 ∧ plateau 0 = 0 ∧ plateau 1 = 1 ∧ PosSide plateau 1 ∧
    Lower plateau (-3) 0 0 ∧ Upper plateau (-3) 1 1 ∧
    ¬ ∃ g, SectionOn plateau g (-3) 1 (-2) 1 ∧ rightLip g (-2) (-1/2) := by
  refine ⟨by norm_num [plateau],by norm_num [plateau],by norm_num [plateau],?_,?_,?_,?_⟩
  · intro E p _; refine ⟨1,one_pos,?_⟩
    intro x y a t b; unfold plateau; split_ifs <;> linarith
  · intro x y a t b; unfold plateau; split_ifs <;> linarith
  · intro x y a t b; unfold plateau; split_ifs <;> linarith
  · rintro ⟨g,s,K,p,h⟩
    obtain ⟨t,l,r,m,_⟩ := tiny (by norm_num : (0:ℝ) < 1/2) (show 0 < 1/(2*K) by positivity)
    have j := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp m
    have X := s.2 (show -1-t ∈ Icc (-2:ℝ) 1 by constructor <;> linarith)
    have Y := s.2 (show -1+t ∈ Icc (-2:ℝ) 1 by constructor <;> linarith)
    have u : g (-1-t) < -2 := by unfold plateau at X; split_ifs at X <;> linarith
    have v : -1 < g (-1+t) := by unfold plateau at Y; split_ifs at Y <;> linarith
    have w := h (show -2 ≤ -1-t by linarith) (show -1-t ≤ -1+t by linarith) (by linarith)
    nlinarith

theorem p099_l14_counterexample (a L : ℝ) (u : a < 0) (p : 0 < L) : L*(a/4) < 0 :=
  mul_neg_of_pos_of_neg p (by linarith)

theorem p099_l14_corrected (a L : ℝ) (u : a < 0) (p : 0 < L) : 0 < L*(-a)/4 :=
  div_pos (mul_pos p (neg_pos.mpr u)) (by norm_num)

abbrev OneSidedInverse := @theorem_2_2_7
abbrev FlatNegativeInterval := @theorem_2_2_8_counterexample
abbrev ThroughZeroInverse := @theorem_2_2_8_corrected
abbrev SeparateBranches := @p097_l18
abbrev SingularRefinement := @exercise_2_2_10
abbrev NegativeTolerance := @p099_l14_counterexample
abbrev PositiveQuarter := @p099_l14_corrected

end
end Bridger.RealAnalysisConstructive.Chapter02
