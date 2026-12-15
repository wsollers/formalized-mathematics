import Bridger.RealAnalysisConstructive.Chapter04.Endpoints
import Bridger.RealAnalysisConstructive.Chapter02.Singular
import Mathlib.Topology.Order.IntermediateValue

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Chapter02 Set

variable {A B K L M e d h : ℝ} {f g : ℝ → ℝ}

lemma fromBi (t : twoSided f A B) : UC f (Icc A B) := by
  obtain ⟨l,k,b⟩ := t
  apply exercise_4_1_4 (show 0 < max |l| |k| from
    (abs_pos.mpr b.pos.ne').trans_le (le_max_left _ _))
  exact p157_l10 fun _ i _ j o => ⟨b.lo i.1 o j.2,b.hi i.1 o j.2⟩

theorem p178_l08 (o : A ≤ B) (r : Bi f A B L K) :
    ∃ g, SectionOn f g A B (f A) (f B) ∧ UC g (Icc (f A) (f B)) := by
  obtain ⟨g,t,b⟩ := theorem_2_2_1 o r
  exact ⟨g,t,fromBi ⟨_,_,b⟩⟩

theorem theorem_4_2_30_counterexample :
    plateau (-3) = -2 ∧ plateau 0 = 0 ∧ plateau 1 = 1 ∧ PosSide plateau 1 ∧
    Lower plateau (-3) 0 0 ∧ Upper plateau (-3) 1 1 ∧
    ¬ ∃ g, SectionOn plateau g (-3) 1 (-2) 1 ∧ UC g (Icc (-2) 1) := by
  obtain ⟨a,b,c,p,l,u,_⟩ := theorem_2_2_8_counterexample
  refine ⟨a,b,c,p,l,u,?_⟩
  rintro ⟨g,s,v⟩
  obtain ⟨r,q,k⟩ := v 1 one_pos
  let t := min 1 (r/3)
  have i : 0 < t := lt_min one_pos (by positivity)
  have j : t ≤ 1 := min_le_left _ _
  have m : -1-t ∈ Icc (-2:ℝ) 1 := ⟨by linarith,by linarith⟩
  have n : -1+t ∈ Icc (-2:ℝ) 1 := ⟨by linarith,by linarith⟩
  have x := s.2 m
  have y := s.2 n
  have w := (abs_le.mp (k _ m _ n (by rw [abs_lt]; constructor <;>
    linarith [show t ≤ r/3 from min_le_right _ _]))).1
  unfold plateau at x y
  split_ifs at x y <;> linarith

def dropAtZero (x : ℝ) := if x < 0 then x+1 else x

theorem p178_l20_counterexample :
    dropAtZero (-2) = -1 ∧ dropAtZero 0 = 0 ∧ dropAtZero 2 = 2 ∧
    NegSide dropAtZero (-2) ∧ PosSide dropAtZero 2 ∧ Upper dropAtZero (-2) 2 1 ∧
    ¬ ∃ g, SectionOn dropAtZero g (-2) 2 (-1) 2 ∧ UC g (Icc (-1) 2) := by
  refine ⟨by norm_num [dropAtZero],by norm_num [dropAtZero],by norm_num [dropAtZero],?_,?_,?_,?_⟩
  · intro F i j; refine ⟨1,one_pos,?_⟩
    intro x y a b c; unfold dropAtZero; split_ifs <;> linarith
  · intro E i j; refine ⟨1,one_pos,?_⟩
    intro x y a b c; unfold dropAtZero; split_ifs <;> linarith
  · intro x y a b c; unfold dropAtZero; split_ifs <;> linarith
  · rintro ⟨g,s,v⟩
    have a := s.2 (show (-1:ℝ) ∈ Icc (-1) 2 by norm_num)
    have b := s.2 (show (2:ℝ) ∈ Icc (-1) 2 by norm_num)
    obtain ⟨z,i,w⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 2)
      (p156_l04.mp v).continuousOn (show (0:ℝ) ∈ Icc (g (-1)) (g 2) by
        unfold dropAtZero at a b; constructor <;> split_ifs at a b <;> linarith)
    have y := s.2 i
    rw [w,show dropAtZero 0 = 0 by norm_num [dropAtZero]] at y
    subst z
    obtain ⟨r,q,k⟩ := v 1 one_pos
    let t := min 1 (r/2)
    have l : 0 < t := lt_min one_pos (half_pos q)
    have u : -t ∈ Icc (-1:ℝ) 2 := ⟨by linarith [show t ≤ 1 from min_le_left _ _],by linarith⟩
    have x := s.2 u
    have near : |-t-0| < r := by
      rw [sub_zero,abs_neg,abs_of_pos l]
      linarith [show t ≤ r/2 from min_le_right _ _]
    have m := (abs_le.mp (k _ u 0 i near)).1
    unfold dropAtZero at x; split_ifs at x <;> linarith

def PreservesSign (f : ℝ → ℝ) (A B : ℝ) :=
  ∀ x ∈ Icc A B, (x ≤ 0 → f x ≤ 0) ∧ (0 ≤ x → 0 ≤ f x)

theorem p178_l20_corrected (a : A < 0) (b : 0 < B) (n : NegSide f A)
    (p : PosSide f B) (s : PreservesSign f A B) : StrictMonoOn f (Icc A B) := by
  have neg {x y : ℝ} (i : A ≤ x) (t : x < y) (j : y < 0) : f x < f y := by
    obtain ⟨l,k,r⟩ := n y (i.trans t.le) j
    exact sub_pos.mp ((mul_pos k (sub_pos.mpr t)).trans_le (r i t.le le_rfl))
  have pos {x y : ℝ} (i : 0 < x) (t : x < y) (j : y ≤ B) : f x < f y := by
    obtain ⟨l,k,r⟩ := p x i (t.le.trans j)
    exact sub_pos.mp ((mul_pos k (sub_pos.mpr t)).trans_le (r le_rfl t.le j))
  intro x i y j t
  rcases lt_or_ge y 0 with r|r
  · exact neg i.1 t r
  rcases lt_or_ge 0 x with u|u
  · exact pos u t j.2
  rcases u.eq_or_lt with v|v
  · have w : 0 < y := by linarith
    exact ((s x i).1 u).trans_lt (((s (y/2) ⟨by linarith,by linarith [j.2]⟩).2
      (by linarith)).trans_lt (pos (half_pos w) (half_lt_self w) j.2))
  · exact (neg i.1 (show x < x/2 by linarith) (by linarith)).trans_le
      (((s (x/2) ⟨by linarith [i.1],by linarith⟩).1 (by linarith)).trans ((s y j).2 r))

theorem p178_l29 (a : A < 0) (b : 0 < B) (q : 0 < e) :
    ∃ t > 0, t < e ∧ A ≤ -t/2 ∧ t/2 ≤ B := by
  let t := min (e/2) (min (-A) B)
  have k : 0 < t := lt_min (half_pos q) (lt_min (neg_pos.mpr a) b)
  have i : t ≤ -A := (min_le_right _ _).trans (min_le_left _ _)
  have j : t ≤ B := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨t,k,(min_le_left _ _).trans_lt (half_lt_self q),by linarith,by linarith⟩

theorem p178_l42 (q : 0 < e) (a : A ≤ -e/2) (b : e/2 ≤ B)
    (l : Lower f A (-e/6) L) (r : Lower f (e/6) B M) :
    let h := min (L*e/6) (M*e/6)
    h ≤ f (-e/6)-f (-e/3) ∧ h ≤ f (-e/3)-f (-e/2) ∧
    h ≤ f (e/2)-f (e/3) ∧ h ≤ f (e/3)-f (e/6) := by
  have x := min_le_left (L*e/6) (M*e/6)
  have y := min_le_right (L*e/6) (M*e/6)
  exact ⟨x.trans (by linarith [l (show A ≤ -e/3 by linarith) (by linarith : -e/3 ≤ -e/6) le_rfl]),
    x.trans (by linarith [l a (by linarith : -e/2 ≤ -e/3) (by linarith)]),
    y.trans (by linarith [r (by linarith : e/6 ≤ e/3) (by linarith) b]),
    y.trans (by linarith [r le_rfl (by linarith : e/6 ≤ e/3) (by linarith)])⟩

theorem p179_l60 {l u v w t m z y : ℝ} (q : 0 < h) (j : h ≤ u-l)
    (k : h ≤ v-u) (o : v ≤ w) (a : h ≤ t-w) (b : h ≤ m-t) (s : |z-y| < h/2) :
    (z ≤ v ∧ y ≤ v) ∨ (w ≤ z ∧ w ≤ y) ∨ (z ∈ Icc l m ∧ y ∈ Icc l m) := by
  obtain ⟨i,i'⟩ := abs_lt.mp s
  obtain ⟨c,r⟩ := epsilonTri t z (half_pos q)
  cases c with
  | right =>
    change t < z at r; exact .inr (.inl ⟨by linarith,by linarith⟩)
  | center =>
    change |z-t| < h/2 at r; obtain ⟨r₁,r₂⟩ := abs_lt.mp r
    exact .inr (.inr ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
  | left =>
    change z < t at r
    obtain ⟨c',r'⟩ := epsilonTri u z (half_pos q)
    cases c' with
    | left =>
      change z < u at r'; exact .inl ⟨by linarith,by linarith⟩
    | center =>
      change |z-u| < h/2 at r'; obtain ⟨r₁,r₂⟩ := abs_lt.mp r'
      exact .inr (.inr ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
    | right =>
      change u < z at r'
      exact .inr (.inr ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)

theorem p179_l09 (o : StrictMonoOn f (Icc A B)) (s : SectionOn f g A B (f A) (f B))
    (k : 0 < K) (u : Upper f A B K) (n : NegSide f A) (p : PosSide f B)
    (q : 0 < e) (a : A ≤ -e/2) (b : e/2 ≤ B) :
    UC g (Icc (f A) (f (-e/6))) ∧ UC g (Icc (f (e/6)) (f B)) := by
  have i : -e/6 ∈ Icc A B := ⟨by linarith,by linarith⟩
  have j : e/6 ∈ Icc A B := ⟨by linarith,by linarith⟩
  have l : Icc (f A) (f (-e/6)) ⊆ Icc (f A) (f B) :=
    Icc_subset_Icc le_rfl (o.monotoneOn i ⟨by linarith,le_rfl⟩ i.2)
  have r : Icc (f (e/6)) (f B) ⊆ Icc (f A) (f B) :=
    Icc_subset_Icc (o.monotoneOn ⟨le_rfl,by linarith⟩ j j.1) le_rfl
  constructor
  · apply fromBi
    apply localBi (n _ i.1 (by linarith)) k (fun _ _ x y z => u x y (z.trans i.2))
    refine ⟨fun z t => ⟨(s.1 (l t)).1,(o.le_iff_le (s.1 (l t)) i).mp ?_⟩,fun _ t => s.2 (l t)⟩
    rw [s.2 (l t)]; exact t.2
  · apply fromBi
    apply localBi (p _ (by linarith) j.2) k (fun _ _ x y z => u (j.1.trans x) y z)
    refine ⟨fun z t => ⟨(o.le_iff_le j (s.1 (r t))).mp ?_,(s.1 (r t)).2⟩,fun _ t => s.2 (r t)⟩
    rw [s.2 (r t)]; exact t.1

theorem p179_l64_counterexample : min (2:ℝ) (1/2) < 2 := by norm_num

theorem p179_l64_corrected (o : StrictMonoOn f (Icc A B)) (s : SectionOn f g A B (f A) (f B))
    (k : 0 < K) (u : Upper f A B K) (n : NegSide f A) (p : PosSide f B)
    (q : 0 < e) (a : A ≤ -e/2) (b : e/2 ≤ B) :
    ∃ d, Radius g (Icc (f A) (f B)) e d := by
  obtain ⟨L,t,l⟩ := n (-e/6) (by linarith) (by linarith)
  obtain ⟨M,v,r⟩ := p (e/6) (by linarith) (by linarith)
  let h := min (L*e/6) (M*e/6)
  have z : 0 < h := lt_min (by positivity) (by positivity)
  obtain ⟨j₁,j₂,j₃,j₄⟩ := p178_l42 q a b l r
  obtain ⟨x,y⟩ := p179_l09 o s k u n p q a b
  obtain ⟨d₁,t₁,w₁⟩ := x e q
  obtain ⟨d₂,t₂,w₂⟩ := y e q
  refine ⟨_,lt_min (lt_min t₁ t₂) (half_pos z),fun c i d j m => ?_⟩
  obtain ⟨m₁,m₂⟩ := lt_min_iff.mp m
  have order := o.monotoneOn (show -e/6 ∈ Icc A B from ⟨by linarith,by linarith⟩)
    (show e/6 ∈ Icc A B from ⟨by linarith,by linarith⟩) (by linarith)
  have center {w : ℝ} (i : w ∈ Icc (f A) (f B)) (j : w ∈ Icc (f (-e/2)) (f (e/2))) :
      -e/2 ≤ g w ∧ g w ≤ e/2 := by
    constructor
    · apply (o.le_iff_le ⟨a,by linarith⟩ (s.1 i)).mp; rw [s.2 i]; exact j.1
    · apply (o.le_iff_le (s.1 i) ⟨by linarith,b⟩).mp; rw [s.2 i]; exact j.2
  rcases p179_l60 z j₂ j₁ order j₄ j₃ m₂ with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact w₁ _ ⟨i.1,x⟩ _ ⟨j.1,y⟩ (lt_min_iff.mp m₁).1
  · exact w₂ _ ⟨x,i.2⟩ _ ⟨y,j.2⟩ (lt_min_iff.mp m₁).2
  · obtain ⟨l₁,r₁⟩ := center i x
    obtain ⟨l₂,r₂⟩ := center j y
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem theorem_4_2_30_corrected (a : A < 0) (b : 0 < B) (e₀ : f 0 = 0)
    (n : NegSide f A) (p : PosSide f B) (k : 0 < K) (u : Upper f A B K)
    (w : PreservesSign f A B) :
    ∃ g, SectionOn f g A B (f A) (f B) ∧ UC g (Icc (f A) (f B)) := by
  obtain ⟨g,s,_⟩ := theorem_2_2_8_corrected a b e₀ n p k u w
  refine ⟨g,s,fun e q => ?_⟩
  obtain ⟨t,v,r,i,j⟩ := p178_l29 a b q
  obtain ⟨d,z,l⟩ := p179_l64_corrected (p178_l20_corrected a b n p w) s k u n p v i j
  exact ⟨d,z,fun x m y h t => (l x m y h t).trans r.le⟩

abbrev InverseUniform := @p178_l08
abbrev PlateauDisallowsSection := @theorem_4_2_30_counterexample
abbrev DownwardJump := @p178_l20_counterexample
abbrev SignedStrictIncrease := @p178_l20_corrected
abbrev FitCentralWindow := @p178_l29
abbrev FourVerticalGaps := @p178_l42
abbrev OuterInverseCuts := @p179_l09
abbrev TwoApproximateComparisons := @p179_l60
abbrev ReversedMinimum := @p179_l64_counterexample
abbrev InverseRadius := @p179_l64_corrected
abbrev UniformSignedInverse := @theorem_4_2_30_corrected
end
end Bridger.RealAnalysisConstructive.Chapter04
