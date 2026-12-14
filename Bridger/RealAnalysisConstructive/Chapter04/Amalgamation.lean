import Bridger.RealAnalysisConstructive.Chapter04.Extension

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Chapter01
variable {a b c d x : ℝ} {f g : ℝ → ℝ} {A B T : Set ℝ}

theorem p169_l03 (i : a ≤ c) (k : b ≤ d) :
    Icc a b ∩ Icc c d = Icc c b := by
  ext y
  exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨i.trans h.1,h.2⟩,h.1,h.2.trans k⟩⟩

def definition_4_2_17 (A B : Set ℝ) (x : ℝ) := (x ∈ A) ⊕' (x ∈ B)
theorem p169_l13 : Nonempty (definition_4_2_17 A B x) ↔ x ∈ A ∪ B := by
  constructor
  · rintro ⟨i|j⟩
    · exact .inl i
    · exact .inr j
  · rintro (i|j)
    · exact ⟨.inl i⟩
    · exact ⟨.inr j⟩

theorem remark_4_2_18 (P : ℕ → Bool) :
    let z := val (goldR P)
    z ∈ Icc (-1) 1 ∧
    (Nonempty (definition_4_2_17 (Icc (-1) 0) (Icc 0 1) z) ↔ z ≤ 0 ∨ 0 ≤ z) := by
  have h := p085_l20 P
  rw [realLe,valAbs,valEmbed] at h
  norm_num at h
  have i : val (goldR P) ∈ Icc (-1) 1 := abs_le.mp (h.trans (by norm_num))
  exact ⟨i,p169_l13.trans ⟨fun t => t.elim (fun u => .inl u.2) (fun u => .inr u.1),
    fun t => t.elim (fun u => .inl ⟨i.1,u⟩) (fun u => .inr ⟨u,i.2⟩)⟩⟩

theorem p169_l16_counterexample (x : ℝ) (i : x ∈ Icc (-1:ℝ) 1) :
    x ∈ Icc (-1:ℝ) 0 ∪ Icc 0 1 := by
  rcases le_total x 0 with t|t
  · exact .inl ⟨i.1,t⟩
  · exact .inr ⟨t,i.2⟩

def p169_l18 (f g : ℝ → ℝ) {A B : Set ℝ} {x : ℝ} : definition_4_2_17 A B x → ℝ
  | .inl _ => f x
  | .inr _ => g x

theorem p169_l19 (h : EqOn f g (A ∩ B)) (i j : definition_4_2_17 A B x) :
    p169_l18 f g i = p169_l18 f g j := by
  cases i with
  | inl a =>
    cases j with
    | inl => rfl
    | inr b => exact h ⟨a,b⟩
  | inr b =>
    cases j with
    | inl a => exact (h ⟨a,b⟩).symm
    | inr => rfl

theorem p169_l32 {s t : ℝ} (h : x ∈ Ioo s t) :
    s < (s+x)/2 ∧ (s+x)/2 < x ∧ x < (x+t)/2 ∧ (x+t)/2 < t := by
  obtain ⟨u,v⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem p169_l35 {s t : ℝ} (i : a ≤ b) (j : s ≤ t) :
    ¬ (Icc a b ∩ Icc s t).Nonempty ↔ t < a ∨ b < s := by
  constructor
  · intro h
    by_contra! k
    exact h ⟨max a s,⟨le_max_left _ _,max_le i k.2⟩,le_max_right _ _,max_le k.1 j⟩
  · rintro h ⟨x,⟨u,v⟩,l,r⟩; rcases h with p|p <;> linarith

lemma alternatives (h : a < b) (x : ℝ) : a < x ∨ x < b := by
  simpa only [realLt,Chapter02.name_val] using lemma_1_6_10
    (A := Chapter02.name a) (B := Chapter02.name b)
    (by simpa [realLt] using h) (Chapter02.name x)

theorem lemma_4_2_19 (meet : (Icc a b ∩ Icc c d).Nonempty) :
    DenseIn (Icc a b ∪ Icc c d) (Icc (min a c) (max b d)) := by
  obtain ⟨z,⟨i,j⟩,u,v⟩ := meet
  constructor
  · exact union_subset (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
      (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
  rintro s t ⟨p,⟨l,r⟩,m,n⟩
  have left (w : a < t) (q : s < b) : (Ioo s t ∩ (Icc a b ∪ Icc c d)).Nonempty := by
    let y := min (max a p) b
    exact ⟨y,⟨lt_min (lt_max_of_lt_right l) q,(min_le_left _ _).trans_lt (max_lt w r)⟩,
      .inl ⟨le_min (le_max_left _ _) (i.trans j),min_le_right _ _⟩⟩
  have right (w : c < t) (q : s < d) : (Ioo s t ∩ (Icc a b ∪ Icc c d)).Nonempty := by
    let y := min (max c p) d
    exact ⟨y,⟨lt_min (lt_max_of_lt_right l) q,(min_le_left _ _).trans_lt (max_lt w r)⟩,
      .inr ⟨le_min (le_max_left _ _) (u.trans v),min_le_right _ _⟩⟩
  rcases min_lt_iff.mp (m.trans_lt r) with w|w
  · rcases alternatives l b with q|q
    · exact left w q
    · exact right ((u.trans j).trans_lt (q.trans r))
        (l.trans_le ((le_max_iff.mp n).resolve_left q.not_ge))
  · rcases alternatives l d with q|q
    · exact right w q
    · exact left ((i.trans v).trans_lt (q.trans r)) (l.trans_le ((le_max_iff.mp n).resolve_right q.not_ge))

theorem remark_4_2_20_left (o : c ≤ b) (v : c ≤ d) :
    DenseIn (Iic b ∪ Icc c d) (Iic (max b d)) := by
  have k : Iic b ∪ Icc c d = Iic (max b d) := by
    ext x; simp only [mem_union,mem_Iic,mem_Icc,le_max_iff]
    exact ⟨fun h => h.imp id And.right,fun h => h.elim Or.inl (fun i =>
      (le_total x b).imp id (fun t => ⟨o.trans t,i⟩))⟩
  rw [k]; exact ⟨Subset.rfl,fun _ _ => id⟩
theorem remark_4_2_20_right (o : c ≤ b) (v : a ≤ b) :
    DenseIn (Icc a b ∪ Ici c) (Ici (min a c)) := by
  have k : Icc a b ∪ Ici c = Ici (min a c) := by
    ext x; simp only [mem_union,mem_Ici,mem_Icc,min_le_iff]
    exact ⟨fun h => h.imp And.left id,fun h => h.elim (fun i =>
      (le_total x c).imp (fun t => ⟨i,t.trans o⟩) id) Or.inr⟩
  rw [k]; exact ⟨Subset.rfl,fun _ _ => id⟩

def splice (f g : ℝ → ℝ) (b x : ℝ) := f (min x b)+g (max x b)-g b

theorem p170_l16 (k : f b = g b) :
    EqOn (splice f g b) f (Iic b) ∧ EqOn (splice f g b) g (Ici b) := by
  constructor
  · intro x (i : x ≤ b); simp [splice,min_eq_left i,max_eq_right i]
  · intro x (i : b ≤ x); simp [splice,min_eq_right i,max_eq_left i,k,add_comm]

theorem p170_l21 (u : UC f A) (v : UC g B)
    (l : MapsTo (fun x => min x b) T A) (r : MapsTo (fun x => max x b) T B) :
    UC (splice f g b) T := by
  intro e p
  obtain ⟨d,q,h⟩ := u _ (half_pos p)
  obtain ⟨s,t,k⟩ := v _ (half_pos p)
  refine ⟨min d s,lt_min q t,fun x i y j w => ?_⟩
  obtain ⟨m,n⟩ := lt_min_iff.mp w
  have a := h _ (l i) _ (l j) ((abs_min_sub_min_le_max x b y b).trans_lt
    (max_lt m (by simpa using q)))
  have c := k _ (r i) _ (r j) ((abs_max_sub_max_le_abs x y b).trans_lt n)
  unfold splice; rw [sub_sub_sub_cancel_right]
  exact (p159_l05 _ _ _ _).trans (by linarith)

def Glued (f g : ℝ → ℝ) (A B T : Set ℝ) :=
  ∃ H, UC H T ∧ EqOn H f A ∧ EqOn H g B ∧
    ∀ G, UC G T → EqOn G f A → EqOn G g B → EqOn G H T

lemma glueVia (extension : ∀ F, UC F (A ∪ B) → Extension F (A ∪ B) T)
    (p : A ⊆ Iic b) (q : B ⊆ Ici b) (k : f b = g b)
    (u : UC (splice f g b) (A ∪ B)) : Glued f g A B T := by
  obtain ⟨H,h,a,_,w⟩ := extension _ u
  have l := (p170_l16 k).1.mono p
  have r := (p170_l16 k).2.mono q
  refine ⟨H,h,(a.mono subset_union_left).trans l,(a.mono subset_union_right).trans r,?_⟩
  intro G v i j
  apply w _ v
  rintro x (z|z)
  · exact (i z).trans (l z).symm
  · exact (j z).trans (r z).symm

theorem p170_l13 (o : a ≤ b) (p : b ≤ c) :
    DenseIn (Icc a b ∪ Icc b c) (Icc a c) := by
  simpa [min_eq_left o,max_eq_right p] using lemma_4_2_19
    (show (Icc a b ∩ Icc b c).Nonempty from ⟨b,⟨o,le_rfl⟩,le_rfl,p⟩)

lemma spliceClosed (o : a ≤ b) (p : b ≤ c) (u : UC f (Icc a b)) (v : UC g (Icc b c)) :
    UC (splice f g b) (Icc a b ∪ Icc b c) :=
  restrictUC (p170_l21 (T := Icc a c) u v (fun _ i =>
    ⟨le_min i.1 o,min_le_right _ _⟩) (fun _ i => ⟨le_max_right _ _,max_le i.2 p⟩)) (p170_l13 o p).1

theorem proposition_4_2_21 (o : a ≤ b) (p : b ≤ c) (u : UC f (Icc a b)) (v : UC g (Icc b c))
    (k : f b = g b) : Glued f g (Icc a b) (Icc b c) (Icc a c) :=
  glueVia (fun _ h => theorem_4_2_11 h (p170_l13 o p)) (fun _ i => i.2) (fun _ i => i.1)
    k (spliceClosed o p u v)

theorem proposition_4_2_21_1 (o : a ≤ b) (p : b ≤ c) (u : UC f (Icc a b))
    (v : UC g (Icc b c)) : UC (splice f g b) (Icc a c) :=
  p170_l21 u v (fun _ i => ⟨le_min i.1 o,min_le_right _ _⟩)
    (fun _ i => ⟨le_max_right _ _,max_le i.2 p⟩)

theorem proposition_4_2_21_2 (k : f b = g b) : EqOn (splice f g b) f (Icc a b) :=
  (p170_l16 k).1.mono (fun _ i => i.2)

theorem proposition_4_2_21_3 (k : f b = g b) : EqOn (splice f g b) g (Icc b c) :=
  (p170_l16 k).2.mono (fun _ i => i.1)

theorem p170_l28 (i : a ≤ c) (j : c ≤ b) (k : b ≤ d) :
    DenseIn ((Icc a c ∪ Icc c b) ∪ Icc b d) (Icc a d) := by
  have l := p170_l13 i j
  have r := p170_l13 (i.trans j) k
  refine ⟨fun _ w => r.1 (Or.imp (fun i => l.1 i) id w),fun s t h => ?_⟩
  obtain ⟨x,u,v|v⟩ := r.2 s t h
  · obtain ⟨y,m,n⟩ := l.2 s t ⟨x,u,v⟩
    exact ⟨y,m,.inl n⟩
  · exact ⟨x,u,.inr v⟩

theorem exercise_4_2_3 (o : a ≤ b) (p : b ≤ c) (u : UC f (Icc a b)) (v : UC g (Icc b c))
    (k : f b = g b) : Glued f g (Icc a b) (Icc b c) (Icc a c) :=
  glueVia (fun _ h => p168_l20 h (p170_l13 o p)) (fun _ i => i.2) (fun _ i => i.1)
    k (spliceClosed o p u v)

theorem p170_l27 (i : a ≤ c) (j : c ≤ b) (k : b ≤ d) (u : UC f (Icc a b))
    (v : UC g (Icc c d)) (w : EqOn f g (Icc c b)) : Glued f g (Icc a b) (Icc c d) (Icc a d) := by
  obtain ⟨H,h,l,r,z⟩ := proposition_4_2_21 (i.trans j) k u
    (restrictUC v (Icc_subset_Icc j le_rfl)) (w ⟨j,le_rfl⟩)
  refine ⟨H,h,l,?_,fun G t m n => z G t m (n.mono (Icc_subset_Icc j le_rfl))⟩
  intro x a'
  rcases le_total x b with t|t
  · exact (l ⟨i.trans a'.1,t⟩).trans (w ⟨a'.1,t⟩)
  · exact r ⟨t,a'.2⟩

theorem remark_4_2_22 (u : UC f (Iic b)) (v : UC g (Ici b)) (k : f b = g b) :
    Glued f g (Iic b) (Ici b) univ := by
  have h : DenseIn (Iic b ∪ Ici b) univ := by
    apply proposition_4_2_8_31 (subset_univ _)
    intro x _ e p
    rcases alternatives (show x-e < x+e by linarith) b with i|i
    · exact ⟨min x b,.inl (min_le_right _ _),abs_lt.mpr
        ⟨by linarith [lt_min (show x-e < x by linarith) i],by linarith [min_le_left x b]⟩⟩
    · exact ⟨max x b,.inr (le_max_right _ _),abs_lt.mpr
        ⟨by linarith [le_max_left x b],by linarith [max_lt (show x < x+e by linarith) i]⟩⟩
  exact glueVia (fun _ t => theorem_4_2_11 t h) Subset.rfl Subset.rfl k
    (p170_l21 u v (fun _ _ => min_le_right _ _) (fun _ _ => le_max_right _ _))

theorem exercise_4_2_9 (u : UC f (Iic b)) (v : UC g (Ici b)) (k : f b = g b) :
    ∃! H, UC H univ ∧ EqOn H f (Iic b) ∧ EqOn H g (Ici b) := by
  obtain ⟨H,h,l,r,w⟩ := remark_4_2_22 u v k
  exact ⟨H,⟨h,l,r⟩,fun G t => funext fun _ => w G t.1 t.2.1 t.2.2 trivial⟩

theorem exercise_4_2_9_a (u : UC f (Iic b)) (v : UC g (Ici b)) :
    UC (splice f g b) univ :=
  p170_l21 u v (fun _ _ => min_le_right _ _) (fun _ _ => le_max_right _ _)
theorem exercise_4_2_9_b (k : f b = g b) : EqOn (splice f g b) f (Iic b) := (p170_l16 k).1
theorem exercise_4_2_9_c (k : f b = g b) : EqOn (splice f g b) g (Ici b) := (p170_l16 k).2

abbrev SharedPanel := @p169_l03
abbrev TaggedUnion := @definition_4_2_17
abbrev EvaluateUnionTag := @p169_l18
abbrev IndependentUnionValue := @p169_l19
abbrev UnionErasure := @p169_l13
abbrev GoldbachWeakSign := @remark_4_2_18
abbrev ExternalUnionComparison := @p169_l16_counterexample
abbrev SmallerClosedInterval := @p169_l32
abbrev DisjointnessComparison := @p169_l35
abbrev UnionDenseInHull := @lemma_4_2_19
abbrev LeftUnboundedHull := @remark_4_2_20_left
abbrev RightUnboundedHull := @remark_4_2_20_right
abbrev SpliceRestrictions := @p170_l16
abbrev HalfToleranceSplice := @p170_l21
abbrev AdjacentUnionDense := @p170_l13
abbrev Amalgamation := @proposition_4_2_21
abbrev UniformClosedSplice := @proposition_4_2_21_1
abbrev LeftClosedSplice := @proposition_4_2_21_2
abbrev RightClosedSplice := @proposition_4_2_21_3
abbrev ThreePanelDensity := @p170_l28
abbrev SequentialAmalgamation := @exercise_4_2_3
abbrev OverlapAmalgamation := @p170_l27
abbrev JoinRays := @remark_4_2_22
abbrev UniqueGlobalSplice := @exercise_4_2_9
abbrev UniformRaySplice := @exercise_4_2_9_a
abbrev LeftRaySplice := @exercise_4_2_9_b
abbrev RightRaySplice := @exercise_4_2_9_c
end
end Bridger.RealAnalysisConstructive.Chapter04
