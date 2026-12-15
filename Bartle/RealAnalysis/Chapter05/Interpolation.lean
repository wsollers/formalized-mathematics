import Bartle.RealAnalysis.Chapter05.Extension
import Mathlib.Order.Interval.Set.Infinite

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Topology
variable {A : Set ℝ} {a b d ε h : ℝ} {s g f : ℝ → ℝ}

abbrev p152_l53 (A : Set ℝ) (f g : ℝ → ℝ) (ε : ℝ) := ∀ x ∈ A, |f x-g x| < ε

def definition_5_4_9 (s : ℝ → ℝ) (A : Set ℝ) :=
  OrdConnected A ∧ ∃ J : Set (Set ℝ), J.Finite ∧ ⋃₀ J = A ∧
    ∀ I ∈ J, OrdConnected I ∧ ∃ c, ∀ x ∈ I, s x = c
abbrev Steps := definition_5_4_9

theorem stepFinite (t : Steps s A) : (s '' A).Finite := by
  obtain ⟨_,J,j,rfl,H⟩ := t
  choose! c C using fun I hi => (H I hi).2
  apply (j.image c).subset
  rintro _ ⟨x,⟨I,hI,hx⟩,rfl⟩
  exact ⟨I,hI,(C I hI x hx).symm⟩

theorem p153_l05 : Steps s A ↔ OrdConnected A ∧ (s '' A).Finite ∧
    ∀ y ∈ s '' A, ∃ J : Set (Set ℝ), J.Finite ∧ J.Nonempty ∧
      (∀ I ∈ J, OrdConnected I) ∧ ⋃₀ J = {x ∈ A | s x = y} := by
  constructor
  · intro t
    refine ⟨t.1,stepFinite t,fun y hy => ?_⟩
    obtain ⟨_,L,k,u,H⟩ := t
    let J := {I ∈ L | ∀ x ∈ I, s x = y}
    have e : ⋃₀ J = {x ∈ A | s x = y} := by
      rw [← u]
      ext x
      constructor
      · rintro ⟨I,i,hx⟩; exact ⟨⟨I,i.1,hx⟩,i.2 x hx⟩
      rintro ⟨⟨I,i,hx⟩,p⟩
      obtain ⟨c,hc⟩ := (H I i).2
      exact ⟨I,⟨i,fun z hz => (hc z hz).trans ((hc x hx).symm.trans p)⟩,hx⟩
    obtain ⟨x,hx,p⟩ := hy
    obtain ⟨I,i,_⟩ := (show x ∈ ⋃₀ J by rw [e]; exact ⟨hx,p⟩)
    exact ⟨J,k.subset (fun _ h => h.1),⟨I,i⟩,fun _ h => (H _ h.1).1,e⟩
  rintro ⟨a,t,H⟩
  choose! J j nonempty C E using H
  refine ⟨a,⋃ y ∈ s '' A, J y,t.biUnion j,?_,?_⟩
  · ext x
    simp only [mem_sUnion,mem_iUnion]
    constructor
    · rintro ⟨I,⟨y,hy,i⟩,hx⟩
      have e : x ∈ ⋃₀ J y := ⟨I,i,hx⟩
      rw [E y hy] at e
      exact e.1
    intro hx
    have hy := mem_image_of_mem s hx
    obtain ⟨I,i,e⟩ := (show x ∈ ⋃₀ J (s x) by rw [E _ hy]; exact ⟨hx,rfl⟩)
    exact ⟨I,⟨_,hy,i⟩,e⟩
  intro I h
  obtain ⟨y,hy,i⟩ := mem_iUnion₂.mp h
  refine ⟨C _ hy _ i,y,fun x hx => ?_⟩
  have e : x ∈ ⋃₀ J y := ⟨I,i,hx⟩
  rw [E y hy] at e
  exact e.2

def p153_l08 (x : ℝ) : ℝ :=
  if x < -1 then 0 else if x ≤ 0 then 1 else if x < 1/2 then 1/2 else
    if x < 1 then 3 else if x ≤ 3 then -2 else 2
theorem figure_5_4_3 : Steps p153_l08 (Icc (-2) 4) := by
  refine ⟨ordConnected_Icc,{Ico (-2) (-1),Icc (-1) 0,Ioo 0 (1/2),Ico (1/2) 1,Icc 1 3,Ioc 3 4},
    by simp,?_,?_⟩
  · ext x
    simp only [mem_sUnion,mem_insert_iff,mem_singleton_iff,exists_eq_or_imp,exists_eq_left,mem_Icc,
      mem_Ioo,mem_Ioc,mem_Ico]
    grind
  · intro I h
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨ordConnected_Ico,0,fun x hx => if_pos hx.2⟩
    · exact ⟨ordConnected_Icc,1,fun x hx => by simp [p153_l08,not_lt.mpr hx.1,hx.2]⟩
    · exact ⟨ordConnected_Ioo,1/2,fun x hx => by unfold p153_l08; simp only [mem_Ioo] at hx; grind⟩
    · exact ⟨ordConnected_Ico,3,fun x hx => by unfold p153_l08; simp only [mem_Ico] at hx; grind⟩
    · exact ⟨ordConnected_Icc,-2,fun x hx => by unfold p153_l08; simp only [mem_Icc] at hx; grind⟩
    · exact ⟨ordConnected_Ioc,2,fun x hx => by unfold p153_l08; simp only [mem_Ioc] at hx; grind⟩
theorem p154_l24 (t : Steps s A) (p : ContinuousOn s A) : (s '' A).Subsingleton := by
  have H := theorem_5_3_10 t.1 p
  intro x hx y hy
  exact le_antisymm (not_lt.mp fun h => Icc_infinite h ((stepFinite t).subset (H.out hy hx)))
    (not_lt.mp fun h => Icc_infinite h ((stepFinite t).subset (H.out hx hy)))
def definition_5_4_12 (g : ℝ → ℝ) (A : Set ℝ) :=
  OrdConnected A ∧ ∃ J : Set (Set ℝ), J.Finite ∧ ⋃₀ J = A ∧ J.PairwiseDisjoint id ∧
    ∀ I ∈ J, OrdConnected I ∧ ∃ m c : ℝ, ∀ x ∈ I, g x = m*x+c
theorem p154_l33 {L R : Set ℝ} {m n u v x : ℝ} (p : ContinuousOn g A) (i : L ⊆ A) (j : R ⊆ A)
    (l : EqOn g (fun t => m*t+u) L) (r : EqOn g (fun t => n*t+v) R)
    (hx : x ∈ A) (hl : x ∈ closure L) (hr : x ∈ closure R) : m*x+u = n*x+v := by
  have H {I : Set ℝ} {m c : ℝ} (k : I ⊆ A) (e : EqOn g (fun t => m*t+c) I) (h : x ∈ closure I) :
      g x = m*x+c := by
    haveI := mem_closure_iff_nhdsWithin_neBot.mp h
    exact tendsto_nhds_unique_of_eventuallyEq ((p x hx).mono k)
      (show ContinuousWithinAt (fun t => m*t+c) I x from
        (show Continuous (fun t : ℝ => m*t+c) by fun_prop).continuousWithinAt)
      (e.eventuallyEq_of_mem self_mem_nhdsWithin)
  exact (H i l hl).symm.trans (H j r hr)

abbrev knot (a h : ℝ) (i : ℕ) := a+i*h
abbrev cell (a h : ℝ) (i : ℕ) :=
  if i = 0 then Icc a (knot a h 1) else Ioc (knot a h i) (knot a h (i+1))
abbrev closedCell (a h : ℝ) (i : ℕ) := Icc (knot a h i) (knot a h (i+1))
abbrev chord (f : ℝ → ℝ) (l r x : ℝ) := f l+(x-l)/(r-l)*(f r-f l)
theorem cellIn (i : ℕ) : cell a h i ⊆ closedCell a h i := by
  by_cases e : i = 0
  · simp [e,cell,knot,closedCell]
  simpa [cell,e,closedCell] using (Ioc_subset_Icc_self (a := knot a h i) (b := knot a h (i+1)))
theorem knotMono (a : ℝ) (hh : 0 ≤ h) : Monotone (knot a h) := by
  intro i j e
  unfold knot
  gcongr

theorem p153_l35 (a : ℝ) (hh : 0 ≤ h) {m : ℕ} (hm : 0 < m) :
    let J := cell a h '' Iio m
    J.Finite ∧ ⋃₀ J = Icc a (knot a h m) ∧ J.PairwiseDisjoint id ∧
      ∀ i < m, OrdConnected (cell a h i) := by
  have le (i : ℕ) : a ≤ knot a h i := le_add_of_nonneg_right (by positivity)
  have D (i j : ℕ) (t : i < j) : Disjoint (cell a h i) (cell a h j) := by
    apply disjoint_left.mpr
    intro x hx hy
    rw [cell,if_neg (by omega : j ≠ 0)] at hy
    exact hy.1.not_ge (((cellIn i hx).2).trans (knotMono a hh t))
  refine ⟨(finite_Iio m).image _,?_,?_,fun i _ => by unfold cell; split <;> infer_instance⟩
  · ext x
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,hx⟩
      exact ⟨(le i).trans (cellIn i hx).1,(cellIn i hx).2.trans (knotMono a hh hi)⟩
    · intro hx
      have e : ∃ i : ℕ, x ≤ knot a h (i+1) := ⟨m-1,by simpa [Nat.sub_add_cancel hm] using hx.2⟩
      let i := Nat.find e
      have hi : i < m := by
        have : i ≤ m-1 := Nat.find_min' e (by simpa [Nat.sub_add_cancel hm] using hx.2 : x ≤ knot a h (m-1+1))
        omega
      have r : x ≤ knot a h (i+1) := Nat.find_spec e
      refine ⟨_,⟨i,hi,rfl⟩,?_⟩
      by_cases z : i = 0
      · rw [cell,if_pos z]; exact ⟨hx.1,by simpa [z] using r⟩
      rw [cell,if_neg z]
      exact ⟨lt_of_not_ge (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using
        (Nat.find_min e (show i-1 < i by omega))),r⟩
  · rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ n
    rcases lt_trichotomy i j with q|rfl|q
    · exact D i j q
    · exact (n rfl).elim
    · exact (D j i q).symm

theorem cellWidth (a h : ℝ) (i : ℕ) : knot a h (i+1)-knot a h i = h := by
  simp only [knot,Nat.cast_add,Nat.cast_one]; ring

theorem figure_5_4_5 (f : ℝ → ℝ) {l r x : ℝ} (hx : x ∈ Icc l r)
    (u : |f x-f l| < ε) (v : |f x-f r| < ε) :
    chord f l r l = f l ∧ chord f l r r = f r ∧ |f x-chord f l r x| < ε := by
  rcases hx.1.trans hx.2 |>.eq_or_lt with e|e
  · subst r; simpa [chord] using u
  have t : (x-l)/(r-l) ≤ 1 := div_le_one_of_le₀ (by linarith [hx.2]) (by linarith)
  have z := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr e.le)
  refine ⟨by simp [chord],by simp [chord,sub_ne_zero.mpr e.ne'],?_⟩
  rw [abs_lt] at u v ⊢
  unfold chord
  rcases le_total (f l) (f r) with k|k
  · constructor <;> nlinarith [mul_nonneg z (sub_nonneg.mpr k),
      mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr k)]
  · constructor <;> nlinarith [mul_nonneg z (sub_nonneg.mpr k),
      mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr k)]

abbrev MeshValues (a h : ℝ) (m : ℕ) (f s g : ℝ → ℝ) :=
  ∀ i < m, (∀ x ∈ cell a h i, s x = f (knot a h (i+1))) ∧
    EqOn g (chord f (knot a h i) (knot a h (i+1))) (closedCell a h i)

theorem figure_5_4_4 (a : ℝ) (hh : 0 ≤ h) (m : ℕ) (f : ℝ → ℝ) :
    ∃ s g, MeshValues a h m f s g ∧ ContinuousOn g (Icc a (knot a h m)) ∧
      g (knot a h m) = f (knot a h m) := by
  induction m with
  | zero => exact ⟨f,fun _ => f (knot a h 0),by simp [MeshValues],continuousOn_const,rfl⟩
  | succ m ih =>
    obtain ⟨s,g,H,p,q⟩ := ih
    let l := knot a h m
    let r := knot a h (m+1)
    have al : a ≤ l := le_add_of_nonneg_right (by positivity)
    have lr : l ≤ r := knotMono a hh (Nat.le_succ m)
    let S := fun x => if m = 0 ∨ l < x then f r else s x
    let G := fun x => if x ≤ l then g x else chord f l r x
    have L : EqOn G g (Icc a l) := fun x hx => if_pos hx.2
    have R : EqOn G (chord f l r) (Icc l r) := by
      intro x hx
      rcases hx.1.eq_or_lt with e|e
      · subst x; simp [G,chord,show g l = f l from q]
      exact if_neg e.not_ge
    have cover {i : ℕ} (hi : i < m) : closedCell a h i ⊆ Icc a l :=
      Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) (knotMono a hh hi)
    refine ⟨S,G,fun i hi => ?_,?_,?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with e|eq
      · exact ⟨fun x hx => (if_neg (by
          have k := (cover e (cellIn i hx)).2
          exact not_or.mpr ⟨by omega,k.not_gt⟩)).trans ((H i e).1 x hx),
          fun x hx => (L (cover e hx)).trans ((H i e).2 hx)⟩
      subst i
      refine ⟨fun x hx => if_pos ?_,R⟩
      by_cases z : m = 0
      · exact Or.inl z
      · rw [cell,if_neg z] at hx; exact Or.inr hx.1
    · rw [← Icc_union_Icc_eq_Icc al lr]
      have T : Continuous (chord f l r) := by unfold chord; fun_prop
      exact (p.congr L).union_of_isClosed (T.continuousOn.congr R) isClosed_Icc isClosed_Icc
    · change G r = f r
      rw [R (right_mem_Icc.mpr lr)]
      rcases lr.eq_or_lt with e|e
      · rw [e]; simp [chord]
      simp [chord,sub_ne_zero.mpr e.ne']

theorem corollary_5_4_11 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ s g, MeshValues a ((b-a)/m) m f s g ∧
      Steps s (Icc a b) ∧ p152_l53 (Icc a b) f s ε ∧
      definition_5_4_12 g (Icc a b) ∧ ContinuousOn g (Icc a b) ∧ p152_l53 (Icc a b) f g ε := by
  obtain ⟨d,hd,D⟩ := definition_5_4_1.mp (theorem_5_4_3 p) ε he
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/d)
  have M : 0 < (m:ℝ) := (div_nonneg (sub_nonneg.mpr l) hd.le).trans_lt hm
  have hm' : 0 < m := by exact_mod_cast M
  let h := (b-a)/m
  have H : 0 ≤ h := div_nonneg (sub_nonneg.mpr l) M.le
  have W : h < d := (div_lt_iff₀ M).mpr (by linarith [(div_lt_iff₀ hd).mp hm])
  have endpt : knot a h m = b := by unfold knot h; field_simp; ring
  obtain ⟨s,g,V,P,_⟩ := figure_5_4_4 a H m f
  obtain ⟨j,u,r,o⟩ := p153_l35 a H hm'
  rw [endpt] at P u
  have E (x : ℝ) (hx : x ∈ Icc a b) : |f x-s x| < ε ∧ |f x-g x| < ε := by
    have h' : x ∈ ⋃₀ (cell a h '' Iio m) := by rw [u]; exact hx
    obtain ⟨_,⟨i,hi,rfl⟩,e⟩ := h'
    have q := cellIn i e
    have t : closedCell a h i ⊆ Icc a b := Icc_subset_Icc (le_add_of_nonneg_right (by positivity))
      ((knotMono a H hi).trans_eq endpt)
    have w := cellWidth a h i
    have L := D x hx _ (t (left_mem_Icc.mpr (q.1.trans q.2))) (by rw [abs_lt]; constructor <;> linarith [q.1,q.2])
    have R := D x hx _ (t (right_mem_Icc.mpr (q.1.trans q.2))) (by rw [abs_lt]; constructor <;> linarith [q.1,q.2])
    rw [(V i hi).1 x e,(V i hi).2 q]
    exact ⟨R,(figure_5_4_5 f q L R).2.2⟩
  refine ⟨m,hm',s,g,V,⟨ordConnected_Icc,_,j,u,?_⟩,fun x hx => (E x hx).1,
    ⟨ordConnected_Icc,_,j,u,r,?_⟩,P,fun x hx => (E x hx).2⟩
  · rintro _ ⟨i,hi,rfl⟩; exact ⟨o i hi,_,(V i hi).1⟩
  · rintro _ ⟨i,hi,rfl⟩
    let x₀ := knot a h i
    let x₁ := knot a h (i+1)
    let k := (f x₁-f x₀)/(x₁-x₀)
    refine ⟨o i hi,k,f x₀-k*x₀,fun x hx => ?_⟩
    rw [(V i hi).2 (cellIn i hx)]
    unfold chord k x₀ x₁; ring

theorem theorem_5_4_10 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) (he : 0 < ε) :
    ∃ s, Steps s (Icc a b) ∧ p152_l53 (Icc a b) f s ε := by
  obtain ⟨_,_,s,_,_,H,e,_⟩ := corollary_5_4_11 l p he
  exact ⟨s,H,e⟩
theorem theorem_5_4_13 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) (he : 0 < ε) :
    ∃ g, definition_5_4_12 g (Icc a b) ∧ ContinuousOn g (Icc a b) ∧ p152_l53 (Icc a b) f g ε := by
  obtain ⟨_,_,_,g,_,_,_,t⟩ := corollary_5_4_11 l p he
  exact ⟨g,t⟩

abbrev StepFibers := @p153_l05
abbrev UniformError := @p152_l53
abbrev IntervalSteps := @definition_5_4_9
abbrev SixStepGraph := @p153_l08
abbrev SixStepPieces := @figure_5_4_3
abbrev ContinuousStepConstant := @p154_l24
abbrev AffinePieces := @definition_5_4_12
abbrev MatchingEnds := @p154_l33
abbrev EqualMesh := @p153_l35
abbrev ChordBand := @figure_5_4_5
abbrev EndpointStairs := @figure_5_4_4
abbrev UniformGrid := @corollary_5_4_11
abbrev ApproximateBySteps := @theorem_5_4_10
abbrev ApproximateByChords := @theorem_5_4_13

end
end Bartle.RealAnalysis.Chapter05
