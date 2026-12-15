import Bartle.RealAnalysis.Chapter05.FinePartitions

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set
variable {a b : ℝ} {f δ : ℝ → ℝ} {P : Panels}

theorem tagMax (p : Chain a b P) (v : ℝ → ℝ) : ∃ J ∈ P, ∀ I ∈ P, v I.tag ≤ v J.tag := by
  induction p with
  | single _ _ => simp
  | join _ _ l r =>
    obtain ⟨I,i,L⟩ := l
    obtain ⟨J,j,R⟩ := r
    rcases le_total (v I.tag) (v J.tag) with e|e
    · exact ⟨J,List.mem_append_right _ j,fun K h => (List.mem_append.mp h).elim
        (fun k => (L K k).trans e) (R K)⟩
    exact ⟨I,List.mem_append_left _ i,fun K h => (List.mem_append.mp h).elim
      (L K) (fun k => (R K k).trans e)⟩
theorem p159_l36 (p : ContinuousOn f (Icc a b)) : Bounded f (Icc a b) := by
  rcases lt_or_ge a b with l|l
  · obtain ⟨δ,h,H⟩ := p158_l16 (e := fun _ => 1) p (fun _ _ => zero_lt_one)
    obtain ⟨P,q,u⟩ := theorem_5_5_5 l h
    obtain ⟨J,j,K⟩ := tagMax q fun x => |f x|
    refine ⟨1+|f J.tag|,by positivity,fun x hx => ?_⟩
    obtain ⟨I,i,_,d⟩ := lemma_5_5_3 q u hx
    have e := H _ (tagIn q i) x hx (by linarith [h _ (tagIn q i)])
    linarith [K I i,abs_sub_le (f x) (f I.tag) 0,show |f x-0| = |f x| by simp,
      show |f I.tag-0| = |f I.tag| by simp]
  exact ⟨1+|f a|,by positivity,fun x hx => by rw [show x = a by linarith [hx.1,hx.2]]; linarith⟩
theorem maxByGauge (l : a ≤ b) (p : ContinuousOn f (Icc a b)) : HasMax f (Icc a b) := by
  rcases l.eq_or_lt with e|l
  · subst b; exact ⟨a,by simp,fun x hx => by simp at hx; simp [hx]⟩
  let M := sSup (f '' Icc a b)
  have ne := (nonempty_Icc.mpr l.le).image f
  obtain ⟨K,_,H⟩ := p159_l36 p
  have bd : BddAbove (f '' Icc a b) := by
    refine ⟨K,?_⟩; rintro _ ⟨x,hx,rfl⟩; exact (le_abs_self _).trans (H x hx)
  by_contra h
  have T (t : ℝ) (ht : t ∈ Icc a b) : f t < M := by
    apply lt_of_le_of_ne (le_csSup bd (mem_image_of_mem f ht))
    exact fun e => h ⟨t,ht,fun y hy => (le_csSup bd (mem_image_of_mem f hy)).trans_eq e.symm⟩
  obtain ⟨δ,d,D⟩ := p158_l16 (e := fun t => (M-f t)/2) p (fun t ht => half_pos (sub_pos.mpr (T t ht)))
  obtain ⟨P,q,u⟩ := theorem_5_5_5 l d
  obtain ⟨J,j,B⟩ := tagMax q f
  have m : M ≤ (M+f J.tag)/2 := by
    apply csSup_le ne
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨I,i,_,v⟩ := lemma_5_5_3 q u hx
    have k := D _ (tagIn q i) x hx (by linarith [d _ (tagIn q i)])
    linarith [(abs_lt.mp k).2,B I i]
  linarith [T _ (tagIn q j)]
theorem p159_l45 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) : HasMax f (Icc a b) ∧ HasMin f (Icc a b) := by
  obtain ⟨x,hx,H⟩ := maxByGauge l p.neg
  exact ⟨maxByGauge l p,x,hx,fun y hy => neg_le_neg_iff.mp (isMaxOn_iff.mp H y hy)⟩

theorem propagate {R : ℝ → ℝ → Prop} (p : Chain a b P) (tr : Transitive R)
    (e : ∀ I ∈ P, R I.l I.r) : R a b := by
  induction p with
  | single _ _ => exact e _ (List.mem_cons_self)
  | join _ _ l r =>
    exact tr (l (fun I i => e I (List.mem_append_left _ i)))
      (r (fun I i => e I (List.mem_append_right _ i)))
theorem p159_l58 (l : a ≤ b) (p : ContinuousOn f (Icc a b))
    (s : f a < 0 ∧ 0 < f b ∨ 0 < f a ∧ f b < 0) : ∃ x ∈ Ioo a b, f x = 0 := by
  have L : a < b := l.lt_of_ne (by rintro rfl; grind)
  by_contra h
  have z (t : ℝ) (ht : t ∈ Icc a b) : f t ≠ 0 := by
    intro e
    exact h ⟨t,⟨ht.1.lt_of_ne (by rintro rfl; grind),ht.2.lt_of_ne (by rintro rfl; grind)⟩,e⟩
  obtain ⟨δ,d,D⟩ := p158_l16 (e := fun t => |f t|) p (fun t ht => abs_pos.mpr (z t ht))
  obtain ⟨P,q,u⟩ := theorem_5_5_5 L d
  have e : f a < 0 ↔ f b < 0 := by
    apply propagate (R := fun x y => f x < 0 ↔ f y < 0) q (fun {_ _ _} i j => i.trans j)
    intro I hi
    have H (x : ℝ) (hx : x ∈ I.span) : f x < 0 ↔ f I.tag < 0 := by
      have w := inWindow.mp (u I hi hx)
      have k := abs_lt.mp (D _ (tagIn q hi) x ((panelIn q I hi).2.2 hx) (by linarith [d _ (tagIn q hi)]))
      rcases lt_or_ge (f I.tag) 0 with r|r
      · rw [abs_of_neg r] at k; exact iff_of_true (by linarith) r
      rw [abs_of_nonneg r] at k; exact iff_of_false (by linarith) r.not_gt
    exact (H _ (left_mem_Icc.mpr (panelIn q I hi).1.le)).trans
      (H _ (right_mem_Icc.mpr (panelIn q I hi).1.le)).symm
  grind
theorem p160_l07 (p : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) := by
  apply definition_5_4_1.mpr
  intro ε he
  rcases lt_or_ge a b with l|l
  · obtain ⟨δ,d,D⟩ := p158_l16 (e := fun _ => ε/2) p (fun _ _ => half_pos he)
    obtain ⟨P,q,u⟩ := theorem_5_5_5 l d
    obtain ⟨J,j,B⟩ := tagMax q (fun t => -δ t)
    refine ⟨δ J.tag,d _ (tagIn q j),fun x hx y hy k => ?_⟩
    obtain ⟨I,i,_,v⟩ := lemma_5_5_3 q u hx
    have t := D _ (tagIn q i)
    have X := t x hx (by linarith [d _ (tagIn q i)])
    have Y := t y hy (by linarith [B I i,abs_sub_le y x I.tag,abs_sub_comm x y])
    rw [abs_lt]; constructor <;> linarith [abs_lt.mp X,abs_lt.mp Y]
  exact ⟨1,zero_lt_one,fun x hx y hy _ => by
    rw [show x = y by linarith [hx.1,hx.2,hy.1,hy.2],sub_self,abs_zero]; exact he⟩

abbrev p161_l12 (f : ℝ → ℝ) (a b t : ℝ) :=
  ∃ r > 0, Bounded f (Icc a b ∩ Icc (t-r) (t+r))
theorem exercise_5_5_9 (h : ∀ t ∈ Icc a b, p161_l12 f a b t) : Bounded f (Icc a b) := by
  rcases lt_or_ge a b with l|l
  · unfold p161_l12 Bounded definition_5_3_1 at h
    choose! δ d K k H using h
    obtain ⟨P,q,u⟩ := theorem_5_5_5 l d
    obtain ⟨J,j,B⟩ := tagMax q K
    refine ⟨K J.tag,k _ (tagIn q j),fun x hx => ?_⟩
    obtain ⟨I,i,m,_⟩ := lemma_5_5_3 q u hx
    exact (H _ (tagIn q i) _ ⟨hx,u I i m⟩).trans (B I i)
  exact ⟨1+|f a|,by positivity,fun x hx => by rw [show x = a by linarith [hx.1,hx.2]]; linarith⟩
abbrev p161_l15 (f : ℝ → ℝ) (a b t : ℝ) :=
  ∃ r > 0, MonotoneOn f (Icc a b ∩ Icc (t-r) (t+r))
theorem exercise_5_5_10 (h : ∀ t ∈ Icc a b, p161_l15 f a b t) : MonotoneOn f (Icc a b) := by
  choose! δ d D using h
  intro x hx y hy l
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  have S : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  obtain ⟨P,q,u⟩ := theorem_5_5_5 l (δ := δ) (fun t ht => d t (S ht))
  apply propagate (R := fun x y => f x ≤ f y) q (fun {_ _ _} i j => i.trans j)
  intro I hi
  obtain ⟨m,_,e⟩ := panelIn q I hi
  have F := D _ (S (tagIn q hi))
  exact F ⟨S (e (left_mem_Icc.mpr m.le)),u I hi (left_mem_Icc.mpr m.le)⟩
    ⟨S (e (right_mem_Icc.mpr m.le)),u I hi (right_mem_Icc.mpr m.le)⟩ m.le

abbrev BoundedByTags := @p159_l36
abbrev ExtremaByTags := @p159_l45
abbrev RootByTags := @p159_l58
abbrev UniformByTags := @p160_l07
abbrev LocalBoundedWindow := @p161_l12
abbrev LocalBoundsGlobal := @exercise_5_5_9
abbrev LocalIncrease := @p161_l15
abbrev LocalIncreaseGlobal := @exercise_5_5_10

end
end Bartle.RealAnalysis.Chapter05
