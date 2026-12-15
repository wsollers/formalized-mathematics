import Tao.Analysis1.Chapter11.Mesh

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical
variable {I J : Set ℝ} {P : Finset (Set ℝ)} {α f g : ℝ → ℝ} {a b t c : ℝ}

theorem Has.le_lower (h : Has α I g t) (B : Bound I f) (v : Below I g f) : t ≤ lower α I f := by
  rw [← h.low]
  apply (envelopes h.box h.pos h.bound).1.2
  rintro _ ⟨l,k,u,rfl⟩
  exact (envelopes h.box h.pos B).1.1 ⟨l,k,fun x m => (u x m).trans (v x m),rfl⟩

theorem Has.upper_le (h : Has α I g t) (B : Bound I f) (v : Below I f g) : upper α I f ≤ t := by
  rw [← h.high]
  apply (envelopes h.box h.pos h.bound).2.1.2
  rintro _ ⟨l,k,u,rfl⟩
  exact (envelopes h.box h.pos B).2.1.1 ⟨l,k,fun x m => (v x m).trans (u x m),rfl⟩

def fill (J : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := fun x => c + J.indicator (fun y => f y - c) x
theorem p304_l44 (i : Box I) (s : J ⊆ I) (h : PC J f) (c : ℝ) :
    PC I (fill J f c) ∧ pc id I (fill J f c) = pc id J f + c*(width I-width J) ∧
    ∀ x, fill J f c x = if x ∈ J then f x else c := by
  have u : PC J (f - fun _ => c) := h.op (pcC h.box c) (·-·)
  obtain ⟨v,k⟩ := pc_extend u i s id
  refine ⟨(pcC i c).op v (·+·),?_,fun x => ?_⟩
  · change pc id I ((fun _ => c) + J.indicator (f - fun _ => c)) = _
    rw [pc_add (pcC i c) v,k,pc_sub h (pcC h.box c),pcC_eq i,pcC_eq h.box]
    unfold width definition_11_1_8; ring
  by_cases m : x ∈ J <;> simp [fill,m]

theorem p305_l04 {M δ : ℝ} (e : Edges I a b) (B : ∀ x ∈ I, |f x| ≤ M)
    (d : 0 < δ) (u : δ < (b-a)/2) (h : RI (Icc (a+δ) (b-δ)) f t) :
    upper id I f - lower id I f ≤ (4*M+2)*δ := by
  let J := Icc (a+δ) (b-δ)
  have s : J ⊆ I := fun _ m => e.2.1 ⟨by linarith [m.1],by linarith [m.2]⟩
  obtain ⟨l,r,k,m,n⟩ := h.approx d
  obtain ⟨L,q,y⟩ := p304_l44 e.box s k.left (-M)
  obtain ⟨R,z,w⟩ := p304_l44 e.box s k.right M
  have v : Sandwich I f (fill J l (-M)) (fill J r M) := by
    refine ⟨L,R,?_,?_⟩
    · intro x j; rw [y]; split
      · exact k.lo _ ‹_›
      exact (abs_le.mp (B x j)).1
    intro x j; rw [w]; split
    · exact k.hi _ ‹_›
    exact (abs_le.mp (B x j)).2
  have a' : width I = b-a := e.value id
  have b' : width J = b-δ-(a+δ) := (edgeCC (by linarith)).value id
  obtain ⟨A,D⟩ := v.order (positiveId I)
  rw [q,a',b'] at A; rw [z,a',b'] at D
  dsimp [J] at *
  linarith
abbrev TwoEndStripError := @p305_l04
abbrev FillOutsideCore := @p304_l44

theorem exercise_11_6_1_hint (i : Box I) (B : Bound I f)
    (h : ∀ a b, a < b → Icc a b ⊆ I → RiemannIntegrable (Icc a b) f) :
    RiemannIntegrable I f := by
  rcases i.cases with s|⟨a,b,k,e⟩
  · exact ⟨_,remark_11_3_8 s f⟩
  refine ⟨_,i,positiveId I,B,rfl,le_antisymm (closeOrder ?_) (envelopes i (positiveId I) B).2.2⟩
  intro ε d
  obtain ⟨M,t,v⟩ := B.pos
  obtain ⟨η,l,r⟩ := exists_pos_mul_lt d (4*M+2)
  let δ := min η ((b-a)/4)
  have p : 0 < δ := lt_min l (by linarith)
  have q : δ < (b-a)/2 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨_,g⟩ := h (a+δ) (b-δ) (by linarith) (fun x m =>
    e.2.1 ⟨by linarith [m.1],by linarith [m.2]⟩)
  have A := mul_le_mul_of_nonneg_left (show δ ≤ η from min_le_left _ _)
    (show 0 ≤ 4*M+2 by linarith)
  linarith [p305_l04 e v p q g]
abbrev IntegrateFromClosedCores := @exercise_11_6_1_hint

theorem proposition_11_5_3 (i : Box I) (h : ContinuousOn f I) (B : Bound I f) :
    RiemannIntegrable I f :=
  exercise_11_6_1_hint i B fun _ _ _ s => corollary_11_5_2 (h.mono s)
abbrev IntegrateBoundedContinuous := @proposition_11_5_3

def definition_11_5_4 (I : Set ℝ) (f : ℝ → ℝ) :=
  ∃ P, Part I P ∧ ∀ J ∈ P, ContinuousOn f J
abbrev PiecewiseContinuous := definition_11_5_4

def brokenPower (x : ℝ) : ℝ := if x < 2 then x^2 else if x = 2 then 7 else x^3

theorem example_11_5_5 : ¬ ContinuousOn brokenPower (Icc 1 3) ∧
    PiecewiseContinuous (Icc 1 3) brokenPower := by
  constructor
  · intro h
    have m : (2:ℝ) ∈ Icc 1 3 := by norm_num
    obtain ⟨d,p,u⟩ := Chapter09.p260_l43 m (h 2 m) 1 one_pos
    let x := 2 - min (1/2) (d/2)
    have a : 1 < x := by dsimp [x]; linarith [min_le_left ((1:ℝ)/2) (d/2)]
    have b : x < 2 := sub_lt_self _ (lt_min (by norm_num) (by linarith))
    have e := u x ⟨⟨a.le,by linarith⟩,by dsimp [x]; linarith [min_le_right ((1:ℝ)/2) (d/2)],
      by linarith⟩
    simp [brokenPower,b] at e
    nlinarith [(abs_le.mp e).1]
  refine ⟨{Ico 1 2,{2},Ioc 2 3},?_,?_⟩
  · apply Part.flat boxCC <;> simp [boxCO,boxPt,boxOC] <;> grind
  simp only [Finset.forall_mem_insert,Finset.forall_mem_singleton]
  exact ⟨(continuousOn_id.pow 2).congr (fun x m => by simp [brokenPower,m.2]),
    continuousOn_singleton _ _,(continuousOn_id.pow 3).congr
      (fun x m => by simp [brokenPower,m.1.not_gt,m.1.ne'])⟩
abbrev BrokenPowersAtTwo := example_11_5_5

theorem exercise_11_5_1_hint (p : Part I P) (w : PositiveOn α I)
    (h : ∀ J ∈ P, StieltjesIntegrable α J f) : StieltjesIntegrable α I f := by
  have aux (Q : Finset (Set ℝ)) (s : Q ⊆ P) :
      StieltjesIntegrable α I (∑ J ∈ Q, J.indicator f) := by
    induction Q using Finset.induction_on with
    | empty => simpa using (show StieltjesIntegrable α I (fun _ => 0) from
        ⟨_,Has.zero w p.base (by simp)⟩)
    | @insert J Q n ih =>
      have j := s (Finset.mem_insert_self J Q)
      obtain ⟨_,a⟩ := h J j
      obtain ⟨_,b⟩ := ih (Finset.subset_insert _ _ |>.trans s)
      rw [Finset.sum_insert n]
      exact ⟨_,(a.extend p.base (p.sub J j) w).add b⟩
  obtain ⟨_,v⟩ := aux P (Finset.Subset.refl _)
  refine ⟨_,v.congr ?_⟩
  intro x m
  obtain ⟨J,j,k⟩ := p.cover x m
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem J j,indicator_of_mem k]
  exact fun K u n => indicator_of_notMem (fun y => n (p.unique K u J j x y k)) _
abbrev GlueFiniteIntegralPieces := @exercise_11_5_1_hint

theorem proposition_11_5_6 (h : PiecewiseContinuous I f) (b : Bound I f) :
    RiemannIntegrable I f := by
  obtain ⟨P,p,v⟩ := h
  exact exercise_11_5_1_hint p (positiveId I) (fun J j =>
    proposition_11_5_3 (p.cell J j) (v J j) (b.sub (p.sub J j)))
abbrev IntegratePiecewiseContinuous := @proposition_11_5_6
abbrev exercise_11_5_1 := @proposition_11_5_6
abbrev IntegrateContinuousPiecesProof := exercise_11_5_1

end Tao.Analysis1.Chapter11
