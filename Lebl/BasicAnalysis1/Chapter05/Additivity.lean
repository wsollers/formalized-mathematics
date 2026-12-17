import Lebl.BasicAnalysis1.Chapter05.Mesh

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter
open scoped Topology
variable {a b c d m M x y z ε : ℝ} {f g : ℝ → ℝ}

theorem p191_l38 (p : Part a b) (q : Part b c) (f : ℝ → ℝ) :
    (p.join q).knots = p.knots ∪ q.knots ∧
    (p.join q).L f = p.L f + q.L f ∧ (p.join q).U f = p.U f + q.U f :=
  ⟨p.join_knots q,rfl,rfl⟩
abbrev ConcatenateAdjacentPartitions := @p191_l38

theorem p191_l53 (i : b ∈ Icc a c) (h : Bd f a c) :
    IsLUB {v | ∃ p : Part a c, b ∈ p.knots ∧ p.L f = v} (lower f a c) ∧
    IsGLB {v | ∃ p : Part a c, b ∈ p.knots ∧ p.U f = v} (upper f a c) := by
  have w (p : Part a c) : ∃ q : Part a c, b ∈ q.knots ∧ p.L f ≤ q.L f ∧ q.U f ≤ p.U f := by
    obtain ⟨q,k⟩ := p.insertKnot i
    exact ⟨q,by rw [k]; exact mem_insert _ _,proposition_5_1_7 h p q
      (by unfold Refines definition_5_1_6; rw [k]; exact subset_insert _ _)⟩
  letI : Nonempty (Part a c) := ⟨single (i.1.trans i.2)⟩
  constructor
  · refine ⟨?_,fun z hz => csSup_le (range_nonempty _) ?_⟩
    · rintro _ ⟨p,_,rfl⟩; exact (h.inside p).1
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,t,u,_⟩ := w p
    exact u.trans (hz ⟨q,t,rfl⟩)
  refine ⟨?_,fun z hz => le_csInf (range_nonempty _) ?_⟩
  · rintro _ ⟨p,_,rfl⟩; exact (h.inside p).2
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,t,_,u⟩ := w p
  exact (hz ⟨q,t,rfl⟩).trans u
abbrev CofinalPartitionsThroughACut := @p191_l53

theorem lemma_5_2_1 (i : a ≤ b) (j : b ≤ c) (h : Bd f a c) :
    lower f a c = lower f a b + lower f b c ∧
    upper f a c = upper f a b + upper f b c := by
  have l := h.sub le_rfl j
  have r := h.sub i le_rfl
  have w (p : Part a c) :
      p.L f ≤ lower f a b + lower f b c ∧ upper f a b + upper f b c ≤ p.U f := by
    obtain ⟨u,v,s,t⟩ := p.split h ⟨i,j⟩
    exact ⟨s.trans (add_le_add (l.inside u).1 (r.inside v).1),
      (add_le_add (l.inside u).2 (r.inside v).2).trans t⟩
  constructor
  · refine le_antisymm (csSup_le ⟨_,single (i.trans j),rfl⟩ ?_) ?_
    · rintro _ ⟨p,rfl⟩; exact (w p).1
    by_contra! e
    obtain ⟨p,u⟩ := lowerNear (f := f) i (half_pos (sub_pos.mpr e))
    obtain ⟨q,v⟩ := lowerNear (f := f) j (half_pos (sub_pos.mpr e))
    have k := (h.inside (p.join q)).1
    rw [Part.joinL] at k; linarith
  · refine le_antisymm ?_ (le_csInf ⟨_,single (i.trans j),rfl⟩ ?_)
    · by_contra! e
      obtain ⟨p,u⟩ := upperNear (f := f) i (half_pos (sub_pos.mpr e))
      obtain ⟨q,v⟩ := upperNear (f := f) j (half_pos (sub_pos.mpr e))
      have k := (h.inside (p.join q)).2
      rw [Part.joinU] at k; linarith
    · rintro _ ⟨p,rfl⟩; exact (w p).2
abbrev AdjacentDarbouxIntegrals := @lemma_5_2_1

theorem proposition_5_2_2 (i : a ≤ b) (j : b ≤ c) :
    (RI f a c ↔ RI f a b ∧ RI f b c) ∧
    (RI f a c → area f a c = area f a b + area f b c) := by
  refine ⟨⟨fun h => ?_,fun ⟨l,r⟩ => ?_⟩,fun h => ?_⟩
  · have l := h.2.1.sub le_rfl j
    have r := h.2.1.sub i le_rfl
    obtain ⟨u,v⟩ := lemma_5_2_1 i j h.2.1
    exact ⟨⟨i,l,by linarith [l.order i,r.order j,h.2.2]⟩,
      ⟨j,r,by linarith [l.order i,r.order j,h.2.2]⟩⟩
  · have t := l.2.1.join r.2.1
    obtain ⟨u,v⟩ := lemma_5_2_1 i j t
    exact ⟨i.trans j,t,by rw [u,v,l.2.2,r.2.2]⟩
  · rw [area_of_le h.1,area_of_le i,area_of_le j]
    exact (lemma_5_2_1 i j h.2.1).1
abbrev IntegrabilityByPieces := @proposition_5_2_2

theorem Has.join (l : Has f a b x) (r : Has f b c y) : Has f a c (x+y) := by
  have k := proposition_5_2_2 (f := f) l.1.1 r.1.1
  have i := k.1.mpr ⟨l.1,r.1⟩
  exact ⟨i,by rw [k.2 i,l.2,r.2]⟩

theorem corollary_5_2_3 (h : RI f a b) (i : a ≤ c) (e : c ≤ d) (j : d ≤ b) :
    RI f c d :=
  ((proposition_5_2_2 i e).1.mp ((proposition_5_2_2 (i.trans e) j).1.mp h).1).2
abbrev IntegrableRestriction := @corollary_5_2_3

theorem exercise_5_2_9 (h : RI f a b) (e : c ≤ d) (s : Icc c d ⊆ Icc a b) : RI f c d :=
  corollary_5_2_3 h (s (left_mem_Icc.mpr e)).1 e (s (right_mem_Icc.mpr e)).2
abbrev SubintervalIntegrability := @exercise_5_2_9

theorem RI.diff (h : RI f a b) (i : x ∈ Icc a b) (j : y ∈ Icc a b) :
    area f x y = area f a y - area f a x := by
  rcases le_total x y with e|e
  · linarith [(proposition_5_2_2 i.1 e).2 (corollary_5_2_3 h le_rfl j.1 j.2)]
  · linarith [(proposition_5_2_2 j.1 e).2 (corollary_5_2_3 h le_rfl i.1 i.2),(p188_l49 f x y).1]

theorem exercise_5_2_8 (h : RI f a b) (i : x ∈ Icc a b) (j : y ∈ Icc a b) (k : z ∈ Icc a b) :
    area f x z = area f x y + area f y z := by
  rw [h.diff i k,h.diff i j,h.diff j k]; ring
abbrev ArbitraryEndpointAddition := @exercise_5_2_8

theorem Part.add_bounds (p : Part a b) (h : Bd f a b) (k : Bd g a b) :
    p.L f + p.L g ≤ p.L (fun x => f x + g x) ∧
    p.U (fun x => f x + g x) ≤ p.U f + p.U g := by
  induction p with
  | point => simp [L,U,sum]
  | cell e =>
    have z : Bounds (fun x => f x + g x) _ _ (lo f _ _ + lo g _ _) (hi f _ _ + hi g _ _) :=
      fun x hx => ⟨add_le_add (h.localBounds x hx).1 (k.localBounds x hx).1,
        add_le_add (h.localBounds x hx).2 (k.localBounds x hx).2⟩
    obtain ⟨l,_,r⟩ := proposition_5_1_2 z (.cell e)
    simpa [L,U,sum,add_mul] using And.intro l r
  | join p q l r =>
    obtain ⟨i,j⟩ := l (h.sub le_rfl q.le) (k.sub le_rfl q.le)
    obtain ⟨u,v⟩ := r (h.sub p.le le_rfl) (k.sub p.le le_rfl)
    simp only [joinL,joinU]; constructor <;> linarith

theorem simultaneous (e : a ≤ b) (h : Bd f a b) (k : Bd g a b) (t : 0 < ε) :
    ∃ p : Part a b, lower f a b - ε < p.L f ∧ p.U f < upper f a b + ε ∧
      lower g a b - ε < p.L g ∧ p.U g < upper g a b + ε := by
  obtain ⟨d,i,u⟩ := h.mesh e t
  obtain ⟨s,j,v⟩ := k.mesh e t
  obtain ⟨p,w⟩ := smallGrid e (lt_min i j)
  obtain ⟨l,r⟩ := u p (p.imp w fun _ _ _ _ _ z => (lt_min_iff.mp z).1)
  exact ⟨p,l,r,v p (p.imp w fun _ _ _ _ _ z => (lt_min_iff.mp z).2)⟩

theorem Bd.add (h : Bd f a b) (k : Bd g a b) : Bd (fun x => f x + g x) a b := by
  obtain ⟨m,M,h⟩ := h
  obtain ⟨n,N,k⟩ := k
  exact ⟨m+n,M+N,fun x e => ⟨add_le_add (h x e).1 (k x e).1,add_le_add (h x e).2 (k x e).2⟩⟩

theorem exercise_5_2_2 (h : RI f a b) (k : RI g a b) :
    Has (fun x => f x + g x) a b (area f a b + area g a b) := by
  refine squeezeArea h.1 (h.2.1.add k.2.1) fun ε t => ?_
  obtain ⟨p,i,j,u,v⟩ := simultaneous h.1 h.2.1 k.2.1 (half_pos t)
  obtain ⟨l,r⟩ := p.add_bounds h.2.1 k.2.1
  rw [area_of_le h.1,area_of_le h.1]
  exact ⟨p,by linarith,by linarith [h.2.2,k.2.2]⟩
abbrev IntegralSumDirect := @exercise_5_2_2

theorem p197_l63 (h : RI f a b) (k : RI g a b) (t : 0 < ε) :
    ∃ p : Part a b, p.U f - p.L f < ε/2 ∧ p.U g - p.L g < ε/2 := by
  obtain ⟨p,i,j,u,v⟩ := simultaneous h.1 h.2.1 k.2.1 (half_pos (half_pos t))
  exact ⟨p,by linarith [h.2.2],by linarith [k.2.2]⟩
abbrev CommonSmallGapPartition := @p197_l63

theorem proposition_5_1_13 (h : Bd f a b) :
    RI f a b ↔ ∀ ε : ℝ, 0 < ε → ∃ p : Part a b, p.U f-p.L f < ε := by
  refine ⟨fun k ε t => ?_,integrableOfSmallGaps h⟩
  obtain ⟨p,u,_⟩ := p197_l63 k k t
  exact ⟨p,by linarith⟩
abbrev OneSmallGapSufficesPerTolerance := @proposition_5_1_13

theorem Part.unscale (p : Part a b) (t : p.tag (fun x => c*f x) v) :
    ∃ r, p.tag f r ∧ v = c*r := by
  induction p generalizing v with
  | point => exact ⟨0,rfl,by rw [mul_zero]; exact t⟩
  | cell =>
    obtain ⟨x,i,rfl⟩ := t
    exact ⟨_,⟨x,i,rfl⟩,mul_assoc _ _ _⟩
  | join _ _ l r =>
    obtain ⟨x,y,i,j,rfl⟩ := t
    obtain ⟨u,k,rfl⟩ := l i
    obtain ⟨v,n,rfl⟩ := r j
    exact ⟨u+v,⟨_,_,k,n,rfl⟩,(mul_add _ _ _).symm⟩

theorem RI.scale (h : RI f a b) (c : ℝ) :
    Has (fun x => c*f x) a b (c*area f a b) := by
  apply (exercise_5_1_13 h.1 _).mpr
  intro ε t
  obtain ⟨u,i,j⟩ := smallProduct |c| t
  obtain ⟨d,k,w⟩ := (exercise_5_1_13 h.1 _).mp ⟨h,rfl⟩ _ i
  refine ⟨d,k,fun p hp r hr => ?_⟩
  obtain ⟨s,n,rfl⟩ := p.unscale hr
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (w p hp s n).le (abs_nonneg _)).trans_lt j

theorem exercise_5_2_1 (h : RI f a b) : Has (fun x => -f x) a b (-area f a b) := by
  simpa using h.scale (-1)
abbrev NegateIntegral := @exercise_5_2_1

theorem proposition_5_2_4 (h : RI f a b) (k : RI g a b) (c : ℝ) :
    Has (fun x => c*f x) a b (c*area f a b) ∧
    Has (fun x => f x + g x) a b (area f a b + area g a b) :=
  ⟨h.scale c,exercise_5_2_2 h k⟩
abbrev IntegralLinearity := @proposition_5_2_4

theorem p193_l33 (h : Bd f a b) (p : Part a b) (i : 0 ≤ c) :
    p.L (fun t => c*f t) = c*p.L f ∧ p.U (fun t => c*f t) = c*p.U f := by
  induction p with
  | point => simp [Part.L,Part.U,Part.sum]
  | @cell x y e =>
    obtain ⟨m,M,w⟩ := h
    have n := (nonempty_Icc.mpr e.le).image f
    have l : BddBelow (f '' Icc x y) := ⟨m,by rintro _ ⟨t,ht,rfl⟩; exact (w t ht).1⟩
    have r : BddAbove (f '' Icc x y) := ⟨M,by rintro _ ⟨t,ht,rfl⟩; exact (w t ht).2⟩
    have t := ((isGLB_csInf n l).mul_left i).csInf_eq (n.image _)
    have u := ((isLUB_csSup n r).mul_left i).csSup_eq (n.image _)
    rw [image_image] at t u
    simp [Part.L,Part.U,Part.sum,lo,hi,t,u,mul_assoc]
  | join p q l r =>
    obtain ⟨s,t⟩ := l (h.sub le_rfl q.le)
    obtain ⟨u,v⟩ := r (h.sub p.le le_rfl)
    simp [s,t,u,v,mul_add]
abbrev NonnegativeScalingOfSums := @p193_l33

theorem p193_l60 (e : a ≤ b) (h : Bd f a b) (i : 0 ≤ c) :
    lower (fun t => c*f t) a b = c*lower f a b ∧ upper (fun t => c*f t) a b = c*upper f a b := by
  letI : Nonempty (Part a b) := ⟨single e⟩
  have l := ((isLUB_csSup (range_nonempty _) (p182_l58 h).1).mul_left i).csSup_eq
    ((range_nonempty _).image _)
  have r := ((isGLB_csInf (range_nonempty _) (p182_l58 h).2.1).mul_left i).csInf_eq
    ((range_nonempty _).image _)
  rw [← range_comp] at l r
  simpa only [lower,upper,Function.comp_def,(fun p => (p193_l33 h p i).1),
    (fun p => (p193_l33 h p i).2)] using And.intro l r
abbrev NonnegativeScalingOfDarbouxIntegrals := @p193_l60

theorem RI.sub (h : RI f a b) (k : RI g a b) :
    Has (fun x => f x - g x) a b (area f a b - area g a b) := by
  simpa only [sub_eq_add_neg,(exercise_5_2_1 k).2] using (exercise_5_2_2 h (exercise_5_2_1 k).1)

theorem proposition_5_2_5 (e : a ≤ b) (h : Bd f a b) (k : Bd g a b) :
    upper (fun x => f x + g x) a b ≤ upper f a b + upper g a b ∧
    lower f a b + lower g a b ≤ lower (fun x => f x + g x) a b := by
  constructor <;> by_contra! w <;>
    obtain ⟨p,i,j,u,v⟩ := simultaneous e h k (half_pos (sub_pos.mpr w)) <;>
    obtain ⟨l,r⟩ := p.add_bounds h k <;> obtain ⟨s,t⟩ := (h.add k).inside p <;> linarith
abbrev UpperSubadditiveLowerSuperadditive := @proposition_5_2_5

theorem exercise_5_2_16_a (e : a ≤ b) (h : Bd f a b) (k : Bd g a b) :
    upper (fun x => f x + g x) a b ≤ upper f a b + upper g a b ∧
    lower f a b + lower g a b ≤ lower (fun x => f x + g x) a b :=
  proposition_5_2_5 e h k
abbrev SumsOfBoundedFunctions := @exercise_5_2_16_a

theorem p199_l35 (h : Bd f a b) (k : Bd g a b)
    (u : upper (fun x => f x + g x) a b < upper f a b + upper g a b) :
    ¬ RI f a b ∧ ¬ RI g a b := by
  have aux {f g : ℝ → ℝ} (i : RI f a b) (j : Bd g a b) :
      upper f a b + upper g a b ≤ upper (fun x => f x + g x) a b := by
    have n := exercise_5_2_1 i
    have t := (proposition_5_2_5 i.1 (i.2.1.add j) n.1.2.1).1
    rw [show (fun x => f x + g x + -f x) = g by ext; ring] at t
    linarith [n.2,(p185_l36 i).2,(p185_l36 n.1).2]
  refine ⟨fun i => u.not_ge (aux i k),fun i => u.not_ge ?_⟩
  simpa only [add_comm] using aux i h
abbrev StrictUpperDefectNeedsTwoFailures := @p199_l35

theorem exercise_5_2_16_b :
    ∃ f g, Bd f 0 1 ∧ Bd g 0 1 ∧
      upper (fun x => f x + g x) 0 1 < upper f 0 1 + upper g 0 1 ∧
      lower f 0 1 + lower g 0 1 < lower (fun x => f x + g x) 0 1 := by
  let g := fun x => -dirichlet x
  have h : Bounds g 0 1 (-1) 0 := by intro x _; unfold g dirichlet; split <;> norm_num
  have w := allSums zero_le_one (denseSums h fun x y _ e _ => by
    obtain ⟨t,i,l,u⟩ := exists_irrational_btwn e
    obtain ⟨q,j,k⟩ := exists_rat_btwn e
    exact ⟨⟨q,⟨j.le,k.le⟩,by simp [g,dirichlet,show ¬Irrational q from fun n => n ⟨q,rfl⟩]⟩,
      ⟨t,⟨l.le,u.le⟩,by simp [g,dirichlet,i]⟩⟩)
  obtain ⟨d,l,r,_⟩ := example_5_1_4
  obtain ⟨i,j⟩ := example_5_1_11 zero_le_one 0
  rw [area_of_le i.1] at j
  refine ⟨dirichlet,g,⟨_,_,d⟩,⟨_,_,h⟩,?_⟩
  rw [show (fun x => dirichlet x + g x) = fun _ => 0 from funext fun _ => add_neg_cancel _]
  constructor <;> linarith [w.1,w.2,i.2.2]
abbrev StrictCancellationOfOscillations := exercise_5_2_16_b

theorem proposition_5_2_6 (e : a ≤ b) (h : Bd f a b) (k : Bd g a b)
    (t : ∀ x ∈ Icc a b, f x ≤ g x) :
    lower f a b ≤ lower g a b ∧ upper f a b ≤ upper g a b ∧
    (RI f a b → RI g a b → area f a b ≤ area g a b) := by
  have w (p : Part a b) : p.L f ≤ p.L g ∧ p.U f ≤ p.U g := by
    constructor
    · apply Part.mono; apply Part.test
      intro x y l u r
      exact le_csInf ((nonempty_Icc.mpr u.le).image g) (by
        rintro _ ⟨z,hz,rfl⟩
        exact ((h.sub l r).localBounds z hz).1.trans (t z ⟨l.trans hz.1,hz.2.trans r⟩))
    · apply Part.mono; apply Part.test
      intro x y l u r
      exact csSup_le ((nonempty_Icc.mpr u.le).image f) (by
        rintro _ ⟨z,hz,rfl⟩
        exact (t z ⟨l.trans hz.1,hz.2.trans r⟩).trans ((k.sub l r).localBounds z hz).2)
  have l : lower f a b ≤ lower g a b := by
    refine csSup_le ⟨_,single e,rfl⟩ ?_
    rintro _ ⟨p,rfl⟩; exact (w p).1.trans (k.inside p).1
  refine ⟨l,le_csInf ⟨_,single e,rfl⟩ ?_,fun _ _ => by rw [area_of_le e,area_of_le e]; exact l⟩
  rintro _ ⟨p,rfl⟩; exact (h.inside p).2.trans (w p).2
abbrev IntegralOrder := @proposition_5_2_6

end Lebl.BasicAnalysis1.Chapter05
