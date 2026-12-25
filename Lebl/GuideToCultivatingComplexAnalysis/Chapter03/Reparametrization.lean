import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Triangles
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Partitions

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set Function Metric MeasureTheory Chapter02
open scoped Topology ComplexConjugate
variable {a b c d : ℝ} {γ α : ℝ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}

lemma extendStrict {u : ℝ → ℝ} (cd : c < d) (ab : a < b)
    (s : u '' Ioo c d = Ioo a b) (h : StrictMonoOn u (Ioo c d)) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc c d) ∧ v '' Icc c d = Icc a b ∧
      StrictMonoOn v (Icc c d) ∧ v c = a ∧ v d = b ∧ EqOn v u (Ioo c d) := by
  let v := fun x => if x = c then a else if x = d then b else u x
  have l : v c = a := by simp [v]
  have r : v d = b := by simp [v,cd.ne']
  have e : EqOn v u (Ioo c d) := fun x hx => by simp [v,hx.1.ne',hx.2.ne]
  have m (x) (hx : x ∈ Ioo c d) : v x ∈ Ioo a b := by
    rw [e hx,← s]; exact mem_image_of_mem _ hx
  have M : StrictMonoOn v (Icc c d) := by
    intro x hx y hy t
    rcases hx.1.eq_or_lt with k|k <;> rcases hy.2.eq_or_lt with j|j
    · rw [← k,j,l,r]; exact ab
    · rw [← k,l]; exact (m y ⟨k ▸ t,j⟩).1
    · rw [j,r]; exact (m x ⟨k,t.trans_le hy.2⟩).2
    rw [e ⟨k,t.trans j⟩,e ⟨k.trans t,j⟩]
    exact h ⟨k,t.trans j⟩ ⟨k.trans t,j⟩ t
  have V : MapsTo v (Icc c d) (Icc a b) := by
    intro x hx
    rw [← l,← r]
    exact ⟨M.monotoneOn (left_mem_Icc.mpr cd.le) hx hx.1,
      M.monotoneOn hx (right_mem_Icc.mpr cd.le) hx.2⟩
  have B : SurjOn v (Icc c d) (Icc a b) := by
    intro x hx
    rcases hx.1.eq_or_lt with j|j
    · exact ⟨c,left_mem_Icc.mpr cd.le,l.trans j⟩
    rcases hx.2.eq_or_lt with k|k
    · exact ⟨d,right_mem_Icc.mpr cd.le,r.trans k.symm⟩
    obtain ⟨w,hw,t⟩ := (show x ∈ u '' Ioo c d by rw [s]; exact ⟨j,k⟩)
    exact ⟨w,Ioo_subset_Icc_self hw,(e hw).trans t⟩
  let W : Icc c d → Icc a b := fun x => ⟨v x,V x.property⟩
  have L : StrictMono W := fun x y t => M x.property y.property t
  have S : Surjective W := by
    intro x
    obtain ⟨w,hw,t⟩ := B x.property
    exact ⟨⟨w,hw⟩,Subtype.ext t⟩
  have C := (StrictMono.orderIsoOfSurjective W L S).continuous
  exact ⟨v,continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp C),
    Subset.antisymm V.image_subset B,M,l,r,e⟩

lemma loopInterior (h : SimpleLoop γ a b) (x : ℝ) (hx : x ∈ Ioo a b) (y : ℝ)
    (hy : y ∈ Icc a b) (e : γ x = γ y) : x = y := by
  rcases hy.1.eq_or_lt with j|j
  · exact (hx.2.ne (h.2 ⟨hx.1,hx.2.le⟩ ⟨Pieces.lt h.1.1,le_rfl⟩
      ((e.trans (congrArg γ j.symm)).trans h.1.2))).elim
  exact h.2 ⟨hx.1,hx.2.le⟩ ⟨j,hy.2⟩ e

theorem exercise_3_1_6 (h : SimpleLoop γ a b) (k : SimpleLoop α c d)
    (e : α '' Icc c d = γ '' Icc a b) (j : γ a = α c) :
    ∃ u, Change γ α a b c d u := by
  have ab := Pieces.lt h.1.1
  have cd := Pieces.lt k.1.1
  have S : α '' Ioo c d = γ '' Ioo a b := by
    have H {a b : ℝ} {β : ℝ → ℂ} (u : SimpleLoop β a b) :
        β '' Ioo a b = β '' Icc a b \ {β a} := by
      ext w
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨mem_image_of_mem _ (Ioo_subset_Icc_self ht),fun g =>
          ht.1.ne' (loopInterior u _ ht _ (left_mem_Icc.mpr (Pieces.lt u.1.1).le) g)⟩
      rintro ⟨⟨t,ht,rfl⟩,n⟩
      exact ⟨t,⟨ht.1.lt_of_ne (fun q => n (congrArg β q.symm)),
        ht.2.lt_of_ne (fun q => n ((congrArg β q).trans u.1.2.symm))⟩,rfl⟩
    rw [H k,H h,e,j]
  let u := invFunOn γ (Ioo a b) ∘ α
  have m : MapsTo α (Ioo c d) (γ '' Ioo a b) := mapsTo_iff_image_subset.mpr S.le
  have M : MapsTo u (Ioo c d) (Ioo a b) := fun _ ht => invFunOn_mem (m ht)
  have E (x) (hx : x ∈ Ioo c d) : γ (u x) = α x := invFunOn_eq (m hx)
  have B : u '' Ioo c d = Ioo a b := by
    refine Subset.antisymm M.image_subset ?_
    intro y hy
    obtain ⟨x,hx,v⟩ := (show γ y ∈ α '' Ioo c d by rw [S]; exact mem_image_of_mem _ hy)
    exact ⟨x,hx,loopInterior h _ (M hx) y (Ioo_subset_Icc_self hy) ((E x hx).trans v)⟩
  have C : ContinuousOn u (Ioo c d) := by
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    let K := Icc a b \ ball (u x) ε
    have l : IsCompact K := isCompact_Icc.diff isOpen_ball
    have v := (l.image_of_continuousOn ((p052_l28 h.1.1).mono sdiff_subset)).isClosed
    have n : α x ∉ γ '' K := by
      rintro ⟨y,hy,t⟩
      exact hy.2 (by rw [← loopInterior h _ (M hx) _ hy.1 ((E x hx).trans t.symm)]
                     exact mem_ball_self he)
    obtain ⟨δ,p,q⟩ := Metric.mem_nhdsWithin_iff.mp
      (((p052_l28 k.1.1).mono Ioo_subset_Icc_self x hx) (v.isOpen_compl.mem_nhds n))
    exact ⟨δ,p,fun y hy t => by
      by_contra w; exact q ⟨t,hy⟩ ⟨u y,⟨Ioo_subset_Icc_self (M hy),w⟩,E y hy⟩⟩
  have i : InjOn u (Ioo c d) := fun x hx y hy t => loopInterior k x hx y
    (Ioo_subset_Icc_self hy) ((E x hx).symm.trans ((congrArg γ t).trans (E y hy)))
  have T {v : ℝ → ℝ} (l : γ (v c) = γ a) (r : γ (v d) = γ a)
      (t : EqOn v u (Ioo c d)) : EqOn (γ ∘ v) α (Icc c d) := by
    intro x hx
    rcases hx.1.eq_or_lt with q|q
    · rw [← q]; exact l.trans j
    rcases hx.2.eq_or_lt with w|w
    · rw [w]; exact (r.trans j).trans k.1.2
    exact (congrArg γ (t ⟨q,w⟩)).trans (E x ⟨q,w⟩)
  rcases C.strictMonoOn_of_injOn_Ioo cd i with t|t
  · obtain ⟨v,c₁,s,m₁,l,r,g⟩ := extendStrict cd ab B t
    exact ⟨v,c₁,s,T (by rw [l]) (by rw [r,h.1.2]) g,Or.inl m₁⟩
  have A : (fun x => -u x) '' Ioo c d = Ioo (-b) (-a) := by
    rw [show (fun x => -u x) = Neg.neg ∘ u from rfl,image_comp,B]
    ext; simp [and_comm]
  obtain ⟨v,c₁,s,m₁,l,r,g⟩ := extendStrict cd (neg_lt_neg ab) A
    (fun _ hx _ hy e => neg_lt_neg (t hx hy e))
  refine ⟨fun x => -v x,c₁.neg,?_,T (by simp [l,h.1.2]) (by simp [r])
    (fun x hx => by simp [g hx]),Or.inr fun _ hx _ hy e => neg_lt_neg (m₁ hx hy e)⟩
  rw [show (fun x => -v x) = Neg.neg ∘ v from rfl,image_comp,s]
  ext; simp [and_comm]
abbrev BasedLoopChange := @exercise_3_1_6

theorem proposition_3_1_5 (h : RegularPath γ a b) (p : RegularPath α c d)
    (e : α '' Icc c d = γ '' Icc a b)
    (i : (InjOn γ (Icc a b) ∧ InjOn α (Icc c d)) ∨
      (SimpleLoop γ a b ∧ SimpleLoop α c d ∧ γ a = α c)) :
    ∃ u, Change γ α a b c d u ∧ ∀ f, ContinuousOn f (γ '' Icc a b) →
      (StrictMonoOn u (Icc c d) → Line γ a b f = Line α c d f) ∧
      (StrictAntiOn u (Icc c d) → Line γ a b f = -Line α c d f) := by
  obtain ⟨u,k⟩ := i.elim (fun g => exercise_3_1_5_a h p g.1 g.2 e)
    (fun g => exercise_3_1_6 g.1 g.2.1 e g.2.2)
  have l := left_mem_Icc.mpr (Pieces.lt p).le
  have r := right_mem_Icc.mpr (Pieces.lt p).le
  have M := mapsTo_iff_image_subset.mpr k.2.1.le
  obtain ⟨x,hx,X⟩ := (show a ∈ u '' Icc c d by rw [k.2.1]; exact left_mem_Icc.mpr (Pieces.lt h).le)
  obtain ⟨y,hy,Y⟩ := (show b ∈ u '' Icc c d by rw [k.2.1]; exact right_mem_Icc.mpr (Pieces.lt h).le)
  refine ⟨u,k,fun f hf => ?_⟩
  rw [exercise_3_1_5_c h p hf k]
  constructor
  · intro j
    rw [le_antisymm ((j.monotoneOn l hx hx.1).trans_eq X) (M l).1,
      le_antisymm (M r).2 (Y.ge.trans (j.monotoneOn hy r hy.2))]
  intro j
  rw [le_antisymm (M l).2 (Y.ge.trans (j.antitoneOn l hy hy.1)),
    le_antisymm ((j.antitoneOn hx r hx.2).trans_eq X) (M r).1,p055_l50]
abbrev Reparametrization := @proposition_3_1_5

inductive PolygonSum (U : Set ℂ) (f : ℂ → ℂ) : ℂ → ℂ → ℂ → Prop
  | nil {x} : x ∈ U → PolygonSum U f x x 0
  | edge {x y} : x ≠ y → segment ℝ x y ⊆ U → PolygonSum U f x y (side x y f)
  | join {x y z A B} : PolygonSum U f x y A → PolygonSum U f y z B → PolygonSum U f x z (A+B)

open Chapter01.Riemann in
theorem exercise_3_1_14 (o : IsOpen U) (h : RegularPath γ a b) (m : MapsTo γ (Icc a b) U)
    (k : ContinuousOn f U) {ε : ℝ} (he : 0 < ε) :
    ∃ A, PolygonSum U f (γ a) (γ b) A ∧ ‖A-Line γ a b f‖ < ε := by
  let K := γ '' Icc a b
  have C := p052_l28 h
  have L : IsCompact K := isCompact_Icc.image_of_continuousOn C
  obtain ⟨r,hr,s⟩ := L.exists_cthickening_subset_open o m.image_subset
  let B := ε/(2*(|Length γ a b|+1))
  have p : 0 < B := by unfold B; positivity
  obtain ⟨t,ht,q⟩ := Metric.uniformContinuousOn_iff.mp
    (L.cthickening.uniformContinuousOn_of_continuous (k.mono s)) B p
  obtain ⟨δ,d,w⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous C) (min r t) (lt_min hr ht)
  obtain ⟨P,hP⟩ := smallGrid (Pieces.lt h).le d
  have E : ∀ {x y}, (g : Partition x y) → g.fine δ → x ∈ Icc a b → y ∈ Icc a b →
      ∃ A, PolygonSum U f (γ x) (γ y) A ∧ ‖A-Line γ x y f‖ ≤ 2*B*Length γ x y := by
    intro x y g
    induction g with
    | point => exact fun _ hx _ => ⟨0,.nil (m hx),by simp [Line,definition_3_1_3,Length,p057_l93]⟩
    | @cell x y l =>
      intro e hx hy
      have H := Pieces.sub h hx.1 l hy.2
      have D (z) (hz : z ∈ ball (γ x) (min r t)) : z ∈ U ∧ ‖f z-f (γ x)‖ ≤ B := by
        have R := closedBall_subset_cthickening (show γ x ∈ K from mem_image_of_mem _ hx) r
        have u := R (mem_closedBall.mpr ((lt_min_iff.mp (mem_ball.mp hz)).1.le))
        exact ⟨s u,by rw [← dist_eq_norm]; exact (q _ u _
          (R (mem_closedBall_self hr.le)) (lt_min_iff.mp (mem_ball.mp hz)).2).le⟩
      have j (v) (hv : v ∈ Icc x y) : γ v ∈ ball (γ x) (min r t) := by
        apply w v (Icc_subset_Icc hx.1 hy.2 hv) x hx
        change y-x < δ at e
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]; linarith [hv.2]
      have l₁ := localError H (k.mono (m.mono_left (Icc_subset_Icc hx.1 hy.2)).image_subset)
        (f (γ x)) (fun v hv => (D _ (j v hv)).2)
      have l₂ : ‖γ y-γ x‖ ≤ Length γ x y := by
        have S := (proposition_3_1_8 H (f := fun _ => 1) continuousOn_const).2 1 (by simp)
        rw [theorem_3_2_3 H (mapsTo_univ _ _) continuousOn_const
          (show Primitive id (fun _ => 1) univ from fun z _ => hasDerivAt_id z),one_mul] at S
        exact S
      by_cases n : γ x = γ y
      · refine ⟨0,by rw [n]; exact .nil (m hy),?_⟩
        rw [n,sub_self,mul_zero,sub_zero] at l₁
        rw [zero_sub,norm_neg]; linarith [norm_nonneg (Line γ x y f)]
      have T := (convex_ball _ _).segment_subset (j x (left_mem_Icc.mpr l.le))
        (j y (right_mem_Icc.mpr l.le))
      have V : segment ℝ (γ x) (γ y) ⊆ U := fun _ hz => (D _ (T hz)).1
      have A := localError (p060_l03 n) (k.mono (image_subset_iff.mpr
        (fun _ hz => V (edgeMem hz)))) (f (γ x)) (fun _ hz => (D _ (T (edgeMem hz))).2)
      simp only [Length,p057_l93,(edgeD _ _ _).deriv,intervalIntegral.integral_const,
        sub_zero,one_smul,show Edge (γ x) (γ y) 1 = γ y by simp [Edge,definition_3_1_12],
        show Edge (γ x) (γ y) 0 = γ x by simp [Edge,definition_3_1_12]] at A
      refine ⟨_,.edge n V,?_⟩
      let J := f (γ x)*(γ y-γ x)
      exact (norm_sub_le_norm_sub_add_norm_sub _ J _).trans (by
        rw [norm_sub_rev J]; unfold side J; nlinarith)
    | @join x y z P Q i j =>
      intro u hx hz
      have hy : y ∈ Icc a b := ⟨hx.1.trans P.le,Q.le.trans hz.2⟩
      obtain ⟨A,H,l⟩ := i u.1 hx hy
      obtain ⟨B,J,r⟩ := j u.2 hy hz
      refine ⟨_,.join H J,?_⟩
      rw [← lineSplit h (k.mono m.image_subset) hx hy hz,← arcSplit h hx hy hz,
        add_sub_add_comm,mul_add]
      exact (norm_add_le _ _).trans (add_le_add l r)
  obtain ⟨A,H,l⟩ := E P hP (left_mem_Icc.mpr (Pieces.lt h).le) (right_mem_Icc.mpr (Pieces.lt h).le)
  refine ⟨A,H,l.trans_lt ?_⟩
  unfold B; field_simp; nlinarith [le_abs_self (Length γ a b)]
abbrev PolygonalApproximation := @exercise_3_1_14

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
