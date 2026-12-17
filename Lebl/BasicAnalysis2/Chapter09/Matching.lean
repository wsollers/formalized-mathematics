import Lebl.BasicAnalysis2.Chapter09.Reparametrization
import Lebl.BasicAnalysis1.Chapter03.Monotone

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Function Chapter08
open scoped Topology
variable {n : ℕ} {a b c d : ℝ} {γ β : ℝ → E n} {h : ℝ → ℝ}

theorem finiteVisits (k : Pieces γ a b) (z : E n) : (Icc a b ∩ γ ⁻¹' {z}).Finite := by
  refine k.induct (P := fun x y => (Icc x y ∩ γ ⁻¹' {z}).Finite) ?_ ?_
  · intro x y w _ _ _ _ u v
    exact (u.union v).subset fun t ht => (le_total t y).imp
      (fun i => ⟨⟨ht.1.1,i⟩,ht.2⟩) (fun i => ⟨⟨i,ht.1.2⟩,ht.2⟩)
  rintro x y _ _ ⟨_,v,⟨j,_⟩,nz⟩
  by_contra e
  let S := Icc x y ∩ γ ⁻¹' {z}
  obtain ⟨t,ht,i⟩ := (show S.Infinite from e).exists_accPt_of_subset_isCompact
    isCompact_Icc inter_subset_left
  haveI : (𝓝[S \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp i
  have l : S \ {t} ⊆ Icc x y := fun _ w => w.1.1
  have m : γ t = z := tendsto_nhds_unique
    ((j _ ht).continuousWithinAt.tendsto.mono_left (nhdsWithin_mono t l))
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ h => (show γ _ = z from h.1.2).symm))
  have D := (hasDerivWithinAt_iff_tendsto_slope.mp (j _ ht)).mono_left
    (nhdsWithin_mono t (show S \ {t} ⊆ Icc x y \ {t} from fun _ h => ⟨l h,h.2⟩))
  apply nz _ ht
  refine tendsto_nhds_unique D (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp [slope_def_module,m,show γ u = z from hu.1.2]

def PartitionBy (γ : ℝ → E n) (a b : ℝ) (P : Set (E n)) :=
  let s := Icc a b ∩ γ ⁻¹' P
  s.Finite ∧ a ∈ s ∧ b ∈ s ∧ GoodCuts γ a b s

theorem exercise_9_2_10 (k : Pieces γ a b) (j : Pieces β c d) (e : Trace γ a b = Trace β c d) :
    ∃ P ⊆ Trace γ a b, P.Finite ∧ PartitionBy γ a b P ∧ PartitionBy β c d P := by
  obtain ⟨p,s,i,u⟩ := k
  obtain ⟨q,t,l,v⟩ := j
  let A := insert a (insert b (s ∩ Icc a b))
  let B := insert c (insert d (t ∩ Icc c d))
  let P := γ '' A ∪ β '' B
  have f : P.Finite := ((((i.inter_of_left _).insert b).insert a).image γ).union
    ((((l.inter_of_left _).insert d).insert c).image β)
  have aux {x y} {δ : ℝ → E n} {S : Set ℝ} (r : x < y) (F : S.Finite) (g : GoodCuts δ x y S)
      (m : MapsTo δ (insert x (insert y (S ∩ Icc x y))) P) : PartitionBy δ x y P := by
    have h := f.biUnion (fun z _ => finiteVisits ⟨r,S,F,g⟩ z)
    refine ⟨h.subset (fun t ht => mem_biUnion ht.2 ⟨ht.1,rfl⟩),
      ⟨left_mem_Icc.mpr r.le,m (mem_insert ..)⟩,⟨right_mem_Icc.mpr r.le,m (.inr (mem_insert ..))⟩,
      fun u v L E R w => g _ _ L E R ?_⟩
    intro z hz a
    have h := Icc_subset_Icc L R (Ioo_subset_Icc_self hz)
    exact w _ hz ⟨h,m (.inr (.inr ⟨a,h⟩))⟩
  refine ⟨P,union_subset (image_mono ?_) ((image_mono ?_).trans e.symm.subset),f,
    aux p i u (fun _ h => .inl (mem_image_of_mem _ h)),
    aux q l v (fun _ h => .inr (mem_image_of_mem _ h))⟩
  · exact insert_subset (left_mem_Icc.mpr p.le) (insert_subset (right_mem_Icc.mpr p.le) inter_subset_right)
  · exact insert_subset (left_mem_Icc.mpr q.le) (insert_subset (right_mem_Icc.mpr q.le) inter_subset_right)
abbrev CommonTracePartition := @exercise_9_2_10 -- 81:35-39 Every fiber is finite by the nonzero derivative at an accumulation point; take the combined images of breaks and ends.

private theorem regularLift (k : Regular γ a b) (j : Regular β c d)
    (C : ContinuousOn h (Icc a b)) (m : MapsTo h (Icc a b) (Icc c d)) (i : InjOn h (Icc a b))
    (E : EqOn γ (β ∘ h) (Icc a b)) : Regular h a b := by
  obtain ⟨p,v,V,nv⟩ := k
  obtain ⟨_,w,W,nw⟩ := j
  have pick (t) (ht : t ∈ Icc a b) : ∃ r, w (h t) r ≠ 0 := by
    by_contra! e; exact nw _ (m ht) (by ext r; exact e r)
  have Q (t) (ht : t ∈ Icc a b) (r) (z : w (h t) r ≠ 0) :
      HasDerivWithinAt h (v t r/w (h t) r) (Icc a b) t := by
    have D := hasDerivWithinAt_iff_tendsto_slope.mp ((vectorWithin.mp (V.1 t ht)) r)
    have J := hasDerivWithinAt_iff_tendsto_slope.mp ((vectorWithin.mp (W.1 _ (m ht))) r)
    have U : Tendsto h (𝓝[Icc a b \ {t}] t) (𝓝[Icc c d \ {h t}] (h t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(C t ht).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset),
        eventually_mem_nhdsWithin.mono fun _ hz => ⟨m hz.1,fun e => hz.2 (i hz.1 ht e)⟩⟩
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine (D.div (J.comp U) z).congr' ?_
    filter_upwards [self_mem_nhdsWithin,(J.comp U).eventually (isOpen_ne.mem_nhds z)] with x hx l
    have u : x-t ≠ 0 := sub_ne_zero.mpr hx.2
    have b : h x-h t ≠ 0 := sub_ne_zero.mpr fun e => hx.2 (i hx.1 ht e)
    simp only [comp_apply,slope_def_field,E hx.1,E ht] at l ⊢
    have f : β (h x) r-β (h t) r ≠ 0 := fun a => l (by rw [a,zero_div])
    field_simp
  let H := derivWithin h (Icc a b)
  have d (t) (ht : t ∈ Icc a b) : HasDerivWithinAt h (H t) (Icc a b) t := by
    obtain ⟨r,z⟩ := pick t ht
    exact (Q t ht r z).differentiableWithinAt.hasDerivWithinAt
  refine ⟨p,H,⟨d,?_⟩,?_⟩
  · intro t ht
    obtain ⟨r,z⟩ := pick t ht
    have A := (continuousCoords.mp W.2 r).comp C m
    apply ((continuousCoords.mp V.2 r t ht).div (A t ht) z).congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [self_mem_nhdsWithin,(A t ht).tendsto.eventually (isOpen_ne.mem_nhds z)] with u hu e
    exact (Q u hu r e).derivWithin (uniqueDiffOn_Icc p _ hu)
  intro t ht z
  have g := ((W.1 _ (m ht)).scomp t (d t ht) m).congr_of_mem (fun _ h => E h) ht
  have e := (V.1 t ht).derivWithin (uniqueDiffOn_Icc p t ht)
  rw [g.derivWithin (uniqueDiffOn_Icc p t ht),z,zero_smul] at e
  exact nv _ ht e.symm

theorem identify {A B : Set ℝ} (G : ContinuousOn γ A) (K : ContinuousOn β (Icc c d))
    (T : B ⊆ Icc c d) (u : InjOn γ A) (v : InjOn β B) (e : γ '' A = β '' B)
    (unique : ∀ x ∈ A, ∀ y ∈ Icc c d, β y = γ x → y ∈ B) :
    ∃ h, BijOn h A B ∧ EqOn γ (β ∘ h) A ∧ ContinuousOn h A := by
  let h := invFunOn β B ∘ γ
  have m (x) (hx : x ∈ A) : h x ∈ B ∧ β (h x) = γ x :=
    invFunOn_pos (e ▸ mem_image_of_mem γ hx : γ x ∈ β '' B)
  refine ⟨h,⟨fun _ hx => (m _ hx).1,fun x hx y hy l =>
    u hx hy ((m x hx).2.symm.trans ((congrArg β l).trans (m y hy).2)),?_⟩,
    fun _ hx => (m _ hx).2.symm,?_⟩
  · intro y hy
    obtain ⟨x,hx,l⟩ := (show β y ∈ γ '' A by rw [e]; exact mem_image_of_mem _ hy)
    exact ⟨x,hx,v (m _ hx).1 hy ((m _ hx).2.trans l)⟩
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  let D := Icc c d \ Metric.ball (h x) ε
  have F : IsClosed (β '' D) :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image_of_continuousOn (K.mono sdiff_subset)).isClosed
  have q : γ x ∈ (β '' D)ᶜ := by
    rintro ⟨t,ht,r⟩
    have z := v (unique _ hx _ ht.1 r) (m _ hx).1 (r.trans (m _ hx).2.symm)
    exact ht.2 (z.symm ▸ Metric.mem_ball_self he)
  obtain ⟨δ,hδ,O⟩ := Metric.mem_nhds_iff.mp (F.isOpen_compl.mem_nhds q)
  obtain ⟨η,p,R⟩ := Metric.continuousWithinAt_iff.mp (G x hx) δ hδ
  refine ⟨η,p,fun t ht i => ?_⟩
  by_contra N
  exact O (R ht i) ⟨h t,⟨T (m _ ht).1,N⟩,(m _ ht).2⟩

theorem p081_l45 (k : Pieces γ a b) (j : Pieces β c d) (u : InjOn γ (Icc a b))
    (v : InjOn β (Icc c d)) (e : Trace γ a b = Trace β c d) :
    ∃ h, BijOn h (Icc a b) (Icc c d) ∧ EqOn γ (β ∘ h) (Icc a b) ∧ ContinuousOn h (Icc a b) :=
  identify (exercise_9_2_1 k) (exercise_9_2_1 j) Subset.rfl u v e (fun _ _ _ ht _ => ht)
abbrev UniqueContinuousClock := @p081_l45 -- 81:45-47 The inverse along an injective compact trace supplies a continuous clock; a nonzero coordinate recovers its slope locally.

theorem exercise_9_2_11_a (k : Regular γ a b) (j : Regular β c d)
    (u : InjOn γ (Icc a b)) (v : InjOn β (Icc c d)) (e : Trace γ a b = Trace β c d) :
    ∃ h, SmoothChange h a b c d ∧ EqOn γ (β ∘ h) (Icc a b) := by
  obtain ⟨h,m,E,C⟩ := p081_l45 k.pieces j.pieces u v e
  exact ⟨h,⟨regularLift k j C m.mapsTo m.injOn E,m⟩,E⟩
abbrev InjectiveSmoothClock := @exercise_9_2_11_a -- 81:40-47 Compute relative clock slopes as quotients in any locally nonstationary coordinate, including at endpoints.

private theorem closedClock (k : Pieces γ a b) (j : Pieces β c d)
    (u : InjOn γ (Ico a b)) (v : InjOn β (Ico c d)) (g : γ a = γ b)
    (f : β c = β d) (r : γ a = β c) (e : Trace γ a b = Trace β c d) :
    ∃ h, BijOn h (Icc a b) (Icc c d) ∧ EqOn γ (β ∘ h) (Icc a b) ∧ ContinuousOn h (Icc a b) := by
  have avoid {x y : ℝ} {δ : ℝ → E n} (p : x < y) (i : InjOn δ (Ico x y)) (t) (ht : t ∈ Ioo x y) :
      δ t ≠ δ x := fun l => ht.1.ne' (i ⟨ht.1.le,ht.2⟩ ⟨le_rfl,p⟩ l)
  have only {x y : ℝ} {δ : ℝ → E n} (h : δ x = δ y) {z t} (hz : z ≠ δ x)
      (ht : t ∈ Icc x y) (l : δ t = z) : t ∈ Ioo x y := by
    refine ⟨ht.1.lt_of_ne (fun q => hz (l.symm.trans (congrArg δ q.symm))),
      ht.2.lt_of_ne (fun q => hz (l.symm.trans ((congrArg δ q).trans h.symm)))⟩
  have A (x) (hx : x ∈ Ioo a b) : γ x ≠ β c := r ▸ avoid k.1 u x hx
  have B (x) (hx : x ∈ Ioo c d) : β x ≠ γ a := r.symm ▸ avoid j.1 v x hx
  have E : γ '' Ioo a b = β '' Ioo c d := by
    ext z; constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht,l⟩ := e.subset (mem_image_of_mem γ (Ioo_subset_Icc_self hx))
      exact ⟨t,only f (A _ hx) ht l,l⟩
    rintro ⟨x,hx,rfl⟩
    obtain ⟨t,ht,l⟩ := e.symm.subset (mem_image_of_mem β (Ioo_subset_Icc_self hx))
    exact ⟨t,only g (B _ hx) ht l,l⟩
  obtain ⟨h,m,H,C⟩ := identify ((exercise_9_2_1 k).mono Ioo_subset_Icc_self)
    (exercise_9_2_1 j) Ioo_subset_Icc_self (u.mono Ioo_subset_Ico_self)
    (v.mono Ioo_subset_Ico_self) E (fun _ hx _ ht l => only f (A _ hx) ht l)
  have lift (L R : ℝ) (o : (L = c ∧ R = d) ∨ (L = d ∧ R = c))
      (i : (L = c ∧ StrictMonoOn h (Ioo a b)) ∨ (L = d ∧ StrictAntiOn h (Ioo a b))) :
      ∃ h, BijOn h (Icc a b) (Icc c d) ∧ EqOn γ (β ∘ h) (Icc a b) ∧ ContinuousOn h (Icc a b) := by
    let h' := fun x => if x = a then L else if x = b then R else h x
    have p := k.1
    have q := j.1
    have D (x) (hx : x ∈ Icc a b) : x = a ∨ x = b ∨ x ∈ Ioo a b := by
      simp only [mem_Icc,mem_Ioo] at *; grind
    have U (x) (hx : x ∈ Ioo a b) : h' x = h x := by simp [h',hx.1.ne',hx.2.ne]
    have limits (x) (hx : x ∈ Ioo a b) : c < h x ∧ h x < d := m.mapsTo hx
    have T : StrictMonoOn h' (Icc a b) ∨ StrictAntiOn h' (Icc a b) := by
      rcases i with ⟨eq,i⟩|⟨eq,i⟩
      · have l : R = d := by grind
        left; intro x hx y hy xy
        rcases D x hx with rfl|rfl|X <;> rcases D y hy with rfl|rfl|Y <;>
          first | exact (U _ X).trans_lt ((i X Y xy).trans_eq (U _ Y).symm)
                | simp [h',eq,l,ne_of_lt p,ne_of_gt p] <;> grind [mem_Ioo,mem_Icc,limits]
      · have l : R = c := by grind
        right; intro x hx y hy xy
        rcases D x hx with rfl|rfl|X <;> rcases D y hy with rfl|rfl|Y <;>
          first | exact (U _ Y).trans_lt ((i X Y xy).trans_eq (U _ X).symm)
                | simp [h',eq,l,ne_of_lt p,ne_of_gt p] <;> grind [mem_Ioo,mem_Icc,limits]
    have J : BijOn h' (Icc a b) (Icc c d) := by
      refine ⟨?_,T.elim StrictMonoOn.injOn StrictAntiOn.injOn,?_⟩
      · intro x hx
        rcases D x hx with rfl|rfl|t
        · simp [h']; grind [mem_Icc]
        · simp [h',p.ne']; grind [mem_Icc]
        rw [U x t]; exact Ioo_subset_Icc_self (m.mapsTo t)
      intro y hy
      by_cases z : y ∈ Ioo c d
      · obtain ⟨x,hx,t⟩ := m.surjOn z
        exact ⟨x,Ioo_subset_Icc_self hx,(U _ hx).trans t⟩
      have : y = L ∨ y = R := by grind [mem_Ioo,mem_Icc]
      rcases this with rfl|rfl
      · exact ⟨a,left_mem_Icc.mpr p.le,by simp [h']⟩
      exact ⟨b,right_mem_Icc.mpr p.le,by simp [h',p.ne']⟩
    refine ⟨h',J,?_,Lebl.BasicAnalysis1.Chapter03.orderContinuous
      (T.imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn) (by rw [J.image_eq]; exact ordConnected_Icc)⟩
    intro x hx
    rcases D x hx with rfl|rfl|t
    · simp [h']; grind
    · simp [h',p.ne']; grind
    rw [comp_apply,U x t]; exact H t
  rcases C.strictMonoOn_of_injOn_Ioo k.1 m.injOn with i|i
  · exact lift c d (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,i⟩)
  exact lift d c (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,i⟩)

theorem exercise_9_2_11_b (k : Regular γ a b) (j : Regular β c d) (u : InjOn γ (Ico a b))
    (v : InjOn β (Ico c d)) (g : γ a = γ b) (f : β c = β d) (r : γ a = β c)
    (e : Trace γ a b = Trace β c d) : ∃ h, SmoothChange h a b c d ∧ EqOn γ (β ∘ h) (Icc a b) := by
  obtain ⟨h,m,E,C⟩ := closedClock k.pieces j.pieces u v g f r e
  exact ⟨h,⟨regularLift k j C m.mapsTo m.injOn E,m⟩,E⟩
abbrev BasedSmoothClock := @exercise_9_2_11_b -- 81:48-49 Delete the basepoint, identify the open arcs and fill the two ends according to monotonicity.

theorem exercise_9_2_11_c (k : Pieces γ a b) (j : Pieces β c d) (e : Trace γ a b = Trace β c d)
    (s : InjOn γ (Icc a b) ∧ InjOn β (Icc c d) ∨
      InjOn γ (Ico a b) ∧ InjOn β (Ico c d) ∧ γ a = γ b ∧ β c = β d ∧ γ a = β c) :
    ∃ h, Change h a b c d ∧ EqOn γ (β ∘ h) (Icc a b) := by
  obtain ⟨h,m,H,C⟩ := s.elim (fun t => p081_l45 k j t.1 t.2 e)
    (fun t => closedClock k j t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 e)
  obtain ⟨p,S,F,A⟩ := k
  obtain ⟨_,T,G,B⟩ := j
  refine ⟨h,⟨⟨p,S ∪ (invFunOn h (Icc a b) '' T),F.union (G.image _),?_⟩,m⟩,H⟩
  intro x y l i r w
  have sub := Icc_subset_Icc l r
  have X := sub (left_mem_Icc.mpr i.le)
  have Y := sub (right_mem_Icc.mpr i.le)
  have U := A x y l i r (fun _ ht a => w _ ht (.inl a))
  have D := C.mono sub
  have R {a' b' : ℝ} (E : h '' Ioo x y = Ioo a' b') (M : MapsTo h (Icc x y) (Icc a' b'))
      (l' : c ≤ a') (r' : b' ≤ d) (p' : a' < b') : Regular h x y := by
    refine regularLift U (B a' b' l' p' r' ?_) D M (m.injOn.mono sub) (H.mono sub)
    rw [← E]
    rintro _ ⟨u,hu,rfl⟩ a
    exact w u hu (.inr ⟨_,a,m.injOn.leftInvOn_invFunOn (sub (Ioo_subset_Icc_self hu))⟩)
  rcases C.strictMonoOn_of_injOn_Icc' p.le m.injOn with t|t
  · exact R (D.image_Ioo_of_strictMonoOn i.le (t.mono sub))
      (fun _ z => ⟨t.monotoneOn X (sub z) z.1,t.monotoneOn (sub z) Y z.2⟩)
      (m.mapsTo X).1 (m.mapsTo Y).2 (t X Y i)
  exact R (D.image_Ioo_of_strictAntiOn i.le (t.mono sub))
    (fun _ z => ⟨t.antitoneOn (sub z) Y z.2,t.antitoneOn X (sub z) z.1⟩)
    (m.mapsTo Y).1 (m.mapsTo X).2 (t X Y i)
abbrev PiecewiseTraceClock := @exercise_9_2_11_c -- 81:50-52 Refine both sets of breaks through the continuous clock, then use the coordinate lift on each cell.

end Lebl.BasicAnalysis2.Chapter09
