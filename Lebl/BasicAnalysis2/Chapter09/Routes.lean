import Lebl.BasicAnalysis2.Chapter09.Circle
import Lebl.BasicAnalysis2.Chapter09.Matching

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Chapter08
variable {n : ℕ} {U : Set (E n)} {x y z : E n} {ω : Form n} {a b c d r s : ℝ}
  {γ β : ℝ → E n}

theorem onImage (w : OneFormOn ω U) (m : MapsTo γ (Icc a b) U) :
    OneFormOn ω (Trace γ a b) := fun i => (w i).mono (mapsTo_iff_image_subset.mp m)

def shift (b c t : ℝ) := t-b+c

theorem shiftChange (b : ℝ) (p : c < d) : Change (shift b c) b (b+d-c) c d := by
  have j : Regular (shift b c) b (b+d-c) :=
    ⟨by linarith,fun _ => 1,⟨fun t _ =>
      (((hasDerivAt_id' t).sub_const b).add_const c).hasDerivWithinAt,continuousOn_const⟩,
      fun _ _ => one_ne_zero⟩
  refine ⟨j.pieces,?_,?_,?_⟩
  · intro t ht; unfold shift; constructor <;> linarith [ht.1,ht.2]
  · intro x _ y _ h; unfold shift at h; linarith
  intro t ht
  exact ⟨b+t-c,⟨by linarith [ht.1],by linarith [ht.2]⟩,by unfold shift; ring⟩

theorem spliceImage (p : a < b) (q : b < c) (h : γ b = β b) :
    Trace (splice γ β b) a c = Trace γ a b ∪ Trace β b c := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases le_or_gt t b with l|l
    · exact .inl ⟨t,⟨ht.1,l⟩,(if_pos l).symm⟩
    exact .inr ⟨t,⟨l.le,ht.2⟩,(if_neg l.not_ge).symm⟩
  rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
  · exact ⟨t,⟨ht.1,ht.2.trans q.le⟩,if_pos ht.2⟩
  refine ⟨t,⟨p.le.trans ht.1,ht.2⟩,?_⟩
  rcases ht.1.eq_or_lt with rfl|e
  · simp [splice,h]
  exact if_neg e.not_ge

private theorem moveSeam {F : E n → ℝ} (k : Pieces γ a b) (j : Pieces β c d)
    (v : InjOn β (Ico c d)) (g : γ a = γ b) (f : β c = β d)
    (e : Trace γ a b = Trace β c d) (w : OneFormOn ω (Trace γ a b))
    (C : ContinuousOn F (Trace γ a b)) :
    ∃ (δ : ℝ → E n) (l r : ℝ), Pieces δ l r ∧ InjOn δ (Ico l r) ∧ δ l = δ r ∧ γ a = δ l ∧
      Trace γ a b = Trace δ l r ∧ Work ω δ l r = Work ω β c d ∧ Along F δ l r = Along F β c d := by
  by_cases B : γ a = β c
  · exact ⟨β,c,d,j,v,f,B,e,rfl,rfl⟩
  obtain ⟨t,ht,E⟩ := e.subset (mem_image_of_mem γ (left_mem_Icc.mpr k.1.le))
  have l := ht.1.lt_of_ne (fun r => B (E.symm.trans (congrArg β r.symm)))
  have r := ht.2.lt_of_ne (fun r => B (E.symm.trans ((congrArg β r).trans f.symm)))
  let D := splice β (β ∘ shift d c) d
  have H : β d = (β ∘ shift d c) d := by simp [shift,f]
  have J := shiftChange d l
  have X := j.restrict l.le r le_rfl
  have Y := j.restrict le_rfl l r.le
  obtain ⟨P,I⟩ := exercise_9_2_12 X (proposition_9_2_6 Y J) H
  have T : Trace D t (d+t-c) = Trace β c d := by
    unfold D
    rw [spliceImage r J.1.1 H,p073_l35 J]
    unfold Trace p072_l12
    rw [← image_union,union_comm,Icc_union_Icc_eq_Icc l.le r.le]
  have W : OneFormOn ω (Trace D t (d+t-c)) := by rw [T,← e]; exact w
  have K : Work ω D t (d+t-c) = Work ω β c d := by
    rw [I ω W,exercise_9_2_4_b Y J (onImage (e ▸ w : OneFormOn ω (Trace β c d))
      (fun x hx => ⟨x,⟨hx.1,hx.2.trans r.le⟩,rfl⟩)),
      (proposition_9_2_10 j ⟨l,r⟩ (e ▸ w)).2.2]
    simp [shift,show d+t-c-d+c = t by ring,add_comm]
  have A : Along F D t (d+t-c) = Along F β c d := by
    have C' : ContinuousOn F (Trace β c d) := e ▸ C
    have C₁ : ContinuousOn F (Trace β c t) := C'.mono (image_mono (Icc_subset_Icc le_rfl r.le))
    have C₂ : ContinuousOn F (Trace β t d) := C'.mono (image_mono (Icc_subset_Icc l.le le_rfl))
    have Y' := proposition_9_2_6 Y J
    have U : Along F D t d = Along F β t d :=
      integralCongr X (alongOn C₂) (mapsTo_image _ _) (fun _ ht => if_pos ht.2)
    have V : Along F D d (d+t-c) = Along F (β ∘ shift d c) d (d+t-c) := by
      apply integralCongr Y' (alongOn C₁) (fun _ h => ⟨_,J.2.mapsTo h,rfl⟩)
      intro x hx
      rcases hx.1.eq_or_lt with rfl|h
      · simp only [D,splice,if_pos le_rfl,H]
      exact if_neg h.not_ge
    rw [(exercise_9_2_6 P ⟨r.le,J.1.1.le⟩ (T.symm ▸ C' : ContinuousOn F (Trace D t (d+t-c)))).2,
      U,V,proposition_9_2_15 Y J C₁,(exercise_9_2_6 j ht C').2,add_comm]
  refine ⟨D,t,d+t-c,P,?_,?_,?_,e.trans T.symm,K,A⟩
  · let h := fun x => if x < d then x else shift d c x
    have Z (x) (hx : x ∈ Ico t (d+t-c)) : h x ∈ Ico c d ∧ D x = β (h x) := by
      rcases lt_trichotomy x d with m|m|m
      · exact ⟨by simp [h,m,l.le.trans hx.1],by simp [D,h,splice,m,m.le]⟩
      · subst x; simp [D,h,splice,shift,f,j.1]
      simp [D,h,shift,splice,m.not_ge,m.not_gt]; constructor <;> linarith [hx.2]
    intro x hx y hy z
    have L := v (Z _ hx).1 (Z _ hy).1 (((Z _ hx).2.symm.trans z).trans (Z _ hy).2)
    unfold h shift at L; split_ifs at L <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · simp [D,splice,r.le,J.1.1.not_ge,shift,show d+t-c-d+c = t by ring]
  simp [D,splice,r.le,E]

private theorem arcNotLoop (k : Pieces γ a b) (j : Pieces β c d) (u : InjOn γ (Ico a b))
    (g : γ a = γ b) (v : InjOn β (Icc c d)) (e : Trace γ a b = Trace β c d) : False := by
  have E : γ '' Ico a b = β '' Icc c d := by
    refine Eq.trans (subset_antisymm (image_mono Ico_subset_Icc_self) ?_) e
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.2.eq_or_lt with rfl|h
    · exact ⟨a,⟨le_rfl,k.1⟩,g⟩
    exact ⟨t,⟨ht.1,h⟩,rfl⟩
  obtain ⟨h,m,_,C⟩ := identify ((exercise_9_2_1 k).mono Ico_subset_Icc_self)
    (exercise_9_2_1 j) Subset.rfl u v E (fun _ _ _ ht _ => ht)
  obtain ⟨x,hx,l⟩ := m.surjOn (left_mem_Icc.mpr j.1.le)
  obtain ⟨y,hy,r⟩ := m.surjOn (right_mem_Icc.mpr j.1.le)
  obtain ⟨z,hz,hb⟩ := exists_between (max_lt hx.2 hy.2)
  have sub : Icc a (max x y) ⊆ Ico a b :=
    fun _ ht => ⟨ht.1,ht.2.trans_lt (hz.trans hb)⟩
  have W := isPreconnected_Icc.intermediate_value
    (show x ∈ Icc a (max x y) from ⟨hx.1,le_max_left ..⟩) ⟨hy.1,le_max_right ..⟩ (C.mono sub)
  rw [l,r] at W
  have Z : z ∈ Ico a b := ⟨hx.1.trans ((le_max_left ..).trans hz.le),hb⟩
  obtain ⟨t,ht,H⟩ := W (m.mapsTo Z)
  exact hz.not_ge ((m.injOn (sub ht) Z H) ▸ ht.2)

theorem p074_l16_corrected {F : E n → ℝ} (k : Pieces γ a b) (j : Pieces β c d)
    (u : SimplePath γ a b) (v : SimplePath β c d) (e : Trace γ a b = Trace β c d)
    (w : OneFormOn ω (Trace γ a b)) (C : ContinuousOn F (Trace γ a b)) :
    ∃ (δ : ℝ → E n) (l r : ℝ) (h : ℝ → ℝ), Pieces δ l r ∧ Change h a b l r ∧ EqOn γ (δ ∘ h) (Icc a b) ∧
      Trace γ a b = Trace δ l r ∧ Work ω δ l r = Work ω β c d ∧ Along F δ l r = Along F β c d := by
  rcases u with u|⟨u,g⟩ <;> rcases v with v|⟨v,f⟩
  · obtain ⟨h,H,E⟩ := exercise_9_2_11_c k j e (.inl ⟨u,v⟩)
    exact ⟨β,c,d,h,j,H,E,e,rfl,rfl⟩
  · exact (arcNotLoop j k v f u e.symm).elim
  · exact (arcNotLoop k j u g v e).elim
  obtain ⟨δ,l,r,p,i,q,B,t,K,A⟩ := moveSeam k j v g f e w C
  obtain ⟨h,H,E⟩ := exercise_9_2_11_c k p t (.inr ⟨u,i,g,q,B⟩)
  exact ⟨δ,l,r,h,p,H,E,t,K,A⟩
abbrev SimpleTraceClockAfterRebasing := @p074_l16_corrected -- 74:16-17 A bijective interval clock suffices after moving the starting point of a simple loop; the move preserves both kinds of integral.

theorem p077_l03 (k : Pieces γ a b) (j : Pieces β c d) (u : SimplePath γ a b)
    (v : SimplePath β c d) (e : Trace γ a b = Trace β c d) (w : OneFormOn ω (Trace γ a b)) :
    Work ω γ a b = Work ω β c d ∨ Work ω γ a b = -Work ω β c d := by
  obtain ⟨δ,l,r,H,p,J,M,t,K,_⟩ := p074_l16_corrected k j u v e w (continuousOn_const (c := (1:ℝ)))
  have W : OneFormOn ω (Trace δ l r) := t ▸ w
  have Q : Work ω γ a b = Work ω (δ ∘ H) a b :=
    integralCongr (proposition_9_2_6 p J) (workOn W) (fun x hx => ⟨_,J.2.mapsTo hx,rfl⟩) M
  rw [Q,← K]
  exact (em (Preserves H a b)).imp (proposition_9_2_12 p J W).1 (proposition_9_2_12 p J W).2
abbrev SimpleTraceWork := @p077_l03 -- 77:3-10 Simple presentations differ at most by the orientation sign; a closed path may also move its starting point.

theorem exercise_9_2_13 (k : Pieces γ a b) (j : Pieces β c d) (u : InjOn γ (Ico a b))
    (v : InjOn β (Ico c d)) (g : γ a = γ b) (f : β c = β d)
    (e : Trace γ a b = Trace β c d) (w : OneFormOn ω (Trace γ a b)) :
    Work ω γ a b = Work ω β c d ∨ Work ω γ a b = -Work ω β c d :=
  p077_l03 k j (.inr ⟨u,g⟩) (.inr ⟨v,f⟩) e w
abbrev ClosedTraceOrientation := @exercise_9_2_13 -- 82:21-42 Move the seam by shifting and splicing the two restrictions before matching the based loops.

theorem p079_l59 {F : E n → ℝ} (k : Pieces γ a b) (j : Pieces β c d) (u : SimplePath γ a b)
    (v : SimplePath β c d) (e : Trace γ a b = Trace β c d) (C : ContinuousOn F (Trace γ a b)) :
    Along F γ a b = Along F β c d := by
  obtain ⟨δ,l,r,H,p,J,M,t,_,A⟩ := p074_l16_corrected (ω := fun _ _ => 0) k j u v e
    (fun _ => continuousOn_const) C
  have W : ContinuousOn F (Trace δ l r) := t ▸ C
  exact (integralCongr (proposition_9_2_6 p J) (alongOn W)
    (fun x hx => ⟨_,J.2.mapsTo hx,rfl⟩) M).trans ((proposition_9_2_15 p J W).trans A)
abbrev SimpleTraceMass := @p079_l59 -- 79:59-65 Neither orientation nor seam choice matters for scalar integration along a simple curve.

theorem p079_l97 {Γ : Set (E n)} (h : HasCurveLength Γ r) (i : HasCurveLength Γ s) : r = s := by
  obtain ⟨γ,a,b,k,u,rfl,rfl⟩ := h
  obtain ⟨β,c,d,j,v,e,rfl⟩ := i
  exact p079_l59 k j u v e.symm continuousOn_const
abbrev UniqueTraceLength := @p079_l97 -- 79:89-98 The length relation is single-valued by scalar invariance at constant weight one.

def Trip (ω : Form n) (U : Set (E n)) (x y : E n) (r : ℝ) :=
  ∃ (γ : ℝ → E n) (a b : ℝ), Pieces γ a b ∧ MapsTo γ (Icc a b) U ∧
    γ a = x ∧ γ b = y ∧ Work ω γ a b = r

def p083_l08 (ω : Form n) (U : Set (E n)) :=
  ∀ ⦃x y r s⦄, Trip ω U x y r → Trip ω U x y s → r = s
abbrev Independent := @p083_l08 -- 83:8-17 Equal endpoints determine the work, regardless of parameter intervals.

open scoped Classical in
def p083_l17 (ω : Form n) (U : Set (E n)) (x y : E n) : ℝ :=
  if h : ∃ r, Trip ω U x y r then h.choose else 0
abbrev EndpointWork := @p083_l17 -- 83:17-28 Select a path value when one exists; the empty traversal costs zero.

def p083_l71 (U : Set (E n)) :=
  ∀ x ∈ U, ∀ y ∈ U, x = y ∨ ∃ (γ : ℝ → E n) (a b : ℝ),
    Pieces γ a b ∧ MapsTo γ (Icc a b) U ∧ γ a = x ∧ γ b = y
abbrev Joined := @p083_l71 -- 83:71-76 Use regular pieces to join distinct points and allow the empty traversal for a point to itself.

theorem Trip.reverse (w : OneFormOn ω U) (k : Trip ω U x y r) : Trip ω U y x (-r) := by
  obtain ⟨γ,a,b,p,m,rfl,rfl,rfl⟩ := k
  obtain ⟨j,u⟩ := reverseClock p.1
  exact ⟨_,a,b,proposition_9_2_6 p j,m.comp j.2.mapsTo,by simp,by simp,
    exercise_9_2_4_a p j u (onImage w m)⟩

theorem Trip.append (w : OneFormOn ω U) (k : Trip ω U x y r) (j : Trip ω U y z s) :
    Trip ω U x z (r+s) := by
  obtain ⟨γ,a,b,p,m,rfl,rfl,rfl⟩ := k
  obtain ⟨β,c,d,q,M,l,rfl,rfl⟩ := j
  have J := shiftChange b q.1
  have h : γ b = (β ∘ shift b c) b := by simp [shift,l]
  obtain ⟨P,I⟩ := exercise_9_2_12 p (proposition_9_2_6 q J) h
  have t : Trace (splice γ (β ∘ shift b c) b) a (b+d-c) ⊆ U := by
    rw [spliceImage p.1 J.1.1 h,p073_l35 J]
    exact union_subset (mapsTo_iff_image_subset.mp m) (mapsTo_iff_image_subset.mp M)
  refine ⟨_,_,_,P,mapsTo_iff_image_subset.mpr t,if_pos p.1.le,
    by simp [splice,J.1.1.not_ge,shift,show b+d-c-b+c = d by ring],?_⟩
  rw [I ω (fun i => (w i).mono t),exercise_9_2_4_b q J (onImage w M)]
  simp [shift,show b+d-c-b+c = d by ring]

theorem p085_l105 (w : OneFormOn ω U) (k : Trip ω U x y r) (j : Trip ω U x y s) :
    Trip ω U x x (r-s) := by
  rw [sub_eq_add_neg]; exact Trip.append w k (Trip.reverse w j)
abbrev ReturnAlongSecond := @p085_l105 -- 85:105-86:24 Travel back along the second arc to obtain a loop with work the difference of the two costs.

def Reach (U : Set (E n)) (x y : E n) := x = y ∨ ∃ r, Trip (fun _ _ => 0) U x y r

theorem Reach.trans (h : Reach U x y) (k : Reach U y z) : Reach U x z := by
  rcases h with rfl|⟨r,u⟩
  · exact k
  rcases k with rfl|⟨s,v⟩
  · exact .inr ⟨_,u⟩
  exact .inr ⟨_,Trip.append (fun _ => continuousOn_const) u v⟩

theorem viaSegment (h : segment ℝ x y ⊆ U) : Reach U x y := by
  by_cases e : x = y
  · exact .inl e
  rw [← (example_9_2_18 x y).1] at h
  exact .inr ⟨_,_,_,_,(chordRegular e).pieces,mapsTo_iff_image_subset.mpr h,
    by simp [chord],by simp [chord],rfl⟩

theorem exercise_9_3_8_a (o : IsOpen U) (h : IsPreconnected U) : Joined U := by
  intro x hx y hy
  let A := {z | z ∈ U ∧ Reach U x z}
  let B := {z | z ∈ U ∧ ¬Reach U x z}
  have u : IsOpen A := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨δ,p,m⟩ := Metric.isOpen_iff.mp o z hz.1
    exact ⟨δ,p,fun t ht => ⟨m ht,hz.2.trans (viaSegment
      (((convex_ball z δ).segment_subset (Metric.mem_ball_self p) ht).trans m))⟩⟩
  have v : IsOpen B := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨δ,p,m⟩ := Metric.isOpen_iff.mp o z hz.1
    exact ⟨δ,p,fun t ht => ⟨m ht,fun l => hz.2 (l.trans (viaSegment
      (((convex_ball z δ).segment_subset ht (Metric.mem_ball_self p)).trans m)))⟩⟩
  have i : U ⊆ A := h.subset_left_of_subset_union u v
    (disjoint_left.mpr fun _ a b => b.2 a.2)
    (fun z hz => (em (Reach U x z)).imp (fun r => ⟨hz,r⟩) (fun r => ⟨hz,r⟩))
    ⟨x,hx,hx,.inl rfl⟩
  rcases (i hy).2 with e|⟨_,γ,a,b,p,m,j,k,_⟩
  · exact .inl e
  exact .inr ⟨γ,a,b,p,m,j,k⟩
abbrev OpenReachability := @exercise_9_3_8_a -- 89:31-34 A small ball lets a segment extend a trip in either direction, separating the reachable points from their complement.

def ContinuousJoins (U : Set (E n)) :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ (γ : ℝ → E n) (a b : ℝ), a ≤ b ∧ ContinuousOn γ (Icc a b) ∧
    MapsTo γ (Icc a b) U ∧ γ a = x ∧ γ b = y

theorem p089_l43 (k : ContinuousJoins U) : IsPreconnected U := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨γ,a,b,p,C,m,rfl,rfl⟩ := k x hx y hy
  exact ⟨_,mapsTo_iff_image_subset.mp m,mem_image_of_mem _ (left_mem_Icc.mpr p),
    mem_image_of_mem _ (right_mem_Icc.mpr p),isPreconnected_Icc.image _ C⟩
abbrev ContinuousJoinsConnected := @p089_l43 -- 89:43-43 No openness is needed to deduce connectedness from continuous joins.

theorem continuousJoins (k : Joined U) : ContinuousJoins U := by
  intro x hx y hy
  rcases k x hx y hy with rfl|⟨γ,a,b,p,m,j,l⟩
  · exact ⟨fun _ => x,0,1,zero_le_one,continuousOn_const,fun _ _ => hx,rfl,rfl⟩
  exact ⟨γ,a,b,p.1.le,exercise_9_2_1 p,m,j,l⟩

theorem exercise_9_3_8_b (k : Joined U) : IsPreconnected U := p089_l43 (continuousJoins k)
abbrev PiecewiseJoinsConnected := @exercise_9_3_8_b -- 89:35-38 The preconnected trace joining two points cannot cross an open separation.

theorem exercise_9_3_9 (o : IsOpen U) : ContinuousJoins U ↔ Joined U :=
  ⟨fun k => exercise_9_3_8_a o (p089_l43 k),continuousJoins⟩
abbrev TwoPathNotions := @exercise_9_3_9 -- 89:39-43 Continuous joins on an open set can be replaced by regular pieces.

end Lebl.BasicAnalysis2.Chapter09
