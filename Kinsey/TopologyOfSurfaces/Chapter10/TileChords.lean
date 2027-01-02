import Kinsey.TopologyOfSurfaces.Chapter10.PlaneCuts
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Complex.Convex

/-!
Chords of a planar loop along a straight line. Points of the inside on the two
sides of the line are parted by one of the chords; points well away from the line
are not parted by a very short chord.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology PlaneLogs Function
open scoped ComplexConjugate
noncomputable section

/-- The point with parameter `t` on the line through `a` in direction `d`. -/
def dot (a d : ℂ) (t : ℝ) : ℂ := a+t*d

/-- The parameter of the nearest point of the line. -/
def mark (a d z : ℂ) : ℝ := (conj d*(z-a)).re/normSq d

/-- Signed distance from the line, up to the length of `d`. -/
def height (a d z : ℂ) : ℝ := (conj d*(z-a)).im

lemma dot_cont (a d : ℂ) : Continuous (dot a d) := by unfold dot; fun_prop

lemma mark_cont (a d : ℂ) : Continuous (mark a d) := by unfold mark; fun_prop

lemma height_cont (a d : ℂ) : Continuous (height a d) := by unfold height; fun_prop

lemma height_dot (a d : ℂ) (t : ℝ) : height a d (dot a d t) = 0 := by
  simp [height,dot]
  ring

lemma mark_dot (a : ℂ) {d : ℂ} (hd : d ≠ 0) (t : ℝ) : mark a d (dot a d t) = t := by
  have n : normSq d ≠ 0 := normSq_eq_zero.not.mpr hd
  rw [mark,div_eq_iff n]
  simp [dot,normSq_apply]
  ring

lemma dot_mark (a : ℂ) {d z : ℂ} (hd : d ≠ 0) (h : height a d z = 0) :
    dot a d (mark a d z) = z := by
  have n : ((normSq d : ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSq_eq_zero.not.mpr hd)
  have e : (((conj d*(z-a)).re : ℝ):ℂ) = conj d*(z-a) := Complex.ext (by simp) (by
    rw [ofReal_im]; exact h.symm)
  rw [dot,mark,ofReal_div,e]
  have c : conj d*d = ((normSq d : ℝ):ℂ) := by rw [mul_comm,mul_conj]
  rw [div_mul_eq_mul_div,show conj d*(z-a)*d = (z-a)*(conj d*d) by ring,c,
    mul_div_cancel_right₀ _ n]
  ring

lemma height_diff (a d z w : ℂ) : |height a d z - height a d w| ≤ ‖d‖*‖z-w‖ := by
  have e : height a d z - height a d w = (conj d*(z-w)).im := by
    rw [height,height,← sub_im]
    congr 1
    ring
  rw [e]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]

/-- A closed piece of the line. -/
def rung (a d : ℂ) (s t : ℝ) : Set ℂ := dot a d '' Icc s t

lemma rung_segment (a d : ℂ) {s t : ℝ} (h : s ≤ t) :
    rung a d s t = segment ℝ (dot a d s) (dot a d t) := by
  have e : dot a d = AffineMap.lineMap (k := ℝ) a (a+d) := by
    funext t
    simp [dot,AffineMap.lineMap_apply,add_comm]
  rw [rung,e,← segment_eq_Icc h]
  exact image_segment ℝ _ s t

lemma rung_closed (a d : ℂ) (s t : ℝ) : IsClosed (rung a d s t) :=
  (isCompact_Icc.image (dot_cont a d)).isClosed

/-- A chord of a loop along the line. -/
structure Chord (C : Set ℂ) (a d : ℂ) (s t : ℝ) : Prop where
  lt : s < t
  left : dot a d s ∈ C
  right : dot a d t ∈ C
  mid : ∀ r ∈ Ioo s t, dot a d r ∈ inside C

lemma Chord.meets {C : Set ℂ} {a d : ℂ} {s t : ℝ} (h : Chord C a d s t) {z : ℂ}
    (hz : z ∈ rung a d s t) (k : z ∈ C) : z = dot a d s ∨ z = dot a d t := by
  obtain ⟨r,hr,rfl⟩ := hz
  rcases hr.1.eq_or_lt with rfl | a1
  · exact Or.inl rfl
  rcases hr.2.eq_or_lt with rfl | a2
  · exact Or.inr rfl
  exact absurd k (h.mid r ⟨a1,a2⟩).1

lemma Chord.same {C : Set ℂ} {a d : ℂ} {s t s' t' r : ℝ} (h : Chord C a d s t)
    (k : Chord C a d s' t') (hr : r ∈ Icc s t) (kr : r ∈ Icc s' t') (n : dot a d r ∉ C) :
    s = s' ∧ t = t' := by
  have go {s t s' t' : ℝ} (h : Chord C a d s t) (k : Chord C a d s' t') (hr : r ∈ Icc s t)
      (kr : r ∈ Icc s' t') : s' ≤ s ∧ t ≤ t' := by
    have a1 : r ≠ s := fun e => n (e ▸ h.left)
    have a2 : r ≠ t := fun e => n (e ▸ h.right)
    have b1 : r ≠ s' := fun e => n (e ▸ k.left)
    have b2 : r ≠ t' := fun e => n (e ▸ k.right)
    constructor
    · by_contra l
      exact (h.mid s' ⟨not_le.mp l,lt_of_le_of_lt kr.1 (hr.2.lt_of_ne a2)⟩).1 k.left
    · by_contra l
      exact (h.mid t' ⟨lt_of_lt_of_le (hr.1.lt_of_ne a1.symm) kr.2,not_le.mp l⟩).1 k.right
  exact ⟨le_antisymm (go k h kr hr).1 (go h k hr kr).1,
    le_antisymm (go h k hr kr).2 (go k h kr hr).2⟩

private lemma exit {C : Set ℂ} (h : Loop C) {b d : ℂ} (hd : d ≠ 0) (hb : b ∈ inside C) :
    ∃ t > 0, dot b d t ∈ C ∧ ∀ r ∈ Ico (0:ℝ) t, dot b d r ∈ inside C := by
  have b0 : dot b d 0 = b := by simp [dot]
  let H := Ici (0:ℝ) ∩ dot b d ⁻¹' C
  have cH : IsClosed H := isClosed_Ici.inter (h.closed.preimage (dot_cont b d))
  have nH : H.Nonempty := by
    by_contra n
    have sub : dot b d '' Ici 0 ⊆ inside C := by
      refine stay_inside h (isPreconnected_Ici.image _ (dot_cont b d).continuousOn) ?_
        ⟨0,self_mem_Ici,b0⟩ hb
      rintro _ ⟨t,ht,rfl⟩ k
      exact n ⟨t,ht,k⟩
    obtain ⟨M,hM⟩ := (inside_bounded h).exists_norm_le
    have M0 : 0 ≤ M := (norm_nonneg b).trans (hM b hb)
    have d0 := norm_pos_iff.mpr hd
    have t0 : 0 ≤ (M+‖b‖+1)/‖d‖ := by positivity
    have := hM _ (sub ⟨(M+‖b‖+1)/‖d‖,t0,rfl⟩)
    have e : ‖(((M+‖b‖+1)/‖d‖ : ℝ):ℂ)*d‖ = M+‖b‖+1 := by
      rw [norm_mul,norm_real,Real.norm_of_nonneg t0,div_mul_cancel₀ _ d0.ne']
    have := norm_sub_le (dot b d ((M+‖b‖+1)/‖d‖)) b
    rw [show dot b d ((M+‖b‖+1)/‖d‖)-b = (((M+‖b‖+1)/‖d‖ : ℝ):ℂ)*d by simp [dot],e] at this
    linarith
  have bb : BddBelow H := ⟨0,fun t ht => ht.1⟩
  have m := cH.csInf_mem nH bb
  have least (r : ℝ) (hr : r ∈ Ico 0 (sInf H)) : dot b d r ∉ C :=
    fun k => not_le.mpr hr.2 (csInf_le bb ⟨hr.1,k⟩)
  have pos : 0 < sInf H := m.1.lt_of_ne fun e => hb.1 (by
    have := m.2
    rw [← e] at this
    exact b0 ▸ this)
  refine ⟨_,pos,m.2,fun r hr => ?_⟩
  exact stay_inside h (isPreconnected_Ico.image _ (dot_cont b d).continuousOn)
    (by rintro _ ⟨r,hr,rfl⟩; exact least r hr) ⟨0,⟨le_rfl,pos⟩,b0⟩ hb ⟨r,hr,rfl⟩

/-- Each inside point of the line is on a chord. -/
lemma chord_at {C : Set ℂ} (h : Loop C) {a d : ℂ} (hd : d ≠ 0) {r : ℝ}
    (hr : dot a d r ∈ inside C) : ∃ s t, Chord C a d s t ∧ r ∈ Ioo s t := by
  obtain ⟨t,t0,ht,it⟩ := exit h hd hr
  obtain ⟨s,s0,hs,is⟩ := exit h (neg_ne_zero.mpr hd) hr
  have e1 (x : ℝ) : dot (dot a d r) d x = dot a d (r+x) := by simp [dot]; ring
  have e2 (x : ℝ) : dot (dot a d r) (-d) x = dot a d (r-x) := by simp [dot]; ring
  refine ⟨r-s,r+t,⟨by linarith,e2 s ▸ hs,e1 t ▸ ht,fun x hx => ?_⟩,by linarith,by linarith⟩
  rcases le_total r x with l | l
  · have := it (x-r) ⟨by linarith,by linarith [hx.2]⟩
    rwa [e1,add_sub_cancel] at this
  · have := is (r-x) ⟨by linarith,by linarith [hx.1]⟩
    rwa [e2,sub_sub_cancel] at this

/-- `y` can be reached from `x` off `M`. -/
def Join (M : Set ℂ) (x y : ℂ) : Prop := y ∈ connectedComponentIn Mᶜ x

lemma Join.mono {M N : Set ℂ} {x y : ℂ} (h : Join N x y) (s : M ⊆ N) : Join M x y :=
  connectedComponentIn_mono x (compl_subset_compl.mpr s) h

lemma join_of {M T : Set ℂ} (hT : IsPreconnected T) (d : ∀ z ∈ T, z ∉ M) {x y : ℂ}
    (hx : x ∈ T) (hy : y ∈ T) : Join M x y := hT.subset_connectedComponentIn hx d hy

lemma trapped {C M : Set ℂ} (h : Loop C) (s : C ⊆ M) {x : ℂ} (hx : x ∈ inside C) :
    connectedComponentIn Mᶜ x ⊆ inside C :=
  (connectedComponentIn_mono x (compl_subset_compl.mpr s)).trans (inside_component h hx).le

lemma Loop.preconnected {C : Set ℂ} (h : Loop C) : IsPreconnected C := by
  obtain ⟨f,hf,-,rfl⟩ := h.map
  exact isPreconnected_range hf

lemma Chord.join_conn {C : Set ℂ} (h : Loop C) {a d : ℂ} {s t : ℝ} (k : Chord C a d s t) :
    IsPreconnected (C ∪ rung a d s t) :=
  h.preconnected.union _ k.left ⟨s,⟨le_rfl,k.lt.le⟩,rfl⟩
    (isPreconnected_Icc.image _ (dot_cont a d).continuousOn)

/-- Some chord parts two inside points on different sides of the line. -/
theorem separating_chord {C : Set ℂ} (h : Loop C) {a d : ℂ} (hd : d ≠ 0) {x y : ℂ}
    (hx : x ∈ inside C) (hy : y ∈ inside C) (ux : height a d x < 0) (uy : 0 < height a d y) :
    ∃ s t, Chord C a d s t ∧ ¬ Join (C ∪ rung a d s t) x y := by
  classical
  by_contra none
  push Not at none
  let I := {p : ℝ × ℝ // Chord C a d p.1 p.2}
  let W (F : Finset I) : Set ℂ := C ∪ ⋃ p ∈ F, rung a d p.1.1 p.1.2
  have cW (F : Finset I) : IsClosed (W F) :=
    h.closed.union (F.finite_toSet.isClosed_biUnion fun p _ => rung_closed a d _ _)
  have bd {M : Set ℂ} (s : C ⊆ M) : IsBounded (connectedComponentIn Mᶜ x) :=
    (inside_bounded h).subset (trapped h s hx)
  have all (F : Finset I) : Join (W F) x y := by
    induction F using Finset.induction_on with
    | empty =>
      refine join_of (inside_connected h).isPreconnected (fun z hz k => ?_) hx hy
      simp only [W,Finset.notMem_empty,iUnion_of_empty,iUnion_empty,union_empty] at k
      exact hz.1 k
    | insert p F n ih =>
      have e : W (insert p F) = W F ∪ (C ∪ rung a d p.1.1 p.1.2) := by
        simp only [W,Finset.set_biUnion_insert]
        ext z; simp only [mem_union]; tauto
      have m : W F ∩ (C ∪ rung a d p.1.1 p.1.2) = C := by
        refine Subset.antisymm ?_ fun z hz => ⟨Or.inl hz,Or.inl hz⟩
        rintro z ⟨k | k,l | l⟩
        · exact k
        · exact k
        · exact l
        · by_contra c
          simp only [mem_iUnion] at k
          obtain ⟨q,hq,r,hr,rfl⟩ := k
          obtain ⟨r',hr',e⟩ := l
          have : r' = r := by rw [← mark_dot a hd r',e,mark_dot a hd]
          subst r'
          obtain ⟨e1,e2⟩ := q.2.same p.2 hr hr' c
          exact n ((Subtype.ext (Prod.ext e1 e2) : q = p) ▸ hq)
      rw [e]
      exact janiszewski (cW F) (h.closed.union (rung_closed a d _ _))
        (by rw [m]; exact h.preconnected) ih (none _ _ p.2)
        (bd fun z hz => Or.inl (Or.inl hz))
  have path := (inside_open h).isConnected_iff_isPathConnected.mp (inside_connected h)
  let γ := (path.joinedIn x hx y hy).somePath
  have hγ (t) : γ t ∈ inside C := (path.joinedIn x hx y hy).somePath_mem t
  let H : Set ℝ := mark a d '' (range γ ∩ height a d ⁻¹' {0})
  have cH : IsCompact H := ((isCompact_range γ.continuous).inter_right
    (isClosed_singleton.preimage (height_cont a d))).image (mark_cont a d)
  obtain ⟨F,hF⟩ := cH.elim_finite_subcover (fun p : I => Ioo p.1.1 p.1.2)
    (fun _ => isOpen_Ioo) (by
      rintro _ ⟨z,⟨⟨t,rfl⟩,hz⟩,rfl⟩
      obtain ⟨s,s',c,m⟩ := chord_at h (a := a) hd (r := mark a d (γ t))
        (by rw [dot_mark a hd hz]; exact hγ t)
      exact mem_iUnion.mpr ⟨⟨(s,s'),c⟩,m⟩)
  let L : Set ℂ := C ∪ {z | z ∈ closure (inside C) ∧ height a d z = 0 ∧
    ∀ p ∈ F, mark a d z ∉ Ioo p.1.1 p.1.2}
  have cL : IsClosed L := by
    refine h.closed.union (isClosed_closure.inter ((isClosed_eq (height_cont a d)
      continuous_const).inter ?_))
    have : {z | ∀ p ∈ F, mark a d z ∉ Ioo p.1.1 p.1.2} =
        ⋂ p ∈ F, mark a d ⁻¹' (Ioo p.1.1 p.1.2)ᶜ := by ext z; simp
    change IsClosed {z | ∀ p ∈ F, mark a d z ∉ Ioo p.1.1 p.1.2}
    rw [this]
    exact isClosed_biInter fun p _ => isOpen_Ioo.isClosed_compl.preimage (mark_cont a d)
  have jL : Join L x y := by
    refine join_of (isPreconnected_range γ.continuous) ?_ ⟨0,γ.source⟩ ⟨1,γ.target⟩
    rintro _ ⟨t,rfl⟩ (k | ⟨-,k,l⟩)
    · exact (hγ t).1 k
    · have := hF ⟨_,⟨⟨t,rfl⟩,k⟩,rfl⟩
      simp only [mem_iUnion] at this
      obtain ⟨p,hp,m⟩ := this
      exact l p hp m
  have m : W F ∩ L = C := by
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inl hz,Or.inl hz⟩
    rintro z ⟨k | k,l | l⟩
    · exact k
    · exact k
    · exact l
    · simp only [mem_iUnion] at k
      obtain ⟨p,hp,r,hr,rfl⟩ := k
      have n := l.2.2 p hp
      rw [mark_dot a hd] at n
      by_contra c
      exact n ⟨hr.1.lt_of_ne fun e => c (e ▸ p.2.left),hr.2.lt_of_ne fun e => c (e ▸ p.2.right)⟩
  have j := janiszewski (cW F) cL (by rw [m]; exact h.preconnected) (all F) jL
    (bd fun z hz => Or.inl (Or.inl hz))
  obtain ⟨z,hz,e⟩ := (isPreconnected_connectedComponentIn (F := (W F ∪ L)ᶜ)
    (x := x)).intermediate_value (mem_connectedComponentIn (off j)) j
    (height_cont a d).continuousOn ⟨ux.le,uy.le⟩
  have out := connectedComponentIn_subset _ _ hz
  have ins := trapped h (fun z hz => Or.inl (Or.inl hz)) hx hz
  refine out (Or.inr (Or.inr ⟨subset_closure ins,e,fun p hp l => out (Or.inl (Or.inr ?_))⟩))
  exact mem_biUnion hp ⟨_,Ioo_subset_Icc_self l,dot_mark a hd e⟩

/-- Near points of a loop are joined by a small piece of it. -/
lemma pieces {C : Set ℂ} (h : Loop C) {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∀ p ∈ C, ∀ q ∈ C,
    dist p q < δ → ∃ A ⊆ C, IsClosed A ∧ IsPreconnected A ∧ p ∈ A ∧ q ∈ A ∧
      A ⊆ closedBall p ρ := by
  obtain ⟨e⟩ := id h
  letI : CompactSpace C := e.compactSpace
  letI : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  letI : LocallyConnectedSpace C := e.symm.isOpenEmbedding.locallyConnectedSpace
  have small (x : C) : ∃ V ⊆ ball x (ρ/2), IsOpen V ∧ x ∈ V ∧ IsConnected V :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x _
      (ball_mem_nhds x (by positivity))
  choose V sub oV mV cV using small
  obtain ⟨δ,d0,hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ oV
    (fun x _ => mem_iUnion.mpr ⟨x,mV x⟩)
  refine ⟨δ,d0,fun p hp q hq d => ?_⟩
  obtain ⟨x,hx⟩ := hδ ⟨p,hp⟩ (mem_univ _)
  have pV : (⟨p,hp⟩ : C) ∈ V x := hx (mem_ball_self d0)
  have qV : (⟨q,hq⟩ : C) ∈ V x := hx (by rw [mem_ball,dist_comm]; exact d)
  refine ⟨closure (Subtype.val '' V x),closure_minimal (by rintro _ ⟨z,-,rfl⟩; exact z.2) h.closed,
    isClosed_closure,((cV x).isPreconnected.image _ continuous_subtype_val.continuousOn).closure,
    subset_closure ⟨_,pV,rfl⟩,subset_closure ⟨_,qV,rfl⟩,closure_minimal ?_ isClosed_closedBall⟩
  rintro _ ⟨z,hz,rfl⟩
  have a := mem_ball.mp (sub x hz)
  have b := mem_ball.mp (sub x pV)
  have := dist_triangle_right (z:C) ⟨p,hp⟩ x
  exact mem_closedBall.mpr (show dist z ⟨p,hp⟩ ≤ ρ by linarith)

lemma far_connected (c : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected (closedBall c r)ᶜ := by
  have e : (closedBall c r)ᶜ = (fun z => c+exp z) '' {z | Real.log r < z.re} := by
    ext z
    rw [mem_compl_iff,mem_closedBall,not_le,dist_eq_norm]
    constructor
    · intro h
      have n : z-c ≠ 0 := norm_pos_iff.mp (hr.trans h)
      exact ⟨log (z-c),by rw [mem_setOf_eq,log_re]; exact Real.log_lt_log hr h,by
        change c+exp (log (z-c)) = z
        rw [exp_log n]; ring⟩
    · rintro ⟨w,hw,rfl⟩
      change r < ‖c+exp w-c‖
      rw [add_sub_cancel_left,norm_exp]
      exact (Real.log_lt_iff_lt_exp hr).mp hw
  rw [e]
  exact (convex_halfSpace_re_gt _).isPreconnected.image _ (by fun_prop)

/-- A very short chord does not part points well away from the line. -/
theorem short_chord {C : Set ℂ} (h : Loop C) (a d : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s t, Chord C a d s t → t-s < δ → ∀ x ∈ inside C, ∀ y ∈ inside C,
      η < |height a d x| → η < |height a d y| → Join (C ∪ rung a d s t) x y := by
  have D : 0 < ‖d‖+1 := by positivity
  let ρ := η/(‖d‖+1)
  have hρ : 0 < ρ := by positivity
  obtain ⟨δ,d0,hδ⟩ := pieces h hρ
  refine ⟨min δ ρ/(‖d‖+1),by positivity,fun s t c st x hx y hy ux uy => ?_⟩
  have len {r : ℝ} (hr : r ∈ Icc s t) : dist (dot a d s) (dot a d r) < min δ ρ := by
    have e : dist (dot a d s) (dot a d r) = (r-s)*‖d‖ := by
      rw [dist_comm,dist_eq_norm,show dot a d r-dot a d s = ((r-s : ℝ):ℂ)*d by
        simp [dot]; ring,norm_mul,norm_real,Real.norm_of_nonneg (by linarith [hr.1])]
    rw [e]
    have := (lt_div_iff₀ D).mp st
    have := norm_nonneg d
    nlinarith [hr.1,hr.2,c.lt]
  obtain ⟨A,AC,cA,pA,sA,tA,small⟩ := hδ _ c.left _ c.right
    ((len ⟨c.lt.le,le_rfl⟩).trans_le (min_le_left _ _))
  have S : rung a d s t ⊆ closedBall (dot a d s) ρ := by
    rintro _ ⟨r,hr,rfl⟩
    rw [mem_closedBall,dist_comm]
    exact (len hr).le.trans (min_le_right _ _)
  have away {z : ℂ} (hz : η < |height a d z|) : z ∈ (closedBall (dot a d s) ρ)ᶜ := by
    intro k
    have := height_diff a d z (dot a d s)
    rw [height_dot,sub_zero,← dist_eq_norm] at this
    have k := mem_closedBall.mp k
    have e : ρ*(‖d‖+1) = η := div_mul_cancel₀ _ D.ne'
    nlinarith [norm_nonneg d]
  have j2 : Join (A ∪ rung a d s t) x y := join_of (far_connected _ hρ)
    (fun z hz k => hz (k.elim (fun k => small k) (fun k => S k))) (away ux) (away uy)
  have j1 : Join C x y := join_of (inside_connected h).isPreconnected (fun z hz => hz.1) hx hy
  have m : C ∩ (A ∪ rung a d s t) = A := by
    refine Subset.antisymm ?_ fun z hz => ⟨AC hz,Or.inl hz⟩
    rintro z ⟨k,l | l⟩
    · exact l
    · rcases c.meets l k with rfl | rfl
      · exact sA
      · exact tA
  exact Join.mono (janiszewski h.closed (cA.union (rung_closed a d s t)) (by rw [m]; exact pA) j1 j2
    ((inside_bounded h).subset (trapped h (fun z hz => Or.inl hz) hx)))
    (union_subset_union_right _ subset_union_right)

/-- Finitely many marks meet every interval which is not too short. -/
lemma marks (M : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ Z : Finset ℝ, ∀ s t, |s| ≤ M → |t| ≤ M →
    δ ≤ t-s → ∃ z ∈ Z, z ∈ Ioo s t := by
  classical
  let w := δ/2
  have w0 : 0 < w := by positivity
  let N : ℤ := ⌈M/w⌉
  refine ⟨(Finset.Icc (-N) N).image fun k : ℤ => (k:ℝ)*w,fun s t hs ht st => ?_⟩
  let k : ℤ := ⌊s/w⌋+1
  have lo : s < k*w := by
    have := Int.lt_floor_add_one (s/w)
    exact (div_lt_iff₀ w0).mp (by push_cast [k]; exact this)
  have hi : k*w ≤ s+w := by
    have := (le_div_iff₀ w0).mp (Int.floor_le (s/w))
    push_cast [k]
    linarith
  have e : 2*w = δ := by simp only [w]; ring
  have top : M ≤ N*w := (div_le_iff₀ w0).mp (Int.le_ceil (M/w))
  have up : k*w < t := by linarith
  refine ⟨_,Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩,lo,up⟩
  · have : (-N:ℝ)*w < k*w := by linarith [(abs_le.mp hs).1]
    exact_mod_cast (lt_of_mul_lt_mul_right this w0.le).le
  · have : (k:ℝ)*w < N*w := by linarith [(abs_le.mp ht).2]
    exact_mod_cast (lt_of_mul_lt_mul_right this w0.le).le

/-- Finitely many marks meet every chord which parts points well away from the line. -/
theorem chord_marks {C : Set ℂ} (h : Loop C) (a : ℂ) {d : ℂ} (hd : d ≠ 0) {η : ℝ}
    (hη : 0 < η) : ∃ Z : Finset ℝ, ∀ s t, Chord C a d s t → ∀ x ∈ inside C, ∀ y ∈ inside C,
      height a d x < -η → η < height a d y → ¬ Join (C ∪ rung a d s t) x y →
      ∃ z ∈ Z, z ∈ Ioo s t := by
  obtain ⟨δ,d0,hδ⟩ := short_chord h a d hη
  obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn (mark_cont a d).continuousOn
  obtain ⟨Z,hZ⟩ := marks M d0
  refine ⟨Z,fun s t c x hx y hy ux uy n => hZ s t ?_ ?_ ?_⟩
  · simpa [mark_dot a hd] using hM _ c.left
  · simpa [mark_dot a hd] using hM _ c.right
  · by_contra l
    exact n (hδ s t c (not_le.mp l) x hx y hy (lt_abs.mpr (Or.inr (by linarith)))
      (lt_abs.mpr (Or.inl uy)))

/-- A chord of one part of a tile which parts two points there parts them in the
whole tile. -/
lemma child_join {A B S E : Set ℂ} (h : Loop (A ∪ B)) (k : Loop (A ∪ S)) (cE : IsClosed E)
    (pA : IsPreconnected A) (m1 : S ∩ B ⊆ A) (m2 : S ∩ E ⊆ A)
    (sub : inside (A ∪ S) ⊆ inside (A ∪ B)) {x y : ℂ} (hx : x ∈ inside (A ∪ S))
    (hy : y ∈ inside (A ∪ S)) (j : Join ((A ∪ B) ∪ E) x y) : Join ((A ∪ S) ∪ E) x y := by
  have m : ((A ∪ B) ∪ E) ∩ (A ∪ S) = A := by
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inl (Or.inl hz),Or.inl hz⟩
    rintro z ⟨(l | l) | l,n | n⟩
    · exact l
    · exact l
    · exact n
    · exact m1 ⟨n,l⟩
    · exact n
    · exact m2 ⟨n,l⟩
  refine Join.mono (janiszewski (h.closed.union cE) k.closed (by rw [m]; exact pA) j
    (join_of (inside_connected k).isPreconnected (fun z hz => hz.1) hx hy)
    ((inside_bounded h).subset (trapped h (fun z hz => Or.inl (Or.inl hz)) (sub hx)))) ?_
  rintro z (l | l)
  · exact Or.inr l
  · exact Or.inl (Or.inr l)

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
