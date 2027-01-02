import Kinsey.TopologyOfSurfaces.Chapter11.CutPictures

/-! The discs, edges and tubes in the proof of Theorem 11.10. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Cuts Metric Set Topology
noncomputable section

variable {m : ℕ} {D : Set (Space m)}

section Sets
open Cuts.Room
variable {S : Finset (Space m)} {K : Point (m+1) × ℝ → Space m}
  {c : Space m → Point (m+1) × ℝ} {r : ℝ}

private def centre (c : Space m → Point (m+1) × ℝ) (i : S) : Point (m+1) := (c i).1
private def height (c : Space m → Point (m+1) × ℝ) (i : S) : ℝ := (c i).2

private lemma gather (F : Space m → Set (Point (m+1) × ℝ)) :
    drawn K '' ⋃ i : S, F i = ⋃ x ∈ S, drawn K '' F x := by
  rw [image_iUnion]
  exact iUnion_subtype (fun x => x ∈ S) fun i => drawn K '' F i.val

private lemma tall_union (R : Room (centre (S := S) c) (height c) r) :
    (⋃ i : S, (bud (c i).1 (c i).2 r ∪ pipe (c i).1 (c i).2 r)) ⊆ Tall _ ∧
    (⋃ i : S, (diamond (c i).1 (c i).2 r ∪ rod (c i).1 (c i).2 r)) ⊆ Tall _ := by
  constructor <;> refine iUnion_subset fun i => union_subset ?_ ?_
  · exact fun p hp => cyl_tall (R.cyl_of i (R.bud_near i hp))
  · exact fun p hp => R.tall_of i (R.pipe_near i hp)
  · exact fun p hp => cyl_tall (R.cyl_of i (R.diamond_near i hp))
  · exact fun p hp => R.tall_of i (R.rod_near i hp)

private lemma open_rest (l : Layout D S K c) (R : Room (centre (S := S) c) (height c) r) :
    Nonempty (↥(interior D \ ⋃ x ∈ S, (drawn K '' rod (c x).1 (c x).2 r ∪
      drawn K '' diamond (c x).1 (c x).2 r)) ≃ₜ ball (0 : Space m) 1) := by
  obtain ⟨a⟩ := R.opened
  obtain ⟨b⟩ := packed (U := Inner (Point (m+1)) ∩ {p | relax p ∈ Out (centre (S := S) c)
    (fun i => height c i-r) (thin (height c) r)}) round_compact l.cont l.inj
    fun _ h => inner_round h.1
  have e : K '' (Inner (Point (m+1)) ∩ {p | relax p ∈ Out (centre (S := S) c)
      (fun i => height c i-r) (thin (height c) r)}) =
      interior D \ ⋃ x ∈ S, (drawn K '' rod (c x).1 (c x).2 r ∪
        drawn K '' diamond (c x).1 (c x).2 r) := by
    rw [unrolled,image_image]
    change drawn K '' _ = _
    rw [R.out_thin]
    refine (l.removed (tall_union R).2).trans ?_
    congr 1
    refine (gather fun x => diamond (c x).1 (c x).2 r ∪ rod (c x).1 (c x).2 r).trans ?_
    simp only [image_union,union_comm]
  obtain ⟨g⟩ := (ball_models (m := m)).1
  exact ⟨(Homeomorph.setCongr e).symm.trans (b.symm.trans (a.trans g))⟩

end Sets

private lemma setup (d : Ball m ≃ₜ D) (S : Finset (Space m)) (hS : ∀ x ∈ S, x ∈ interior D) :
    ∃ K c r, Layout D S K c ∧ Room (centre (S := S) c) (height c) r := by
  obtain ⟨K,c,l⟩ := layout d S fun x hx => mem_interior_iff_mem_nhds.mp (hS x hx)
  obtain ⟨r,R⟩ := room_exists (q := centre (S := S) c) (h := height c)
    (fun i j h => by
      by_contra n
      exact l.apart i i.2 j j.2 (fun e => n (Subtype.ext e)) h)
    fun i => (l.spot i i.2).1
  exact ⟨K,c,r,l,R⟩

/-- Figure 11.14: disjoint discs around finitely many interior points of a
disc are joined to its boundary by edges. What is left of the interior is an
open disc. This holds in every dimension from two on. -/
theorem figure_11_14 (d : Ball m ≃ₜ D) (S : Finset (Space m)) (hS : ∀ x ∈ S, x ∈ interior D) :
    ∃ P A : Space m → Set (Space m),
      (∀ x ∈ S, Nonempty (Ball m ≃ₜ P x) ∧ P x ∈ 𝓝 x ∧ P x ⊆ interior D ∧
        Joins (A x) (P x) D) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (A x ∪ P x) (A y ∪ P y)) ∧
      Nonempty (↥(interior D \ ⋃ x ∈ S, (A x ∪ P x)) ≃ₜ ball (0 : Space m) 1) := by
  obtain ⟨K,c,r,l,R⟩ := setup d S hS
  have pos := R.pos
  refine ⟨fun x => drawn K '' diamond (c x).1 (c x).2 r,
    fun x => drawn K '' rod (c x).1 (c x).2 r,fun x hx => ?_,fun x hx y hy xy => ?_,
    open_rest l R⟩
  · let i : S := ⟨x,hx⟩
    have sub : diamond (c x).1 (c x).2 r ⊆ Cyl _ := fun p hp => R.cyl_of i (R.diamond_near i hp)
    have cont : Continuous fun p : Point (m+1) × ℝ => ‖p.1-(c x).1‖+|p.2-(c x).2| := by fun_prop
    have near : diamond (c x).1 (c x).2 r ∈ 𝓝 (c x) := by
      filter_upwards [(isOpen_lt cont continuous_const).mem_nhds
        (show ‖(c x).1-(c x).1‖+|(c x).2-(c x).2| < r by simpa)] with p hp
      exact le_of_lt hp
    refine ⟨l.drawn_body diamond_convex (isClosed_le cont continuous_const) (sub.trans cyl_tall)
      ⟨_,mem_interior_iff_mem_nhds.mpr near⟩,?_,?_,?_⟩
    · have := l.near (l.spot x hx).1 near
      rw [image_image,(l.spot x hx).2] at this
      exact this
    · rintro _ ⟨p,hp,rfl⟩
      exact l.drawn_in (sub hp)
    · refine l.rod_joins (sub.trans cyl_tall) (l.spot x hx).1.1 ?_ (R.top i) ?_
        fun p hp => (R.diamond_near i hp).2.2
      · have : -1 < (c x).2-r := R.bot i
        linarith
      · change ‖(c x).1-(c x).1‖+|(c x).2+r-(c x).2| ≤ r
        rw [sub_self,norm_zero,zero_add,add_sub_cancel_left,abs_of_pos pos]
  · beta_reduce
    rw [← image_union,← image_union]
    let i : S := ⟨x,hx⟩
    let j : S := ⟨y,hy⟩
    have ij : i ≠ j := fun e => xy (congrArg Subtype.val e)
    have near (k : S) (p) (h : p ∈ rod (c k).1 (c k).2 r ∪ diamond (c k).1 (c k).2 r) :
        ‖p.1-(c k).1‖ < 2*r ∧ p ∈ Tall _ := h.elim
      (fun h => ⟨(R.rod_near k h).1,R.tall_of k (R.rod_near k h)⟩)
      fun h => ⟨(R.diamond_near k h).1,cyl_tall (R.cyl_of k (R.diamond_near k h))⟩
    exact l.images_apart (fun p h => (near i p h).2) (fun p h => (near j p h).2)
      fun p a b => R.split ij (near i p a).1 (near j p b).1
abbrev CutDisc := @figure_11_14

/-- Discs around the zeros of a field, and edges from them to the boundary,
as chosen in the proof of Theorem 11.10. -/
theorem p237_l03 {v : Space m → Space m} (d : Ball m ≃ₜ D) (hv : ContinuousOn v D)
    (S : Finset (Space m)) (hS : ∀ x, x ∈ S ↔ x ∈ D ∧ v x = 0)
    (rim : ∀ y ∈ frontier D, v y ≠ 0) :
    ∃ P A : Space m → Set (Space m),
      (∀ x ∈ S, Nonempty (Ball m ≃ₜ P x) ∧ IndexDisc v x (P x) ∧ P x ⊆ interior D ∧
        Joins (A x) (P x) D) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (A x ∪ P x) (A y ∪ P y)) ∧
      Nonempty (↥(interior D \ ⋃ x ∈ S, (A x ∪ P x)) ≃ₜ ball (0 : Space m) 1) := by
  have inside : ∀ x ∈ S, x ∈ interior D := fun x hx => by
    by_contra n
    exact rim x ⟨subset_closure ((hS x).mp hx).1,n⟩ ((hS x).mp hx).2
  obtain ⟨P,A,h,apart,rest⟩ := figure_11_14 d S inside
  refine ⟨P,A,fun x hx => ⟨(h x hx).1,⟨?_,(h x hx).2.1,fun y hy => ⟨fun z => ?_,?_⟩⟩,
    (h x hx).2.2.1,(h x hx).2.2.2⟩,apart,rest⟩
  · exact hv.mono ((h x hx).2.2.1.trans interior_subset)
  · have yS := (hS y).mpr ⟨interior_subset ((h x hx).2.2.1 hy),z⟩
    by_contra n
    exact disjoint_left.mp (apart y yS x hx n) (.inr (mem_of_mem_nhds (h y yS).2.1)) (.inr hy)
  · rintro rfl
    exact ((hS y).mp hx).2
abbrev DiscsAndEdges := @p237_l03

/-- Discs around points of a disc `D`, and solid tubes from them to the
boundary: a tube is a ball which meets its disc and the boundary of `D` in
balls of one dimension less, and a disc with its tube is again a ball. -/
structure Tubing (D : Set (Space m)) (S : Finset (Space m)) (P T : Space m → Set (Space m)) :
    Prop where
  disc : ∀ x ∈ S, Nonempty (Ball m ≃ₜ P x) ∧ P x ∈ 𝓝 x ∧ P x ⊆ interior D
  tube : ∀ x ∈ S, Nonempty (Ball m ≃ₜ T x) ∧ T x ⊆ D ∧ ∃ A ⊆ T x, Joins A (P x) D
  mouth : ∀ x ∈ S, Nonempty (Solid (m+1) ≃ₜ ↥(P x ∩ T x)) ∧
    P x ∩ T x ⊆ frontier (P x) ∩ frontier (T x)
  floor : ∀ x ∈ S, Nonempty (Solid (m+1) ≃ₜ ↥(T x ∩ frontier D))
  joined : ∀ x ∈ S, Nonempty (Ball m ≃ₜ ↥(P x ∪ T x))
  apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (P x ∪ T x) (P y ∪ T y)

/-- The region left by the discs and tubes, with its boundary. -/
def leftover (D : Set (Space m)) (S : Finset (Space m)) (P T : Space m → Set (Space m)) :
    Set (Space m) := closure (D \ ⋃ x ∈ S, (P x ∪ T x))

section Closed
variable {S : Finset (Space m)} {K : Point (m+1) × ℝ → Space m}
  {c : Space m → Point (m+1) × ℝ} {r : ℝ}

private lemma wedge_cont (h r : ℝ) :
    Continuous fun p : Point (m+1) × ℝ => r*(p.2-(h-r)) := by fun_prop
private lemma gap_cont (q : Point (m+1)) :
    Continuous fun p : Point (m+1) × ℝ => ‖p.1-q‖ := by fun_prop
private lemma bud_closed (q : Point (m+1)) (h r : ℝ) : IsClosed (bud q h r) :=
  (isClosed_le (gap_cont q) (wedge_cont h r)).inter (isClosed_le continuous_snd continuous_const)
private lemma pipe_closed (q : Point (m+1)) (h r : ℝ) : IsClosed (pipe q h r) :=
  (isClosed_le (gap_cont q) (wedge_cont h r)).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

private lemma closed_rest (l : Layout D S K c) (R : Room (centre (S := S) c) (height c) r) :
    Nonempty (Ball m ≃ₜ leftover D S (fun x => drawn K '' bud (c x).1 (c x).2 r)
      fun x => drawn K '' pipe (c x).1 (c x).2 r) := by
  let U := ⋃ i : S, (bud (c i).1 (c i).2 r ∪ pipe (c i).1 (c i).2 r)
  have hU : U ⊆ Tall _ := (tall_union R).1
  have hk : IsCompact U := isCompact_iUnion fun i => by
    have h := (subset_iUnion (fun i : S => bud (c i).1 (c i).2 r ∪ pipe (c i).1 (c i).2 r) i).trans
      hU
    exact tall_compact ((bud_closed _ _ _).union (pipe_closed _ _ _)) h
  have cl : IsClosed (drawn K '' U) := (hk.image l.drawn_cont).isClosed
  have eU : drawn K '' U = ⋃ x ∈ S, (drawn K '' bud (c x).1 (c x).2 r ∪
      drawn K '' pipe (c x).1 (c x).2 r) := by
    refine (gather fun x => bud (c x).1 (c x).2 r ∪ pipe (c x).1 (c x).2 r).trans ?_
    simp only [image_union]
  let C := ceiling (Room.roof_cont (q := centre (S := S) c) (h := height c) (r := r)) R.roof_low
  have below : K '' (C '' Inner _) = interior D \ drawn K '' U := by
    rw [← R.below,unrolled,image_image]
    change drawn K '' _ = _
    rw [R.out_wide]
    exact l.removed hU
  have dense : D ⊆ closure (interior D) := by
    rw [← l.inner]
    nth_rw 1 [← l.onto]
    exact (image_mono round_closure).trans (image_closure_subset_closure_image l.cont)
  have sub : C '' Round _ ⊆ Round _ := Room.roof_round R.roof_low
  have whole : closure (D \ drawn K '' U) = K '' (C '' Round _) := by
    apply subset_antisymm
    · refine closure_minimal (fun x hx => ?_)
        ((round_compact.image C.continuous).image l.cont).isClosed
      have a : x ∈ closure (interior D ∩ (drawn K '' U)ᶜ) :=
        cl.isOpen_compl.closure_inter ⟨dense hx.1,hx.2⟩
      refine closure_minimal ?_ ((round_compact.image C.continuous).image l.cont).isClosed a
      change interior D \ drawn K '' U ⊆ _
      rw [← below]
      exact image_mono (image_mono inner_round)
    · have a : K '' (C '' Round _) ⊆ closure (K '' (C '' Inner _)) := by
        refine (image_mono ?_).trans (image_closure_subset_closure_image l.cont)
        exact (image_mono round_closure).trans (image_closure_subset_closure_image C.continuous)
      rw [below] at a
      exact a.trans (closure_mono (sdiff_subset_sdiff_left interior_subset))
  obtain ⟨a⟩ := (ball_models (m := m)).2
  obtain ⟨b⟩ := packed round_compact l.cont l.inj sub
  refine ⟨a.trans ((C.image _).trans (b.trans (Homeomorph.setCongr ?_)))⟩
  rw [leftover,← eU,whole]

end Closed

/-- Figure 11.15, repaired: removing the discs and the whole tubes, and then
taking the closure, leaves a closed ball. -/
theorem figure_11_15_corrected (d : Ball m ≃ₜ D) (S : Finset (Space m))
    (hS : ∀ x ∈ S, x ∈ interior D) :
    ∃ P T : Space m → Set (Space m), Tubing D S P T ∧
      -- whole tubes and a closure: added because of Errata Kinsey-058.
      Nonempty (Ball m ≃ₜ leftover D S P T) := by
  obtain ⟨K,c,r,l,R⟩ := setup d S hS
  have pos := R.pos
  refine ⟨fun x => drawn K '' bud (c x).1 (c x).2 r,fun x => drawn K '' pipe (c x).1 (c x).2 r,
    ?_,closed_rest l R⟩
  have bot (x) (hx : x ∈ S) : -1 < (c x).2-r := R.bot ⟨x,hx⟩
  have top (x) (hx : x ∈ S) : (c x).2+r < 1 := R.top ⟨x,hx⟩
  have bs (x) (hx : x ∈ S) : bud (c x).1 (c x).2 r ⊆ Cyl _ :=
    fun p hp => R.cyl_of ⟨x,hx⟩ (R.bud_near ⟨x,hx⟩ hp)
  have bt (x) (hx : x ∈ S) : bud (c x).1 (c x).2 r ⊆ Tall _ := (bs x hx).trans cyl_tall
  have pt (x) (hx : x ∈ S) : pipe (c x).1 (c x).2 r ⊆ Tall _ :=
    fun p hp => R.tall_of ⟨x,hx⟩ (R.pipe_near ⟨x,hx⟩ hp)
  have side (x) (hx : x ∈ S) : ‖(c x).1‖ < 1 := (l.spot x hx).1.1
  have meet (x) (hx : x ∈ S) : drawn K '' bud (c x).1 (c x).2 r ∩
      drawn K '' pipe (c x).1 (c x).2 r =
      drawn K '' {p | ‖p.1-(c x).1‖ ≤ r*(2*r) ∧ p.2 = (c x).2+r} := by
    rw [← l.drawn_inj.image_inter (bt x hx) (pt x hx)]
    congr 1
    ext p
    constructor
    · rintro ⟨a,b⟩
      have e : p.2 = (c x).2+r := le_antisymm a.2 b.2.1
      refine ⟨a.1.trans_eq ?_,e⟩
      rw [e]; ring
    · rintro ⟨a,b⟩
      have a' : ‖p.1-(c x).1‖ ≤ r*(p.2-((c x).2-r)) := a.trans_eq (by rw [b]; ring)
      exact ⟨⟨a',b.le⟩,⟨a',b.ge,by rw [b]; exact (top x hx).le⟩⟩
  have inner_open (x : Space m) : IsOpen {p : Point (m+1) × ℝ |
      ‖p.1-(c x).1‖ < r*(p.2-((c x).2-r))} := isOpen_lt (gap_cont _) (wedge_cont _ _)
  have near (x) : bud (c x).1 (c x).2 r ∈ 𝓝 (c x) := by
      filter_upwards [(inner_open x).mem_nhds (show ‖(c x).1-(c x).1‖ <
          r*((c x).2-((c x).2-r)) by
            rw [sub_self,norm_zero,sub_sub_cancel]; exact mul_pos pos pos),
        (isOpen_lt continuous_snd continuous_const).mem_nhds
          (show (c x).2 < (c x).2+r by linarith)] with p hp hq
      exact ⟨le_of_lt hp,le_of_lt hq⟩
  constructor
  · intro x hx
    refine ⟨l.drawn_body bud_convex (bud_closed _ _ _) (bt x hx)
      ⟨_,mem_interior_iff_mem_nhds.mpr (near x)⟩,?_,?_⟩
    · have := l.near (l.spot x hx).1 (near x)
      rw [image_image,(l.spot x hx).2] at this
      exact this
    · rintro _ ⟨p,hp,rfl⟩
      exact l.drawn_in (bs x hx hp)
  · intro x hx
    have t1 := top x hx
    have near : pipe (c x).1 (c x).2 r ∈ 𝓝 ((c x).1,((c x).2+r+1)/2) := by
      filter_upwards [(inner_open x).mem_nhds (show ‖(c x).1-(c x).1‖ <
          r*(((c x).2+r+1)/2-((c x).2-r)) by
            rw [sub_self,norm_zero]; exact mul_pos pos (by linarith)),
        (isOpen_lt continuous_snd continuous_const).mem_nhds
          (show ((c x).2+r+1)/2 < 1 by linarith),
        (isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (c x).2+r < ((c x).2+r+1)/2 by linarith)] with p hp hq hs
      exact ⟨le_of_lt hp,le_of_lt hs,le_of_lt hq⟩
    refine ⟨l.drawn_body pipe_convex (pipe_closed _ _ _) (pt x hx)
      ⟨_,mem_interior_iff_mem_nhds.mpr near⟩,?_,drawn K '' rod (c x).1 (c x).2 r,
      image_mono fun p hp => ⟨?_,hp.2⟩,l.rod_joins (bt x hx) (side x hx)
        (by linarith [bot x hx]) t1 ⟨?_,le_rfl⟩ fun p hp => hp.2⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact l.drawn_mem (pt x hx hp)
    · rw [hp.1,sub_self,norm_zero]
      exact mul_nonneg pos.le (by linarith [hp.2.1])
    · change ‖(c x).1-(c x).1‖ ≤ r*((c x).2+r-((c x).2-r))
      rw [sub_self,norm_zero]
      exact mul_nonneg pos.le (by linarith)
  · intro x hx
    have t1 := top x hx
    have b1 := bot x hx
    beta_reduce
    rw [meet x hx]
    have both {p : Point (m+1) × ℝ} (h : ‖p.1-(c x).1‖ ≤ r*(2*r) ∧ p.2 = (c x).2+r) :
        p ∈ bud (c x).1 (c x).2 r ∧ p ∈ pipe (c x).1 (c x).2 r := by
      have a : ‖p.1-(c x).1‖ ≤ r*(p.2-((c x).2-r)) := h.1.trans_eq (by rw [h.2]; ring)
      exact ⟨⟨a,h.2.le⟩,a,h.2.ge,by linarith [h.2]⟩
    refine ⟨l.plate _ (by positivity) fun p hp => bt x hx (both hp).1,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have tp := bt x hx (both hp).1
    have small (e : ℝ) (he : 0 < e) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < e :=
      Ioo_mem_nhdsGT he
    refine ⟨l.rim_of (both hp).1 1 ?_ (bt x hx),l.rim_of (both hp).2 (-1) ?_ (pt x hx)⟩
    · filter_upwards [small (1-((c x).2+r)) (by linarith)] with a ha
      refine ⟨⟨tp.1,?_,?_⟩,fun h => ?_⟩
      · change -1 ≤ p.2+a*1; linarith [hp.2]
      · change p.2+a*1 ≤ 1; linarith [hp.2]
      · have : p.2+a*1 ≤ (c x).2+r := h.2
        linarith [hp.2]
    · filter_upwards [small r pos] with a ha
      refine ⟨⟨tp.1,?_,?_⟩,fun h => ?_⟩
      · change -1 ≤ p.2+a*(-1); linarith [hp.2]
      · change p.2+a*(-1) ≤ 1; linarith [hp.2]
      · have : (c x).2+r ≤ p.2+a*(-1) := h.2.1
        linarith [hp.2]
  · intro x hx
    have t1 := top x hx
    have b1 := bot x hx
    have high {p : Point (m+1) × ℝ}
        (h : ‖p.1-(c x).1‖ ≤ r*(1-((c x).2-r)) ∧ p.2 = 1) : p ∈ pipe (c x).1 (c x).2 r :=
      ⟨by rw [h.2]; exact h.1,by rw [h.2]; exact t1.le,h.2.le⟩
    have e : drawn K '' pipe (c x).1 (c x).2 r ∩ frontier D =
        drawn K '' {p | ‖p.1-(c x).1‖ ≤ r*(1-((c x).2-r)) ∧ p.2 = 1} := by
      ext y
      constructor
      · rintro ⟨⟨p,hp,rfl⟩,f⟩
        have o := l.top_of (pt x hx hp) (by linarith [hp.2.1]) f
        exact ⟨p,⟨by have := hp.1; rwa [o] at this,o⟩,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨mem_image_of_mem _ (high hp),l.drawn_top (pt x hx (high hp)) hp.2⟩
    beta_reduce
    rw [e]
    exact l.plate _ (mul_pos pos (by linarith)) fun p hp => pt x hx (high hp)
  · intro x hx
    rw [← image_union]
    refine l.drawn_body ?_ ((bud_closed _ _ _).union (pipe_closed _ _ _))
      (union_subset (bt x hx) (pt x hx))
      ⟨_,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (near x) subset_union_left)⟩
    have e : bud (c x).1 (c x).2 r ∪ pipe (c x).1 (c x).2 r =
        {p | ‖p.1-(c x).1‖ ≤ r*(p.2-((c x).2-r))} ∩ {p | p.2 ≤ 1} := by
      ext p
      constructor
      · rintro (a | a)
        · exact ⟨a.1,a.2.trans (top x hx).le⟩
        · exact ⟨a.1,a.2.2⟩
      · rintro ⟨a,b⟩
        exact (le_total p.2 ((c x).2+r)).imp (fun k => ⟨a,k⟩) fun k => ⟨a,k,b⟩
    rw [e]
    exact wedge_convex.inter ((convex_Iic (1 : ℝ)).linear_preimage (LinearMap.snd ℝ _ ℝ))
  · intro x hx y hy xy
    rw [← image_union,← image_union]
    let i : S := ⟨x,hx⟩
    let j : S := ⟨y,hy⟩
    have ij : i ≠ j := fun e => xy (congrArg Subtype.val e)
    have near (k : S) (p) (h : p ∈ bud (c k).1 (c k).2 r ∪ pipe (c k).1 (c k).2 r) :
        ‖p.1-(c k).1‖ < 2*r := h.elim (fun h => (R.bud_near k h).1) fun h => (R.pipe_near k h).1
    exact l.images_apart (union_subset (bt x hx) (pt x hx)) (union_subset (bt y hy) (pt y hy))
      fun p a b => R.split ij (near i p a) (near j p b)
abbrev DiscWithTubesRemoved := @figure_11_15_corrected

/-- The printed region of Figure 11.15, which omits only the boundaries of the
tubes, is disconnected: the inside of a tube is cut off. So it is no ball. -/
theorem figure_11_15_counterexample {S : Finset (Space m)} {P T : Space m → Set (Space m)}
    (t : Tubing D S P T) (ne : S.Nonempty) (rest : Nonempty (Ball m ≃ₜ leftover D S P T)) :
    ¬ IsPreconnected (D \ ⋃ x ∈ S, (frontier (T x) ∪ P x)) ∧
      ¬ Nonempty (Ball m ≃ₜ ↥(D \ ⋃ x ∈ S, (frontier (T x) ∪ P x))) := by
  have key : ¬ IsPreconnected (D \ ⋃ x ∈ S, (frontier (T x) ∪ P x)) := by
    intro pre
    obtain ⟨x,hx⟩ := ne
    obtain ⟨⟨e⟩,sub,-⟩ := t.tube x hx
    have cl : IsClosed (T x) := (disc_compact e).isClosed
    let z : Space m := (e ⟨0,mem_closedBall_self zero_le_one⟩).val
    have hz : z ∈ interior (T x) := mem_interior_iff_mem_nhds.mpr
      ((disc_inner e _).mpr (by change ‖(0 : Space m)‖ < 1; rw [norm_zero]; exact zero_lt_one))
    have one : (D \ ⋃ x ∈ S, (frontier (T x) ∪ P x)) ∩ interior (T x) |>.Nonempty := by
      refine ⟨z,⟨sub (interior_subset hz),fun h => ?_⟩,hz⟩
      obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp h
      by_cases xy : x = y
      · subst xy
        rcases h with h | h
        · exact h.2 hz
        · exact ((t.mouth x hx).2 ⟨h,interior_subset hz⟩).2.2 hz
      · obtain ⟨⟨f⟩,-,-⟩ := t.tube y hy
        refine disjoint_left.mp (t.apart x hx y hy xy) (.inr (interior_subset hz)) ?_
        exact h.symm.imp_right fun h => (disc_compact f).isClosed.frontier_subset h
    have two : (D \ ⋃ x ∈ S, (frontier (T x) ∪ P x)) ∩ (T x)ᶜ |>.Nonempty := by
      obtain ⟨g⟩ := rest
      have n : (leftover D S P T).Nonempty := ⟨_,(g ⟨0,mem_closedBall_self zero_le_one⟩).2⟩
      obtain ⟨y,hy,off⟩ := closure_nonempty_iff.mp n
      refine ⟨y,⟨hy,fun h => off ?_⟩,fun h => off (mem_iUnion₂.mpr ⟨x,hx,.inr h⟩)⟩
      obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp h
      obtain ⟨⟨f⟩,-,-⟩ := t.tube w hw
      exact mem_iUnion₂.mpr ⟨w,hw,h.symm.imp_right
        fun h => (disc_compact f).isClosed.frontier_subset h⟩
    obtain ⟨y,-,a,b⟩ := pre _ _ isOpen_interior cl.isOpen_compl (fun y hy => by
      by_cases h : y ∈ T x
      · left
        by_contra n
        exact hy.2 (mem_iUnion₂.mpr ⟨x,hx,.inl ⟨subset_closure h,n⟩⟩)
      · exact .inr h) one two
    exact b (interior_subset a)
  refine ⟨key,fun ⟨e⟩ => key ?_⟩
  haveI : PreconnectedSpace (Ball m) := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : Space m) 1).isPreconnected
  have := isPreconnected_range (continuous_subtype_val.comp e.continuous)
  rwa [e.surjective.range_comp,Subtype.range_coe] at this
abbrev TubeInsideIsCutOff := @figure_11_15_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter11
