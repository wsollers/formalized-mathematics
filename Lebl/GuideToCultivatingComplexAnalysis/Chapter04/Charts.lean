import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Boundary
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Separation
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.DiscSeparation

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Set Bornology Chapter03
variable {U S : Set ℂ} {p : ℂ} {a b : ℝ} {γ : ℝ → ℂ}

private lemma shiftPath (h : Pieces true γ a b) (d : ℝ) :
    Pieces true (fun t => γ (t-d)) (a+d) (b+d) := by
  induction h with
  | @arc a b l v c k D n =>
    have m : MapsTo (fun t => t-d) (Icc (a+d) (b+d)) (Icc a b) :=
      fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine .arc (by linarith) (fun t => v (t-d))
      (c.comp (continuous_id.sub continuous_const).continuousOn m)
      (k.comp (continuous_id.sub continuous_const).continuousOn m) ?_
      (fun r _ ht => n r _ (m ht))
    intro t ht
    simpa using! (D (t-d) ⟨by linarith [ht.1],by linarith [ht.2]⟩).scomp t
      ((hasDerivAt_id' t).sub_const d)
  | join _ _ i j => exact i.join j

private lemma loopArc (h : SimpleLoop γ a b) (m : p ∈ γ '' Icc a b) :
    ∃ K : Set ℂ, IsClosed K ∧ p ∉ K ∧ ∃ η : ℝ → ℂ, ∃ c d,
      RegularPath η c d ∧ InjOn η (Icc c d) ∧
      Kᶜ ∩ (γ '' Icc a b) = η '' Ioo c d := by
  have l := h.1.1.lt
  have C := p052_l28 h.1.1
  have closed {u v} (i : a ≤ u) (j : v ≤ b) : IsClosed (γ '' Icc u v) :=
    (isCompact_Icc.image_of_continuousOn (C.mono (Icc_subset_Icc i j))).isClosed
  have rep {z} (j : z ∈ γ '' Icc a b) : z ∈ γ '' Ioc a b := by
    obtain ⟨t,ht,rfl⟩ := j
    rcases ht.1.eq_or_lt with e|e
    · exact ⟨b,⟨l,le_rfl⟩,by rw [← e,h.1.2]⟩
    exact ⟨t,⟨e,ht.2⟩,rfl⟩
  by_cases seam : p = γ b
  · obtain ⟨c,i,j⟩ := exists_between l
    obtain ⟨d,k,r⟩ := exists_between j
    let T := b-a
    let η := splice γ (fun t => γ (t-T)) b
    have L : b < c+T := by unfold T; linarith
    have D : RegularPath (fun t => γ (t-T)) b (c+T) := by
      simpa only [show a+T = b by unfold T; ring] using!
        shiftPath (Pieces.sub h.1.1 le_rfl i j.le) T
    have path : RegularPath η d (c+T) := (exercise_3_1_11
      (Pieces.sub h.1.1 (i.trans k).le r le_rfl) D
      (by rw [show b-T = a by unfold T; ring,h.1.2])).1
    let u := fun t => if t ≤ b then t else t-T
    have w (t) (ht : t ∈ Icc d (c+T)) : u t ∈ Ioc a b := by
      unfold u
      unfold T at ht ⊢
      split <;> constructor <;> linarith [ht.1,ht.2]
    have E (t) : η t = γ (u t) := by simp only [η,splice,u]; split <;> rfl
    refine ⟨_,closed i.le r.le,?_,η,_,_,path,?_,?_⟩
    · rintro ⟨t,ht,e⟩
      exact (lt_of_le_of_lt ht.2 r).ne
        (h.2 ⟨i.trans_le ht.1,ht.2.trans r.le⟩ ⟨l,le_rfl⟩ (e.trans seam))
    · intro t ht s hs e
      rw [E,E] at e
      have eq := h.2 (w t ht) (w s hs) e
      unfold u T at eq
      unfold T at ht hs
      split_ifs at eq <;> linarith [ht.1,ht.2,hs.1,hs.2]
    ext z
    constructor
    · rintro ⟨n,v⟩
      obtain ⟨t,ht,rfl⟩ := rep v
      rcases lt_or_ge t c with k'|k'
      · refine ⟨t+T,⟨by unfold T; linarith [ht.1],by linarith⟩,?_⟩
        rw [E,show u (t+T) = t by
          simp [u,show ¬t+T ≤ b by unfold T; linarith [ht.1]]]
      have f : d < t := lt_of_not_ge fun q => n ⟨t,⟨k',q⟩,rfl⟩
      exact ⟨t,⟨f,ht.2.trans_lt L⟩,by simp [E,u,ht.2]⟩
    · rintro ⟨t,ht,rfl⟩
      rw [E]
      have v := w t (Ioo_subset_Icc_self ht)
      refine ⟨?_,⟨_,Ioc_subset_Icc_self v,rfl⟩⟩
      rintro ⟨s,hs,e⟩
      have eq := h.2 ⟨i.trans_le hs.1,hs.2.trans r.le⟩ v e
      unfold u at eq
      split at eq <;> linarith [hs.1,hs.2,ht.1,ht.2]
  obtain ⟨t,ht,rfl⟩ := rep m
  have v := ht.2.lt_of_ne fun e => seam (congrArg γ e)
  obtain ⟨c,i,j⟩ := exists_between ht.1
  obtain ⟨d,k,r⟩ := exists_between v
  have outside (s) (hs : s ∈ Ioo c d) : γ s ∉ γ '' Icc a c ∪ γ '' Icc d b := by
    have u : s ∈ Ioc a b := ⟨i.trans hs.1,(hs.2.trans r).le⟩
    rintro (⟨x,hx,e⟩|⟨x,hx,e⟩)
    · rcases hx.1.eq_or_lt with a'|a'
      · rw [← a',h.1.2] at e
        exact (hs.2.trans r).ne (h.2 u ⟨l,le_rfl⟩ e.symm)
      exact hs.1.not_ge ((h.2 u ⟨a',hx.2.trans (j.trans v).le⟩ e.symm).trans_le hx.2)
    exact hs.2.not_ge (hx.1.trans_eq (h.2 ⟨(ht.1.trans k).trans_le hx.1,hx.2⟩ u e))
  refine ⟨_,(closed le_rfl (j.trans v).le).union (closed (ht.1.trans k).le le_rfl),
    outside _ ⟨j,k⟩,γ,c,d,Pieces.sub h.1.1 i.le (j.trans k) r.le,
    (fun _ hx _ hy e => h.2 ⟨i.trans_le hx.1,hx.2.trans r.le⟩ ⟨i.trans_le hy.1,hy.2.trans r.le⟩ e),?_⟩
  ext z
  constructor
  · rintro ⟨n,⟨s,hs,rfl⟩⟩
    exact ⟨s,⟨lt_of_not_ge (fun e => n (.inl ⟨s,⟨hs.1,e⟩,rfl⟩)),
      lt_of_not_ge (fun e => n (.inr ⟨s,⟨e,hs.2⟩,rfl⟩))⟩,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨outside _ hs,⟨s,⟨(i.trans hs.1).le,(hs.2.trans r).le⟩,rfl⟩⟩

theorem exercise_4_7_7_forward (h : PiecewiseBoundary U) : LocalBoundaryCharts U := by
  classical
  refine ⟨h.2.1,?_,h.2.2.2⟩
  obtain ⟨B,j,d,f⟩ := h.2.2.1
  intro p hp
  rw [f] at hp ⊢
  obtain ⟨S,m,i⟩ := mem_iUnion₂.mp hp
  obtain ⟨γ,a,b,l,e⟩ := j S m
  obtain ⟨K,c,n,η,r,s,u,v,t⟩ := loopArc l (e.symm ▸ i)
  rw [e] at t
  let D := ⋃ T ∈ B.erase S, T
  have C : IsClosed D := by
    apply isClosed_biUnion_finset
    intro T hT
    obtain ⟨α,x,y,k,rfl⟩ := j T (Finset.mem_of_mem_erase hT)
    exact (isCompact_Icc.image_of_continuousOn (p052_l28 k.1.1)).isClosed
  have dis : Disjoint S D := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨T,hT,y⟩ := mem_iUnion₂.mp hz'
    obtain ⟨ne,bT⟩ := Finset.mem_erase.mp hT
    exact disjoint_left.mp (d S m T bT ne.symm) hz y
  refine ⟨Kᶜ ∩ Dᶜ,c.isOpen_compl.inter C.isOpen_compl,
    ⟨n,disjoint_left.mp dis i⟩,η,r,s,u,v,?_⟩
  rw [← t]
  ext z
  constructor
  · rintro ⟨⟨w,g⟩,y⟩
    obtain ⟨T,hT,iT⟩ := mem_iUnion₂.mp y
    by_cases q : T = S
    · exact ⟨w,q ▸ iT⟩
    exact (g (mem_iUnion₂.mpr ⟨T,Finset.mem_erase.mpr ⟨q,hT⟩,iT⟩)).elim
  · rintro ⟨w,g⟩
    exact ⟨⟨w,disjoint_left.mp dis g⟩,mem_iUnion₂.mpr ⟨S,m,g⟩⟩
abbrev BoundaryGivesLocalCharts := @exercise_4_7_7_forward

theorem exercise_4_7_7_finite (k : IsBounded U) (h : LocalBoundaryCharts U) :
    (connectedComponentIn (frontier U) '' frontier U).Finite := by
  have c : IsCompact (frontier U) :=
    k.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have w (p : frontier U) : ∃ W : Set ℂ, IsOpen W ∧ p.val ∈ W ∧
      IsPreconnected (W ∩ frontier U) := by
    obtain ⟨W,o,m,γ,a,b,l,_,e⟩ := h.2.1 p p.property
    refine ⟨W,o,m,?_⟩
    rw [e]
    exact isPreconnected_Ioo.image _ ((p052_l28 l).mono Ioo_subset_Icc_self)
  choose W o m d using w
  obtain ⟨B,t⟩ := c.elim_finite_subcover W o
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,m _⟩)
  refine (B.finite_toSet.image (fun p => connectedComponentIn (frontier U) p.val)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,i⟩ := mem_iUnion₂.mp (t hx)
  exact ⟨p,hp,connectedComponentIn_eq ((d p).subset_connectedComponentIn
    ⟨m p,p.property⟩ inter_subset_right ⟨i,hx⟩)⟩
abbrev FiniteBoundaryComponents := @exercise_4_7_7_finite

-- At the seam, loopArc joins the last and first pieces into one injective
-- arc. Shrink away from its endpoints before transferring the two sides.
lemma loopSides (loop : SimpleLoop γ a b) (point : p ∈ γ '' Icc a b)
    (V : Set ℂ) (openV : IsOpen V) (inside : p ∈ V) :
    ∃ W ⊆ V, IsConnected W ∧ IsOpen W ∧ p ∈ W ∧
      SeparatesLocally (γ '' Icc a b) W := by
  obtain ⟨K, closed, away, η, c, d, path, injective, chart⟩ := loopArc loop point
  have localPoint : p ∈ η '' Ioo c d := chart ▸ (show p ∈ Kᶜ ∩ γ '' Icc a b from ⟨away, point⟩)
  have endpoints : p ∉ ({η c, η d} : Set ℂ) := by
    obtain ⟨t, ht, rfl⟩ := localPoint
    have mid := Ioo_subset_Icc_self ht
    rintro (first | last)
    · exact ht.1.ne' (injective mid (left_mem_Icc.mpr path.lt.le) first)
    · exact ht.2.ne (injective mid (right_mem_Icc.mpr path.lt.le) last)
  obtain ⟨W, part, connected, openW, here, separated⟩ := lemma_4_7_2 path injective localPoint
    (openV.inter (closed.isOpen_compl.inter ((Set.finite_singleton (η d)).insert (η c)).isClosed.isOpen_compl))
    ⟨inside, away, endpoints⟩
  have coincides (z) (hz : z ∈ W) : z ∈ γ '' Icc a b ↔ z ∈ η '' Icc c d := by
    constructor
    · intro onLoop
      exact image_mono Ioo_subset_Icc_self
        (chart ▸ (show z ∈ Kᶜ ∩ γ '' Icc a b from ⟨(part hz).2.1, onLoop⟩))
    · rintro ⟨t, ht, rfl⟩
      have interior : t ∈ Ioo c d := by
        refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
        · rintro rfl
          exact (part hz).2.2 (by simp)
        · rintro rfl
          exact (part hz).2.2 (by simp)
      exact (show η t ∈ Kᶜ ∩ γ '' Icc a b by rw [chart]; exact ⟨t, interior, rfl⟩).2
  refine ⟨W, part.trans inter_subset_left, connected, openW, here, ?_⟩
  have same : W ∩ γ '' Icc a b = W ∩ η '' Icc c d := by
    ext z
    exact and_congr_right (coincides z)
  have complement : W \ γ '' Icc a b = W \ η '' Icc c d := by
    ext z
    exact and_congr_right fun hz => not_congr (coincides z hz)
  unfold SeparatesLocally
  rw [same, complement]
  exact separated

lemma loopTwoSided (loop : SimpleLoop γ a b) : TwoSided (γ '' Icc a b) := by
  intro z hz
  obtain ⟨W, _, _, openW, here, L, H, low, high, _, cover, lower, upper, _⟩ :=
    loopSides loop hz univ isOpen_univ trivial
  exact ⟨W, L, H, openW, here, low.isPreconnected, high.isPreconnected, cover, lower, upper⟩

def loopChain (loop : SimpleLoop γ a b) : List (ℤ × Track univ) :=
  [(1, ⟨a, b, γ, loop.1.1, fun _ _ => trivial⟩)]

lemma loopCycle (loop : SimpleLoop γ a b) : Cycle (loopChain loop) := by
  refine ⟨_, fun _ _ => rfl, ?_⟩
  intro w hw
  rw [loopChain, List.mem_singleton] at hw
  subst w
  exact loop.1.2

lemma loopTrace (loop : SimpleLoop γ a b) : trace (loopChain loop) = γ '' Icc a b := by
  simp [trace, loopChain, Track.trace]

theorem theorem_4_7_3 (loop : SimpleLoop γ a b) :
    ∃ inner outer : Set ℂ, JordanInterior (γ '' Icc a b) inner ∧
      JordanExterior (γ '' Icc a b) outer ∧ inner ≠ outer ∧
      (∀ z ∉ γ '' Icc a b, connectedComponentIn (γ '' Icc a b)ᶜ z = inner ∨
        connectedComponentIn (γ '' Icc a b)ᶜ z = outer) ∧
      ((∀ z ∈ inner, Winding (loopChain loop) z = 1) ∨
        (∀ z ∈ inner, Winding (loopChain loop) z = -1)) ∧
      ∀ z ∈ outer, Winding (loopChain loop) z = 0 := by
  let K := γ '' Icc a b
  have compact : IsCompact K := isCompact_Icc.image_of_continuousOn (p052_l28 loop.1.1)
  have connected : IsConnected K :=
    (isConnected_Icc (Pieces.lt loop.1.1).le).image _ (p052_l28 loop.1.1)
  have onComponent (z) (hz : z ∉ K) :
      (∀ w ∈ connectedComponentIn Kᶜ z, Winding (loopChain loop) w = Winding (loopChain loop) z) ∧
      (¬ IsBounded (connectedComponentIn Kᶜ z) → Winding (loopChain loop) z = 0) := by
    have facts := proposition_4_1_3 (loopCycle loop) (p := z) (by rw [loopTrace]; exact hz)
    rw [loopTrace] at facts
    exact facts
  obtain ⟨q, away, _, crossing⟩ := p119_l04 loop
  have unit : Winding (loopChain loop) q = 1 ∨ Winding (loopChain loop) q = -1 := by
    simpa [Winding, definition_4_1_1, Along, p058_l90, loopChain, Track.run] using crossing
  have bounded : IsBounded (connectedComponentIn Kᶜ q) := by
    by_contra unbounded
    rw [(onComponent q away).2 unbounded] at unit
    norm_num at unit
  obtain ⟨_, ⟨⟨w, hw, rfl⟩, unbounded⟩, _⟩ := p095_l68 compact
  have distinct : connectedComponentIn Kᶜ q ≠ connectedComponentIn Kᶜ w :=
    fun eq => unbounded (eq ▸ bounded)
  refine ⟨_, _, ⟨⟨q, away, rfl⟩, bounded⟩, ⟨⟨w, hw, rfl⟩, unbounded⟩, distinct, ?_,
    unit.imp (fun eq z hz => ((onComponent q away).1 z hz).trans eq)
      (fun eq z hz => ((onComponent q away).1 z hz).trans eq),
    fun z hz => ((onComponent w hw).1 z hz).trans ((onComponent w hw).2 unbounded)⟩
  obtain ⟨L, H, atMostTwo⟩ := p119_l39 compact.isClosed connected (loopTwoSided loop)
  intro z hz
  rcases atMostTwo q away with first | first <;> rcases atMostTwo w hw with last | last
  · exact (distinct (first.trans last.symm)).elim
  · rw [first, last]
    exact atMostTwo z hz
  · rw [first, last]
    exact (atMostTwo z hz).symm
  · exact (distinct (first.trans last.symm)).elim

abbrev PiecewiseJordanCurveTheorem := @theorem_4_7_3

open Filter Metric
open scoped Topology

private lemma traceConnected (jordan : JordanTrace S) : IsConnected S := by
  obtain ⟨γ, a, b, loop, rfl⟩ := jordan
  exact (isConnected_Icc (Pieces.lt loop.1.1).le).image _ (p052_l28 loop.1.1)

-- Remove the other finitely many loops. The two local sides cannot both
-- meet U, since the point is also approached from outside its closure.
lemma adjacentSide (domain : PiecewiseBoundary U) (point : p ∈ frontier U) :
    ∃ W : Set ℂ, IsOpen W ∧ p ∈ W ∧ IsPreconnected (W ∩ U) ∧
      IsPreconnected (W ∩ (closure U)ᶜ) := by
  classical
  obtain ⟨_, openU, ⟨B, loops, apart, boundary⟩, access⟩ := domain
  obtain ⟨S, member, onCurve⟩ := mem_iUnion₂.mp (boundary ▸ point :
    p ∈ ⋃ T ∈ B, T)
  let others := ⋃ T ∈ B.erase S, T
  have closed : IsClosed others := by
    apply isClosed_biUnion_finset
    intro T hT
    obtain ⟨α, c, d, loop, rfl⟩ := loops T (Finset.mem_of_mem_erase hT)
    exact (isCompact_Icc.image_of_continuousOn (p052_l28 loop.1.1)).isClosed
  have away : p ∈ othersᶜ := by
    intro hit
    obtain ⟨T, hT, there⟩ := mem_iUnion₂.mp hit
    obtain ⟨different, belongs⟩ := Finset.mem_erase.mp hT
    exact disjoint_left.mp (apart T belongs S member different) there onCurve
  obtain ⟨α, c, d, loop, traceEq⟩ := loops S member
  obtain ⟨W, within, _, openW, here, L, H, low, high, _, cover, _⟩ :=
    loopSides loop (traceEq.symm ▸ onCurve) othersᶜ closed.isOpen_compl away
  rw [traceEq] at cover
  have coincidence {z} (hz : z ∈ W) : z ∈ frontier U ↔ z ∈ S := by
    rw [boundary]
    refine ⟨fun hit => ?_, fun h => mem_iUnion₂.mpr ⟨S, member, h⟩⟩
    obtain ⟨T, hT, onT⟩ := mem_iUnion₂.mp hit
    by_cases same : T = S
    · exact same ▸ onT
    exact (within hz (mem_iUnion₂.mpr ⟨T, Finset.mem_erase.mpr ⟨same, hT⟩, onT⟩)).elim
  have sides : L ∪ H = (W ∩ U) ∪ (W ∩ (closure U)ᶜ) := by
    rw [← cover, ← inter_union_distrib_left]
    ext z
    apply and_congr_right
    intro hz
    rw [← coincidence hz, frontier, openU.interior_eq]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun out hit => h ⟨hit, out⟩,
      fun h k => h.elim k.2 (fun out => out k.1)⟩
  have split {A : Set ℂ} (connected : IsConnected A) (part : A ⊆ L ∪ H) :
      A ⊆ W ∩ U ∨ A ⊆ W ∩ (closure U)ᶜ := by
    apply connected.isPreconnected.subset_or_subset (openW.inter openU)
      (openW.inter isClosed_closure.isOpen_compl) _ (part.trans sides.subset)
    exact disjoint_left.mpr fun _ left right => right.2 (subset_closure left.2)
  obtain ⟨x, hx, inside⟩ := mem_closure_iff_nhds.mp point.1 _ (openW.mem_nhds here)
  obtain ⟨y, hy, outside⟩ := mem_closure_iff_nhds.mp (access point) _ (openW.mem_nhds here)
  have separate : Disjoint (W ∩ U) (W ∩ (closure U)ᶜ) :=
    disjoint_left.mpr fun _ left right => right.2 (subset_closure left.2)
  have recover {A D : Set ℂ} (a : A ⊆ W ∩ U) (d : D ⊆ W ∩ (closure U)ᶜ)
      (eq : A ∪ D = (W ∩ U) ∪ (W ∩ (closure U)ᶜ)) :
      W ∩ U = A ∧ W ∩ (closure U)ᶜ = D := by
    exact ⟨Subset.antisymm (fun _ h =>
      (eq.symm.subset (.inl h)).resolve_right fun k => disjoint_left.mp separate h (d k)) a,
      Subset.antisymm (fun _ h =>
      (eq.symm.subset (.inr h)).resolve_left fun k => disjoint_left.mp separate (a k) h) d⟩
  refine ⟨W, openW, here, ?_⟩
  rcases split low subset_union_left with a | a <;> rcases split high subset_union_right with b | b
  · have both := union_subset a b (sides.symm.subset (.inr ⟨hy, outside⟩))
    exact (outside (subset_closure both.2)).elim
  · obtain ⟨one, two⟩ := recover a b sides
    rw [one, two]
    exact ⟨low.isPreconnected, high.isPreconnected⟩
  · obtain ⟨one, two⟩ := recover b a ((union_comm ..).trans sides)
    rw [one, two]
    exact ⟨high.isPreconnected, low.isPreconnected⟩
  · have both := union_subset a b (sides.symm.subset (.inl ⟨hx, inside⟩))
    exact (both.2 (subset_closure inside)).elim

def openRegions (U : Set ℂ) := (connectedComponentIn U) '' U

private lemma regionFacts {C : Set ℂ} (domain : PiecewiseBoundary U) (region : C ∈ openRegions U) :
    IsOpen C ∧ C ⊆ U ∧ frontier C ⊆ frontier U ∧ (frontier C).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := region
  have openU := domain.2.1
  have sub := connectedComponentIn_subset U x
  have smaller : connectedComponentIn U x ≠ univ := by
    intro eq
    obtain ⟨R, bound⟩ := domain.1.exists_norm_le
    have impossible := bound ((R + 1 : ℝ) : ℂ) (sub (by rw [eq]; trivial))
    rw [Complex.norm_real, Real.norm_eq_abs] at impossible
    linarith [le_abs_self (R + 1)]
  refine ⟨openU.connectedComponentIn, sub, ?_, nonempty_frontier_iff.mpr
    ⟨⟨x, mem_connectedComponentIn hx⟩, smaller⟩⟩
  have avoid := componentFrontier openU.isClosed_compl (show x ∉ Uᶜ from not_not.mpr hx)
  rw [compl_compl] at avoid
  intro p hp
  exact ⟨closure_mono sub hp.1, fun h => avoid hp (interior_subset h)⟩

private lemma sideWithin {C W : Set ℂ} (region : C ∈ openRegions U)
    (connected : IsPreconnected (W ∩ U)) (openW : IsOpen W)
    (inside : p ∈ W) (near : p ∈ frontier C) : W ∩ U ⊆ C := by
  obtain ⟨x, hx, rfl⟩ := region
  obtain ⟨z, hz, there⟩ := mem_closure_iff_nhds.mp near.1 _ (openW.mem_nhds inside)
  rw [connectedComponentIn_eq there]
  exact connected.subset_connectedComponentIn ⟨hz, connectedComponentIn_subset _ _ there⟩
    inter_subset_right

lemma adjacentRegion (domain : PiecewiseBoundary U) (point : p ∈ frontier U) :
    ∃! C ∈ openRegions U, p ∈ frontier C := by
  obtain ⟨W, openW, here, connected, _⟩ := adjacentSide domain point
  obtain ⟨z, hz, inside⟩ := mem_closure_iff_nhds.mp point.1 _ (openW.mem_nhds here)
  have sub := connected.subset_connectedComponentIn (show z ∈ W ∩ U from ⟨hz, inside⟩)
    inter_subset_right
  refine ⟨connectedComponentIn U z, ⟨⟨z, inside, rfl⟩, ?_, ?_⟩, ?_⟩
  · apply mem_closure_iff_nhds.mpr
    intro V near
    obtain ⟨w, ⟨inV, inW⟩, inU⟩ :=
      mem_closure_iff_nhds.mp point.1 _ (inter_mem near (openW.mem_nhds here))
    exact ⟨w, inV, sub ⟨inW, inU⟩⟩
  · exact fun h => point.2 (interior_mono (connectedComponentIn_subset _ _) h)
  · rintro C ⟨belongs, touches⟩
    have inC := sideWithin belongs connected openW here touches ⟨hz, inside⟩
    obtain ⟨x, _, rfl⟩ := belongs
    exact connectedComponentIn_eq inC

private lemma propagateRegion {C : Set ℂ} (domain : PiecewiseBoundary U)
    (region : C ∈ openRegions U) (curve : JordanTrace S) (boundary : S ⊆ frontier U)
    (onCurve : p ∈ S) (touches : p ∈ frontier C) : S ⊆ frontier C := by
  intro z hz
  suffices p ∈ frontier C → z ∈ frontier C from this touches
  apply (traceConnected curve).isPreconnected.induction₂'
    (fun x y => x ∈ frontier C → y ∈ frontier C) _ _ onCurve hz
  · intro x hx
    obtain ⟨W, openW, here, connected, _⟩ := adjacentSide domain (boundary hx)
    have lift {u v} (inW : u ∈ W) (other : v ∈ W) (onS : v ∈ S) (near : u ∈ frontier C) :
        v ∈ frontier C := by
      have side := sideWithin region connected openW inW near
      refine ⟨mem_closure_iff_nhds.mpr ?_, fun h =>
        (boundary onS).2 (interior_mono (regionFacts domain region).2.1 h)⟩
      intro V nearV
      obtain ⟨y, ⟨inV, hereY⟩, inU⟩ := mem_closure_iff_nhds.mp (boundary onS).1 _
        (inter_mem nearV (openW.mem_nhds other))
      exact ⟨y, inV, side ⟨hereY, inU⟩⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (openW.mem_nhds here),
      self_mem_nhdsWithin] with y inW onS
    exact ⟨lift here inW onS, lift inW here hx⟩
  · exact fun _ _ _ _ _ _ first second => second ∘ first

theorem p120_l10 (domain : PiecewiseBoundary U) :
    (∀ S, JordanTrace S → S ⊆ frontier U →
      ∃! C ∈ openRegions U, S ⊆ frontier C) ∧
    (openRegions U).Finite ∧ ∀ C ∈ openRegions U, PiecewiseBoundary C := by
  classical
  have adjacent (S) (curve : JordanTrace S) (boundary : S ⊆ frontier U) :
      ∃! C ∈ openRegions U, S ⊆ frontier C := by
    obtain ⟨p, hp⟩ := (traceConnected curve).nonempty
    obtain ⟨C, ⟨region, touches⟩, unique⟩ := adjacentRegion domain (boundary hp)
    exact ⟨C, ⟨region, propagateRegion domain region curve boundary hp touches⟩,
      fun D hD => unique D ⟨hD.1, hD.2 hp⟩⟩
  obtain ⟨B, loops, apart, allLoops⟩ := domain.2.2.1
  have onFrontier (S) (hS : S ∈ B) : S ⊆ frontier U :=
    fun _ hx => allLoops.symm.subset (mem_iUnion₂.mpr ⟨S, hS, hx⟩)
  refine ⟨adjacent, ?_, ?_⟩
  · have chooseRegion (S : Set ℂ) : ∃ C, S ∈ B → C ∈ openRegions U ∧ S ⊆ frontier C := by
      by_cases hS : S ∈ B
      · obtain ⟨C, hC, _⟩ := adjacent S (loops S hS) (onFrontier S hS)
        exact ⟨C, fun _ => hC⟩
      · exact ⟨∅, fun member => (hS member).elim⟩
    choose owner assigned using chooseRegion
    apply (B.finite_toSet.image owner).subset
    intro C region
    obtain ⟨_, _, sub, p, hp⟩ := regionFacts domain region
    obtain ⟨S, hS, onS⟩ := mem_iUnion₂.mp (allLoops.subset (sub hp))
    obtain ⟨member, contains⟩ := assigned S hS
    exact ⟨S, hS, (adjacentRegion domain (sub hp)).unique ⟨member, contains onS⟩ ⟨region, hp⟩⟩
  · intro C region
    obtain ⟨openC, sub, boundary, _⟩ := regionFacts domain region
    refine ⟨domain.1.subset sub, openC, ⟨B.filter (fun S => S ⊆ frontier C),
      fun S hS => loops S (Finset.mem_filter.mp hS).1, fun S hS T hT =>
        apart S (Finset.mem_filter.mp hS).1 T (Finset.mem_filter.mp hT).1, ?_⟩,
      boundary.trans (domain.2.2.2.trans (closure_mono (compl_subset_compl.mpr (closure_mono sub))))⟩
    ext z
    constructor
    · intro hz
      obtain ⟨S, hS, onS⟩ := mem_iUnion₂.mp (allLoops.subset (boundary hz))
      have whole := propagateRegion domain region (loops S hS) (onFrontier S hS) onS hz
      exact mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, whole⟩, onS⟩
    · intro hz
      obtain ⟨S, hS, onS⟩ := mem_iUnion₂.mp hz
      exact (Finset.mem_filter.mp hS).2 onS

abbrev BoundaryLoopAdjacency := @p120_l10

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
