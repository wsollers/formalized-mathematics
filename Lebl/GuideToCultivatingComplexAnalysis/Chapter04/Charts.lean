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

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
