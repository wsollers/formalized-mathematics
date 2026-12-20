import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Germs
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Metric Chapter02 Chapter05
open scoped Topology
variable {γ σ : Trace} {F : Family} {f g : ℂ → ℂ} {W : Set ℂ} {s t : Time}

lemma partitionInduction {ι : Type*} {V : ι → Set Time} (o : ∀ i, IsOpen (V i))
    (c : ∀ t, ∃ i, t ∈ V i) {P : Time → Prop} (base : P 0)
    (step : ∀ s t i, s < t → Icc s t ⊆ V i → P s → P t) : P 1 := by
  obtain ⟨u,e,l,⟨n,h⟩,m⟩ := exists_monotone_Icc_subset_open_cover_unitInterval o
    (fun x _ => mem_iUnion.mpr (c x))
  have H (k : ℕ) : P (u k) := by
    induction k with
    | zero => rwa [e]
    | succ k ih =>
      rcases (l (Nat.le_succ k)).eq_or_lt with r|r
      · rwa [← r]
      obtain ⟨i,j⟩ := m k
      exact step _ _ i r j ih
  simpa [h n le_rfl] using H n

def append (F : Family) (s : Time) (g : ℂ → ℂ) : Family := fun x => if x ≤ s then F x else g

lemma Coherent.append_piece (h : Coherent γ F (Iic s)) (l : s ≤ t)
    (a : ∀ x ∈ Icc s t, AnalyticAt ℂ g (γ x)) (e : F s =ᶠ[𝓝 (γ s)] g) :
    Coherent γ (append F s g) (Iic t) := by
  intro x hx
  rcases lt_trichotomy x s with u|u|u
  · rw [append,if_pos u.le]
    refine ⟨(h x u.le).1,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u),
      (eventually_nhdsWithin_iff.mp (h x u.le).2).filter_mono nhdsWithin_le_nhds] with y hy v
    rw [append,if_pos (le_of_lt hy)]
    exact v (le_of_lt hy)
  · subst x
    refine ⟨by simpa [append] using (h s (mem_Iic.mpr le_rfl)).1,?_⟩
    filter_upwards [(eventually_nhdsWithin_iff.mp (h s (mem_Iic.mpr le_rfl)).2).filter_mono nhdsWithin_le_nhds,
      (γ.continuous.continuousAt.eventually e.eventuallyEq_nhds).filter_mono nhdsWithin_le_nhds]
      with y u v
    simp only [append,ite_true,le_refl]
    split
    next j => exact u j
    exact v.symm
  refine ⟨by simpa [append,u.not_ge] using a x ⟨u.le,hx⟩,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds u)] with y hy
  simp only [append,if_neg (not_le.mpr hy),if_neg u.not_ge]; exact .rfl

abbrev Link := Time × Time × DiscPiece

-- The list is stored newest first. Each constructor adds a strictly positive time interval.
inductive Chain (W : Set ℂ) (f : ℂ → ℂ) (γ : Trace) : Time → DiscPiece → List Link → Prop
  | first {t : Time} {D : DiscPiece} : 0 < t → MapsTo γ (Icc 0 t) D.set → D.set ⊆ W →
      EqOn D.val f D.set → Chain W f γ t D [(0,t,D)]
  | step {s t : Time} {A D : DiscPiece} {L} : Chain W f γ s A L → s < t → MapsTo γ (Icc s t) D.set →
      EqOn A.val D.val (A.set ∩ D.set) → Chain W f γ t D ((s,t,D)::L)

variable {D : DiscPiece} {L : List Link}

lemma Chain.last (h : Chain W f γ t D L) : γ t ∈ D.set := by
  cases h with
  | first l m _ _ => exact m (right_mem_Icc.mpr l.le)
  | step _ l m _ => exact m (right_mem_Icc.mpr l.le)

def Reads (γ : Trace) (F : Family) (L : List Link) :=
  ∀ l ∈ L, ∀ x ∈ Icc l.1 l.2.1, F x =ᶠ[𝓝 (γ x)] l.2.2.val

lemma Chain.realize (h : Chain W f γ t D L) :
    ∃ F, Coherent γ F (Iic t) ∧ F 0 =ᶠ[𝓝 (γ 0)] f ∧ F t =ᶠ[𝓝 (γ t)] D.val ∧
      Reads γ F L ∧ ∀ l ∈ L, l.2.1 ≤ t := by
  induction h with
  | @first t D l m _ a =>
    refine ⟨fun _ => D.val,fun x hx =>
      ⟨analytic D.op D.hol _ (m ⟨bot_le,hx⟩),Eventually.of_forall fun _ => .rfl⟩,
      a.eventuallyEq_of_mem (D.op.mem_nhds (m (left_mem_Icc.mpr l.le))),.rfl,?_,?_⟩
    · intro y hy x hx
      obtain rfl := List.mem_singleton.mp hy
      exact .rfl
    simp
  | @step s t A D L h l m a ih =>
    obtain ⟨F,b,c,d,r,k⟩ := ih
    have e := d.trans (a.eventuallyEq_of_mem (inter_mem (A.op.mem_nhds h.last)
      (D.op.mem_nhds (m (left_mem_Icc.mpr l.le)))))
    refine ⟨append F s D.val,b.append_piece l.le (fun x hx => analytic D.op D.hol _ (m hx)) e,
      by simpa [append] using c,by simp [append,l.not_ge],?_,?_⟩
    · intro y hy x hx
      rcases List.mem_cons.mp hy with rfl|u
      · rcases (show s ≤ x from hx.1).eq_or_lt with rfl|v
        · simpa [append] using e
        simp [append,v.not_ge]
      rw [append,if_pos (hx.2.trans (k y u))]
      exact r y u x hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl|u
    · exact le_rfl
    exact (k y u).trans l.le

lemma Chain.run (h : Chain W f γ 1 D L) (w : W ∈ 𝓝 (γ 0)) :
    ∃ F, Continues W f γ F ∧ F 1 =ᶠ[𝓝 (γ 1)] D.val ∧ Reads γ F L := by
  obtain ⟨F,a,b,c,d,_⟩ := h.realize
  exact ⟨F,(p224_l14 w).mpr ⟨by rwa [show Iic (1 : Time) = univ from Set.eq_univ_of_forall (fun x => x.property.2)] at a,b⟩,c,d⟩

theorem p224_l41 (w : W ∈ 𝓝 (γ 0)) (h : GermPath f γ F) :
    ∃ D L, Chain W f γ 1 D L ∧ F 1 =ᶠ[𝓝 (γ 1)] D.val := by
  obtain ⟨D,_,v,m,l,a⟩ := h.discs w
  let V (x : Time) := interior {y | γ y ∈ (D x).set ∧ F y =ᶠ[𝓝 (γ y)] (D x).val ∧
    (y = 0 → x = 0)}
  have cover (x : Time) : x ∈ V x := by
    have b : ∀ᶠ y in 𝓝 x, y = 0 → x = 0 := by
      by_cases r : x = 0
      · exact Eventually.of_forall fun _ _ => r
      filter_upwards [isOpen_compl_singleton.eventually_mem r] with y hy
      exact fun j => (hy j).elim
    apply mem_interior_iff_mem_nhds.mpr
    simp only [v]
    exact (γ.continuous.continuousAt.eventually ((D x).op.eventually_mem (m x))).and
      ((h.near x).and b)
  let P := fun t => t = 0 ∨ ∃ A L, Chain W f γ t A L ∧ F t =ᶠ[𝓝 (γ t)] A.val
  have H : P 1 := by
    apply partitionInduction (V := V) (fun _ => isOpen_interior) (fun x => ⟨x,cover x⟩)
      (.inl rfl)
    intro s t i j u prev
    have r := interior_subset (u (left_mem_Icc.mpr j.le))
    have k : MapsTo γ (Icc s t) (D i).set := fun y hy => (interior_subset (u hy)).1
    have endEq := (interior_subset (u (right_mem_Icc.mpr j.le))).2.1
    rcases prev with z|⟨A,L,H,e⟩
    · have b := r.2.2 z
      subst s; subst i
      exact .inr ⟨D 0,_,.first j k l a,endEq⟩
    exact .inr ⟨D i,_,.step H j k (DiscPiece.agree H.last r.1
      (e.symm.trans r.2.1)),endEq⟩
  exact H.resolve_left one_ne_zero
abbrev FiniteDiscSubdivision := @p224_l41

theorem proposition_10_2_3 (w : W ∈ 𝓝 (γ 0)) :
    ((∃ F, Continues W f γ F) ↔ ∃ D L, Chain W f γ 1 D L) ∧
    ∀ D L, Chain W f γ 1 D L → ∀ F, Continues W f γ F →
      ∀ l ∈ L, ∀ x ∈ Icc l.1 l.2.1,
        F x =ᶠ[𝓝 (γ x)] l.2.2.val ∧ ContinuedValue γ F x = l.2.2.val (γ x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨F,h⟩
    obtain ⟨D,L,k,_⟩ := p224_l41 w h.germs
    exact ⟨D,L,k⟩
  · rintro ⟨D,L,h⟩
    obtain ⟨F,k,_⟩ := h.run w
    exact ⟨F,k⟩
  intro D L h F k l y x z
  obtain ⟨G,b,_,r⟩ := h.run w
  have e := (k.germs.unique b.germs x).trans (r l y x z)
  exact ⟨e,e.self_of_nhds⟩
abbrev FiniteChainCriterion := @proposition_10_2_3
abbrev exercise_10_2_3 := @proposition_10_2_3
abbrev ReadAnyDiscInChain := @exercise_10_2_3

theorem p225_l17 (h : Chain W f γ t D L) :
    ∃ ε > 0, ∀ σ : Trace, (∀ x, dist (σ x) (γ x) < ε) → Chain W f σ t D L := by
  have margin {a b : Time} {A : DiscPiece} (m : MapsTo γ (Icc a b) A.set) :
      ∃ ε > 0, ∀ σ : Trace, (∀ x, dist (σ x) (γ x) < ε) → MapsTo σ (Icc a b) A.set := by
    obtain ⟨ε,e,s⟩ := (isCompact_Icc.image γ.continuous).exists_thickening_subset_open
      A.op m.image_subset
    exact ⟨ε,e,fun σ k x hx => s (mem_thickening_iff.mpr ⟨γ x,mem_image_of_mem _ hx,k x⟩)⟩
  induction h with
  | first l m s a =>
    obtain ⟨ε,e,b⟩ := margin m
    exact ⟨ε,e,fun σ k => .first l (b σ k) s a⟩
  | step _ l m a ih =>
    obtain ⟨ε,e,b⟩ := margin m
    obtain ⟨δ,j,k⟩ := ih
    exact ⟨min ε δ,lt_min e j,fun σ h => .step (k σ (fun x => (lt_min_iff.mp (h x)).2))
      l (b σ (fun x => (lt_min_iff.mp (h x)).1)) a⟩
abbrev UniformChainMargin := @p225_l17

theorem proposition_10_2_4 (w : W ∈ 𝓝 (γ 0)) (h : Continues W f γ F) :
    ∃ ε > 0, ∀ σ : Trace, σ 0 = γ 0 → σ 1 = γ 1 → (∀ x, dist (σ x) (γ x) < ε) →
      ∃ G, Continues W f σ G ∧ G 1 =ᶠ[𝓝 (γ 1)] F 1 ∧ ContinuedValue σ G 1 = ContinuedValue γ F 1 := by
  obtain ⟨D,L,a,e⟩ := p224_l41 w h.germs
  obtain ⟨ε,v,k⟩ := p225_l17 a
  refine ⟨ε,v,fun σ p q m => ?_⟩
  obtain ⟨G,b,j,_⟩ := (k σ m).run (by rwa [p])
  rw [q] at j
  have E := j.trans e.symm
  exact ⟨G,b,E,by simpa only [ContinuedValue,p224_l18,q] using E.self_of_nhds⟩
abbrev NearbyPathsPreserveEndpointGerm := @proposition_10_2_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
