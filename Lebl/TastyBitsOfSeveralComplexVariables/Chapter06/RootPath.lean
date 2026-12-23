import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.GlobalSheets
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Discriminant

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Metric Set Filter Function
open scoped Topology unitInterval
variable {n : ℕ} {U : Set (Space n)} {D : Set ℂ} {F : Space n × ℂ → ℂ}

namespace RootPath

/-- Join nearby regular values over successive short time intervals.
The vertices need not themselves vary continuously with time. -/
lemma interpolate (γ : C(I,Space n)) {r : ℝ} (pos : 0 < r)
    {S : Set (Space n)} (paths : ∀ t : I, IsPathConnected (ball (γ t) (2*r) ∩ S))
    (vertex : I → Space n) (close : ∀ t, dist (vertex t) (γ t) < r)
    (good : ∀ t, vertex t ∈ S) :
    ∃ δ : C(I,Space n), δ 0 = vertex 0 ∧ ∀ t, δ t ∈ S ∧ dist (δ t) (γ t) < 3*r := by
  classical
  let V (t : I) := γ ⁻¹' ball (γ t) r
  have cover : univ ⊆ ⋃ t, V t := fun t _ => mem_iUnion.mpr ⟨t,mem_ball_self pos⟩
  obtain ⟨τ,first,mono,⟨N,last⟩,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun t => isOpen_ball.preimage γ.continuous) cover
  have construct (j : ℕ) : ∃ δ : C(I,Space n), δ 0 = vertex 0 ∧ δ (τ j) = vertex (τ j) ∧
      ∀ t ≤ τ j, δ t ∈ S ∧ dist (δ t) (γ t) < 3*r := by
    induction j with
    | zero =>
      rw [first]
      refine ⟨.const I (vertex 0),rfl,rfl,?_⟩
      intro t ht
      have eq : t = 0 := le_antisymm ht bot_le
      subst t
      exact ⟨good _,(close _).trans (by linarith)⟩
    | succ j ih =>
      obtain ⟨δ,start,finish,bound⟩ := ih
      obtain ⟨s,part⟩ := small j
      rcases (mono (Nat.le_succ j)).eq_or_lt with eq | lt
      · rw [← eq]
        exact ⟨δ,start,finish,bound⟩
      have near (t) (ht : t ∈ Icc (τ j) (τ (j+1))) : dist (γ t) (γ s) < r := part ht
      have endpoint (t) (ht : t ∈ Icc (τ j) (τ (j+1))) :
          vertex t ∈ ball (γ s) (2*r) ∩ S := by
        refine ⟨mem_ball.mpr ((dist_triangle _ (γ t) _).trans_lt ?_),good _⟩
        linarith [close t, near t ht]
      obtain ⟨P,inBall⟩ := (paths s).joinedIn _ (endpoint _ (left_mem_Icc.mpr lt.le))
        _ (endpoint _ (right_mem_Icc.mpr lt.le))
      let ρ (t : I) := (t.val - (τ j).val) / ((τ (j+1)).val - (τ j).val)
      have denominator : (τ (j+1)).val - (τ j).val ≠ 0 := sub_ne_zero.mpr (ne_of_gt lt)
      have zero : ρ (τ j) = 0 := by simp [ρ]
      have one : ρ (τ (j+1)) = 1 := div_self denominator
      let next (t : I) := if t ≤ τ j then δ t else P.extend (ρ t)
      have cont : Continuous next := by
        apply Continuous.if_le δ.continuous (P.continuous_extend.comp (by unfold ρ; fun_prop))
          continuous_id continuous_const
        intro t eq
        change t = τ j at eq
        subst t
        simpa [zero] using finish
      refine ⟨⟨next,cont⟩,(if_pos (show (0 : I) ≤ τ j from bot_le)).trans start,?_,?_⟩
      · change next _ = _
        simp [next,lt.not_ge,one]
      intro t ht
      change next t ∈ S ∧ dist (next t) _ < _
      by_cases left : t ≤ τ j
      · simpa only [next,if_pos left] using bound t left
      have hit : P.extend (ρ t) ∈ range P := by rw [← P.extend_range]; exact mem_range_self (ρ t)
      obtain ⟨u,hu⟩ := hit
      have mem := inBall u
      rw [hu] at mem
      unfold next
      rw [if_neg left]
      refine ⟨mem.2,(dist_triangle _ (γ s) _).trans_lt ?_⟩
      rw [dist_comm (γ s)]
      linarith [mem_ball.mp mem.1,near t ⟨(lt_of_not_ge left).le,ht⟩]
  obtain ⟨δ,first,_,bound⟩ := construct N
  rw [last N le_rfl] at bound
  exact ⟨δ,first,fun t => bound t le_top⟩

open RootSheets

lemma liftRegular {S : Set (Space n)}
    (cov : IsCoveringMapOn (base (D := D) (F := F)) S)
    (δ : C(I,Space n)) (inside : ∀ t, δ t ∈ S) {z : ℂ} (root : z ∈ zerosAt F D (δ 0)) :
    ∃ β : C(I,ℂ), β 0 = z ∧ ∀ t, β t ∈ zerosAt F D (δ t) := by
  let π : Graph D F → Space n := base
  let e : π ⁻¹' S := ⟨⟨(δ 0,z),root⟩,inside 0⟩
  let path : C(I,S) := ⟨fun t => ⟨δ t,inside t⟩,δ.continuous.subtype_mk _⟩
  obtain ⟨G,proj,initial⟩ := cov.isCoveringMap_restrictPreimage.exists_path_lifts path e rfl
  refine ⟨⟨fun t => (G t).val.val.2,
    (continuous_subtype_val.comp (continuous_subtype_val.comp G.continuous)).snd⟩,?_,?_⟩
  · exact congrArg (fun y : π ⁻¹' S => y.val.val.2) initial
  intro t
  have eq : (G t).val.val.1 = δ t := congrArg Subtype.val (congrFun proj t)
  rw [← eq]
  exact (G t).val.property

/-- Perturb a path off the discriminant, choosing the initial root
in any prescribed neighborhood of the given one. -/
lemma perturb (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (h : DifferentiableOn ℂ F (U ×ˢ D)) {m : ℕ} {Δ : Space n → ℂ}
    (disc : p178_l09 U D F m Δ) (γ : C(I,Space n)) (inside : ∀ t, γ t ∈ U)
    {c : ℂ} (root : c ∈ zerosAt F D (γ 0)) {ε : ℝ} (pos : 0 < ε) :
    ∃ (δ : C(I,Space n)) (β : C(I,ℂ)), dist (β 0) c < ε ∧
      ∀ t, δ t ∈ U ∧ dist (δ t) (γ t) < ε ∧ β t ∈ zerosAt F D (δ t) := by
  classical
  let S := regularSet U Δ
  obtain ⟨reg,dense⟩ := p178_l08 o disc.1 disc.2.1
  obtain ⟨R,rp,tube⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open o.1
    (range_subset_iff.mpr inside)
  let r := min R ε / 4
  have small : 2*r < R ∧ 3*r < ε := by
    unfold r
    constructor <;> linarith [min_le_left R ε,min_le_right R ε]
  have pr : 0 < r := by unfold r; positivity
  have paths (t : I) : IsPathConnected (ball (γ t) (2*r) ∩ S) := by
    let B := ball (γ t) (2*r)
    have sub : B ⊆ U := fun y hy => tube (mem_thickening_iff.mpr
      ⟨γ t,mem_range_self t,(mem_ball.mp hy).trans small.1⟩)
    have dom : Chapter00.Domain B := ⟨isOpen_ball,⟨⟨γ t,mem_ball_self (by positivity)⟩,
      Metric.isPreconnected_ball⟩⟩
    have nz : ¬ EqOn Δ 0 B := by
      obtain ⟨x,hx,hxs⟩ := Metric.mem_closure_iff.mp (dense (inside t)) (2*r) (by positivity)
      exact fun eq => hx.2 (eq (show x ∈ B from mem_ball.mpr ((dist_comm _ _).trans_lt hxs)))
    have localDom := (p178_l08 dom (disc.1.mono sub) nz).1
    have eq : B ∩ S = regularSet B Δ := by
      ext x
      exact ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,sub m.1,m.2⟩⟩
    rw [eq]
    exact localDom.1.isConnected_iff_isPathConnected.mp localDom.2
  obtain ⟨T,_,_,_,_,sub,_,_,persist⟩ := root_tube o.1 d.1 h (inside 0)
    (disc.2.2 _ (inside 0)).1 root (ball_mem_nhds c pos)
  obtain ⟨x,hx,good⟩ := mem_closure_iff_nhds.mp (dense (inside 0)) _
    (inter_mem (ball_mem_nhds (γ 0) pr) persist)
  obtain ⟨z,hz,vanish⟩ := hx.2.1
  choose a regA near using fun t => Metric.mem_closure_iff.mp (dense (inside t)) r pr
  let vertex (t : I) := if t = 0 then x else a t
  have close (t) : dist (vertex t) (γ t) < r := by
    unfold vertex
    split
    · subst t
      exact hx.1
    · exact (dist_comm _ _).trans_lt (near t)
  have allowed (t) : vertex t ∈ S := by unfold vertex; split; exact good; exact regA t
  obtain ⟨δ,start,approx⟩ := interpolate γ pr paths vertex close allowed
  have initial : z ∈ zerosAt F D (δ 0) := by
    rw [start,show vertex 0 = x from if_pos rfl]
    exact ⟨(sub hz).2,vanish⟩
  have cov : IsCoveringMapOn (base (D := D) (F := F)) S :=
    covering (m := m) reg.1 d.1 (h.mono (prod_mono inter_subset_left Subset.rfl))
      fun x hxs => ⟨(disc.2.2 x hxs.1).1,(disc.2.2 x hxs.1).2.1 hxs.2⟩
  obtain ⟨β,beginning,roots⟩ := liftRegular cov δ (fun t => (approx t).1) initial
  exact ⟨δ,β,by rw [beginning]; exact (sub hz).1,
    fun t => ⟨(approx t).1.1,(approx t).2.trans small.2,roots t⟩⟩

/-- A pointwise limit of the lifted paths is continuous. Around any
one time, separate the chosen root from the rest by two open sets.
The whole image of a short time interval must stay on the same side
of that separation, uniformly for all sufficiently close paths. -/
lemma limitContinuous (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F))
    (γ : C(I,Space n)) (inside : ∀ t, γ t ∈ U) (α : I → ℂ)
    (roots : ∀ t, α t ∈ zerosAt F D (γ t)) {L : Filter ℕ} [L.NeBot]
    {δ : ℕ → C(I,Space n)} {β : ℕ → C(I,ℂ)}
    (approx : ∀ r > 0, ∀ᶠ j in L, ∀ t, dist (δ j t) (γ t) < r)
    (valid : ∀ j t, δ j t ∈ U ∧ β j t ∈ zerosAt F D (δ j t))
    (limit : ∀ t, Tendsto (fun j => β j t) L (𝓝 (α t))) :
    Continuous α := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε pos
  let Z := zerosAt F D (γ t)
  have fin : Z.Finite := p178_l14 b d h e (inside t)
  obtain ⟨W,nbhd,dis⟩ := fin.t2_separation
  let A := W (α t) ∩ ball (α t) (ε/2)
  let B := ⋃ z ∈ Z \ {α t}, W z
  have opA : IsOpen A := (nbhd _).2.inter isOpen_ball
  have opB : IsOpen B := isOpen_biUnion fun z _ => (nbhd z).2
  have a : α t ∈ A := ⟨(nbhd _).1,mem_ball_self (half_pos pos)⟩
  have sep : Disjoint A B := by
    apply disjoint_left.mpr
    intro w ha hb
    obtain ⟨z,hz,hw⟩ := mem_iUnion₂.mp hb
    exact disjoint_left.mp (dis hz.1 (roots t) hz.2) hw ha.1
  have cover : Z ⊆ A ∪ B := by
    intro z hz
    by_cases same : z = α t
    · exact Or.inl (same.symm ▸ a)
    exact Or.inr (mem_iUnion₂.mpr ⟨z,⟨hz,same⟩,(nbhd z).1⟩)
  obtain ⟨R,rp,trap⟩ := Metric.mem_nhds_iff.mp
    (p178_l16_confinement b h e (inside t) (opA.union opB) cover)
  obtain ⟨r,pr,near⟩ := Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := t))
    (R/2) (half_pos rp)
  refine ⟨r,pr,?_⟩
  intro s hs
  have short (u) (hu : u ∈ uIcc t s) : dist u t < r := by
    change dist (u : ℝ) (t : ℝ) < r
    change dist (s : ℝ) (t : ℝ) < r at hs
    rw [Real.dist_eq,abs_lt] at hs ⊢
    rcases mem_uIcc.mp hu with ⟨left,right⟩ | ⟨left,right⟩
    · change (t : ℝ) ≤ u at left
      change (u : ℝ) ≤ s at right
      constructor <;> linarith
    · change (s : ℝ) ≤ u at left
      change (u : ℝ) ≤ t at right
      constructor <;> linarith
  suffices α s ∈ closedBall (α t) (ε/2) from (mem_closedBall.mp this).trans_lt (half_lt_self pos)
  apply isClosed_closedBall.mem_of_tendsto (limit s)
  filter_upwards [approx (R/2) (half_pos rp),(limit t).eventually (opA.eventually_mem a)]
    with j close hit
  have inUnion : β j '' uIcc t s ⊆ A ∪ B := by
    rintro _ ⟨u,hu,rfl⟩
    have ok : δ j u ∈ ball (γ t) R := by
      apply mem_ball.mpr
      exact (dist_triangle _ (γ u) _).trans_lt (by linarith [close u,near (short u hu)])
    exact trap ok (valid j u).1 (valid j u).2
  have connected : IsPreconnected (β j '' uIcc t s) := isPreconnected_uIcc.image (β j) (β j).continuous.continuousOn
  have stay := connected.subset_left_of_subset_union opA opB sep inUnion
    ⟨β j t,mem_image_of_mem _ left_mem_uIcc,hit⟩
  exact ball_subset_closedBall (stay (mem_image_of_mem _ right_mem_uIcc)).2

end RootPath

open RootPath

/-- Lebl's approximation argument, including the limit across the
discriminant. Compactness is used in the topology of pointwise
convergence. Continuity follows separately by trapping the roots. -/
theorem exercise_6_3_4 (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (cont : ContinuousOn F (U ×ˢ closure D))
    (h : DifferentiableOn ℂ F (U ×ˢ D))
    (boundary : ∀ x ∈ U, ∀ z ∈ frontier D, F (x,z) ≠ 0)
    (γ : C(I,Space n)) (inside : ∀ t, γ t ∈ U)
    {c : ℂ} (hc : c ∈ D) (zero : F (γ 0,c) = 0) :
    ∃ α : C(I,ℂ), α 0 = c ∧ ∀ t, α t ∈ D ∧ F (γ t,α t) = 0 := by
  classical
  have e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F) := by
    intro x hx t ht hit
    have away := eventually_nhdsWithin_iff.mp ((cont (x,t) ⟨hx,ht.1⟩).eventually
      (isClosed_singleton.isOpen_compl.eventually_mem
        (show F (x,t) ∈ ({0} : Set ℂ)ᶜ from boundary x hx t ht)))
    obtain ⟨y,near,hy⟩ := mem_closure_iff_nhds.mp hit _ away
    exact near ⟨hy.1.1,subset_closure hy.1.2⟩ hy.2
  obtain ⟨m,_,disc⟩ := theorem_6_3_3_corrected o d b h e
  obtain ⟨ε,_,pos,shrink⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose δ β start good using fun j => perturb o d h disc γ inside
    (show c ∈ zerosAt F D (γ 0) from ⟨hc,zero⟩) (pos j)
  let values : ℕ → I → ℂ := fun j => β j
  have compact : IsCompact {g : I → ℂ | ∀ t, g t ∈ closure D} :=
    isCompact_pi_infinite fun _ => b.isCompact_closure
  obtain ⟨α,closed,cluster⟩ := compact.exists_mapClusterPt (f := atTop) (u := values)
    (le_principal_iff.mpr (show ∀ᶠ j in atTop, ∀ t, values j t ∈ closure D from
      Eventually.of_forall fun j t => subset_closure (good j t).2.2.1))
  let L := comap values (𝓝 α) ⊓ atTop
  haveI : L.NeBot := neBot_inf_comap_iff_map'.mpr cluster
  have lim := tendsto_pi_nhds.mp (show Tendsto values L (𝓝 α) from
    tendsto_comap.mono_left inf_le_left)
  have close (r : ℝ) (rp : 0 < r) : ∀ᶠ j in L, ε j < r :=
    (shrink.mono_left (show L ≤ atTop from inf_le_right)).eventually (gt_mem_nhds rp)
  have first : α 0 = c := by
    apply tendsto_nhds_unique (lim 0)
    exact Metric.tendsto_nhds.mpr fun r rp => (close r rp).mono fun j hj => (start j).trans hj
  have roots (t) : α t ∈ zerosAt F D (γ t) := by
    have baseLim : Tendsto (fun j => δ j t) L (𝓝 (γ t)) :=
      Metric.tendsto_nhds.mpr fun r rp => (close r rp).mono fun j hj => (good j t).2.1.trans hj
    have pairLim := baseLim.prodMk_nhds (lim t)
    have inDom : ∀ᶠ j in L, (δ j t,values j t) ∈ U ×ˢ closure D :=
      Eventually.of_forall fun j => ⟨(good j t).1,subset_closure (good j t).2.2.1⟩
    have vanish : F (γ t,α t) = 0 := by
      apply tendsto_nhds_unique ((cont (γ t,α t) ⟨inside t,closed t⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨pairLim,inDom⟩))
      exact (show Tendsto (fun _ => (0 : ℂ)) L (𝓝 0) from tendsto_const_nhds).congr
        (fun j => (good j t).2.2.2.symm)
    refine ⟨?_,vanish⟩
    by_contra out
    exact boundary _ (inside t) _ ⟨closed t,fun hi => out (interior_subset hi)⟩ vanish
  have continuous := limitContinuous d b h e γ inside α roots (L := L) (δ := δ) (β := β)
    (fun r rp => (close r rp).mono fun j hj t => (good j t).2.1.trans hj)
    (fun j t => ⟨(good j t).1,(good j t).2.2⟩) lim
  exact ⟨⟨α,continuous⟩,first,roots⟩

abbrev RootPathAcrossCollisions := @exercise_6_3_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
