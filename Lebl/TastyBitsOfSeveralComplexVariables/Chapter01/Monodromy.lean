import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Filter Metric
open scoped Topology
variable {n : ℕ} {D U : Set (Space n)} {f : Space n → ℂ}

private lemma ball_geometry (p : Space n) (r : ℝ) (h : 0 < r) :
    IsOpen (p014_l09 p r) ∧ Convex ℝ (p014_l09 p r) ∧ p ∈ p014_l09 p r := by
  have e : p014_l09 p r = euclid n ⁻¹' ball (euclid n p) r := by
    ext z; simp [p014_l09,mem_ball,dist_eq_norm_sub,← map_sub,norm_euclid]
  rw [e]
  exact ⟨isOpen_ball.preimage (euclid n).continuous,
    (convex_ball _ _).linear_preimage ((euclid n).toLinearMap.restrictScalars ℝ),
    mem_ball_self h⟩

-- The radius of a continuation need not depend continuously on time. Instead
-- work with a representative on one fixed box for a neighborhood of each time.
private structure Branch (n : ℕ) where
  V : Set (Space n)
  g : Space n → ℂ
  ho : IsOpen V
  hc : Convex ℝ V
  hg : definition_1_1_2 V g

private lemma compare_branches {b c : Branch n} {x y : Space n}
    (hx : x ∈ b.V ∩ c.V) (hy : y ∈ b.V ∩ c.V) (he : b.g =ᶠ[𝓝 x] c.g) :
    b.g =ᶠ[𝓝 y] c.g := by
  have ho := b.ho.inter c.ho
  exact (p025_l23 ⟨ho,(b.hc.inter c.hc).isConnected ⟨x,hx⟩⟩
    (of_joint ho ((joint b.ho b.hg).mono inter_subset_left))
    (of_joint ho ((joint c.ho c.hg).mono inter_subset_right)) hx he
    ).eventuallyEq_of_mem (ho.mem_nhds hy)

private def represents (γ : unitInterval → Space n) (u : unitInterval → Space n → ℂ)
    (t : unitInterval) (b : Branch n) :=
  ∀ᶠ s in 𝓝 t, γ s ∈ b.V ∧ u s =ᶠ[𝓝 (γ s)] b.g

private def tracks (γ : unitInterval → Space n) (u : unitInterval → Space n → ℂ) :=
  ∀ t, ∃ b, represents γ u t b

private lemma track_of_continuation {γ : C(unitInterval, Space n)} (h : p027_l03 D f γ) :
    ∃ u, tracks γ u ∧ u 0 =ᶠ[𝓝 (γ 0)] f := by
  obtain ⟨r,u,h⟩ := h
  let B (t) := p014_l09 (γ t) (r t)
  obtain ⟨h₀,he,hd,ha⟩ := h
  have geo (t) := ball_geometry (γ t) (r t) (hd t).1
  refine ⟨u,fun t => ?_,he.eventuallyEq_of_mem (by rw [← h₀]; exact
    (geo 0).1.mem_nhds (geo 0).2.2)⟩
  refine ⟨⟨B t,u t,(geo t).1,(geo t).2.1,(hd t).2⟩,?_⟩
  filter_upwards [ha t,γ.continuous.continuousAt.preimage_mem_nhds
    ((geo t).1.mem_nhds (geo t).2.2)] with s hs hs'
  exact ⟨hs',hs.eventuallyEq_of_mem (((geo s).1.inter (geo t).1).mem_nhds
    ⟨(geo s).2.2,hs'⟩)⟩

variable {γ δ : unitInterval → Space n} {u v : unitInterval → Space n → ℂ}

private lemma compatible {b c : Branch n} {t : unitInterval} (hb : represents γ u t b)
    (hc : represents γ u t c) {x : Space n} (hx : x ∈ b.V ∩ c.V) :
    b.g =ᶠ[𝓝 x] c.g := by
  obtain ⟨h₁,h₂⟩ := hb.self_of_nhds
  obtain ⟨h₃,h₄⟩ := hc.self_of_nhds
  exact compare_branches ⟨h₁,h₃⟩ hx (h₂.symm.trans h₄)

-- The same local charts cover a nearby path. Compare its continuation to
-- these charts by an open-and-closed argument along the second path.
private lemma follow (hδ : Continuous δ) (hv : tracks δ v)
    (cover : ∀ t, ∃ b, represents γ u t b ∧ δ t ∈ b.V)
    (h₀ : δ 0 = γ 0) (he : v 0 =ᶠ[𝓝 (γ 0)] u 0)
    {b : Branch n} (hb : represents γ u 1 b) (h₁ : δ 1 ∈ b.V) :
    v 1 =ᶠ[𝓝 (δ 1)] b.g := by
  let P (t) := ∀ c, represents γ u t c → δ t ∈ c.V → v t =ᶠ[𝓝 (δ t)] c.g
  have crit (t) (c d : Branch n) (hc : represents γ u t c) (hx : δ t ∈ c.V)
      (hd : represents δ v t d) : P t ↔ d.g =ᶠ[𝓝 (δ t)] c.g := by
    obtain ⟨hy,hy'⟩ := hd.self_of_nhds
    exact ⟨fun h => hy'.symm.trans (h c hc hx),fun h e he hz =>
      (hy'.trans h).trans (compatible hc he ⟨hx,hz⟩)⟩
  have near (t) : ∀ᶠ s in 𝓝 t, (P t ↔ P s) ∧ (P s ↔ P t) := by
    obtain ⟨c,hc,hx⟩ := cover t
    obtain ⟨d,hd⟩ := hv t
    filter_upwards [eventually_eventually_nhds.mpr hc,eventually_eventually_nhds.mpr hd,
      hδ.continuousAt.preimage_mem_nhds (c.ho.mem_nhds hx)] with s hc' hd' hx'
    have ht : δ t ∈ d.V ∩ c.V := ⟨hd.self_of_nhds.1,hx⟩
    have hs : δ s ∈ d.V ∩ c.V := ⟨hd'.self_of_nhds.1,hx'⟩
    have hh := (crit t c d hc hx hd).trans
      ((Iff.intro (compare_branches ht hs) (compare_branches hs ht)).trans
        (crit s c d hc' hx' hd').symm)
    exact ⟨hh,hh.symm⟩
  have h : P 0 ↔ P 1 := PreconnectedSpace.induction₂' (fun t s => P t ↔ P s)
    near ⟨fun _ _ _ h k => h.trans k⟩ 0 1
  have start : P 0 := by
    intro c hc _
    rw [h₀]
    exact he.trans hc.self_of_nhds.2
  exact h.mp start b hb h₁

private lemma track_tube {A : Type*} [TopologicalSpace A] {s : A}
    {H : A × unitInterval → Space n} (hH : Continuous H) (hu : tracks γ u)
    (he : ∀ t, H (s,t) = γ t) :
    ∀ᶠ a in 𝓝 s, ∀ t, ∃ b, represents γ u t b ∧ H (a,t) ∈ b.V := by
  suffices ∀ᶠ a in 𝓝 s, ∀ t ∈ (univ : Set unitInterval),
      ∃ b, represents γ u t b ∧ H (a,t) ∈ b.V from by simpa
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro t _
  obtain ⟨b,hb⟩ := hu t
  have hx : H (s,t) ∈ b.V := by rw [he]; exact hb.self_of_nhds.1
  filter_upwards [continuousAt_snd.preimage_mem_nhds (eventually_eventually_nhds.mpr hb),
    hH.continuousAt.preimage_mem_nhds (b.ho.mem_nhds hx)] with p hp hp'
  exact ⟨b,hp,hp'⟩

private def ambientPath {p x : U} (γ : Path p x) : C(unitInterval, Space n) :=
  ⟨fun t => (γ t).val,continuous_subtype_val.comp γ.continuous⟩

theorem exercise_1_2_17 (hu : Chapter00.p006_l08 U) [SimplyConnectedSpace U]
    (p : U) {r : ℝ} (hr : 0 < r) (hD : D = p014_l09 p.val r) (hs : D ⊆ U)
    (hf : definition_1_1_2 D f)
    (h : ∀ (x : U) (γ : Path p x), p027_l03 D f (ambientPath γ)) :
    ∃ F, definition_1_1_2 U F ∧ EqOn F f D ∧
      ∀ G, definition_1_1_2 U G → EqOn G f D → EqOn G F U := by
  classical
  obtain ⟨ho,hc,hp⟩ : IsOpen D ∧ Convex ℝ D ∧ p.val ∈ D := by
    rw [hD]; exact ball_geometry _ _ hr
  choose u hu' he using fun x γ => track_of_continuation (h x γ)
  have start (x : U) (γ : Path p x) : u x γ 0 =ᶠ[𝓝 p.val] f := by
    simpa [ambientPath] using he x γ
  have independent (x : U) (α β : Path p x) :
      u x α 1 =ᶠ[𝓝 x.val] u x β 1 := by
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic α β
    let L (q : unitInterval × unitInterval) := (H q).val
    have hl : Continuous L := continuous_subtype_val.comp H.continuous
    let P (s t : unitInterval) := u x (H.eval s) 1 =ᶠ[𝓝 x.val] u x (H.eval t) 1
    have near (s) : ∀ᶠ t in 𝓝 s, P s t ∧ P t s := by
      obtain ⟨b,hb⟩ := hu' x (H.eval s) 1
      have hx : x.val ∈ b.V ∧ u x (H.eval s) 1 =ᶠ[𝓝 x.val] b.g := by
        simpa [ambientPath] using hb.self_of_nhds
      filter_upwards [track_tube (s := s) hl (hu' x (H.eval s)) (fun _ => rfl)] with t ht
      have h' := follow (ambientPath (H.eval t)).continuous (hu' x (H.eval t)) ht
        (by simp [ambientPath]) (by simpa [ambientPath] using
          (start x (H.eval t)).trans (start x (H.eval s)).symm) hb
        (by simpa [ambientPath] using hx.1)
      have e : u x (H.eval t) 1 =ᶠ[𝓝 x.val] b.g := by simpa [ambientPath] using h'
      exact ⟨hx.2.trans e.symm,e.trans hx.2.symm⟩
    have eq := PreconnectedSpace.induction₂' P near ⟨fun _ _ _ h k => h.trans k⟩ 0 1
    simpa [P] using eq
  let path (x : U) := PathConnectedSpace.somePath p x
  let F (y : Space n) := if hy : y ∈ U then u ⟨y,hy⟩ (path ⟨y,hy⟩) 1 y else 0
  have endpoint (x : U) (γ : Path p x) : F x.val = u x γ 1 x.val := by
    simpa [F,x.property] using (independent x (path x) γ).self_of_nhds
  -- Moving the endpoint by w moves the point at time t by t • w. Compactness
  -- keeps the whole perturbed path inside U and the same continuation charts.
  have local_end (x : U) (γ : Path p x) : F =ᶠ[𝓝 x.val] u x γ 1 := by
    let L (q : Space n × unitInterval) := (γ q.2).val + (q.2.val : ℝ) • (q.1 - x.val)
    have hl : Continuous L := by unfold L; fun_prop
    have base (t) : L (x.val,t) = (γ t).val := by simp [L]
    have inside : ∀ᶠ y in 𝓝 x.val, ∀ t ∈ (univ : Set unitInterval), L (y,t) ∈ U := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t _
      exact hl.continuousAt.preimage_mem_nhds (hu.1.mem_nhds (by rw [base]; exact (γ t).property))
    obtain ⟨b,hb⟩ := hu' x γ 1
    have hx : x.val ∈ b.V ∧ u x γ 1 =ᶠ[𝓝 x.val] b.g := by
      simpa [ambientPath] using hb.self_of_nhds
    refine Filter.EventuallyEq.trans ?_ hx.2.symm
    filter_upwards [inside,track_tube hl (hu' x γ) base,b.ho.mem_nhds hx.1,
      hu.1.mem_nhds x.property] with y hy ht hy' hyU
    let z : U := ⟨y,hyU⟩
    let δ : Path p z := {
      toFun := fun t => ⟨L (y,t),hy t (mem_univ _)⟩
      continuous_toFun := (hl.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      source' := Subtype.ext (by simp [L])
      target' := Subtype.ext (by simp [L,z]) }
    have e := follow (ambientPath δ).continuous (hu' z δ) ht
      (by simp [ambientPath]) (by simpa [ambientPath] using
        (start z δ).trans (start x γ).symm) hb (by simpa [ambientPath,z] using hy')
    exact (endpoint z δ).trans (by simpa [ambientPath,z] using e.self_of_nhds)
  have hFu : definition_1_1_2 U F := by
    apply of_joint hu.1
    intro y hy
    let x : U := ⟨y,hy⟩
    obtain ⟨b,hb⟩ := hu' x (path x) 1
    have hx : y ∈ b.V ∧ u x (path x) 1 =ᶠ[𝓝 y] b.g := by
      simpa [ambientPath,x] using hb.self_of_nhds
    exact (((joint b.ho b.hg).differentiableAt (b.ho.mem_nhds hx.1)).congr_of_eventuallyEq
      ((local_end x (path x)).trans hx.2)).differentiableWithinAt
  have initial : F =ᶠ[𝓝 p.val] f := by
    let γ := Path.refl p
    let b : Branch n := ⟨D,f,ho,hc,hf⟩
    have hb (t) : represents (ambientPath γ) (fun _ => f) t b :=
      Eventually.of_forall (fun _ => ⟨hp,EventuallyEq.rfl⟩)
    exact (local_end p γ).trans (follow (ambientPath γ).continuous (hu' p γ)
      (fun t => ⟨b,hb t,hp⟩) rfl (start p γ) (hb 1) hp)
  exact ⟨F,hFu,p025_l23 ⟨ho,hc.isConnected ⟨_,hp⟩⟩
    (of_joint ho ((joint hu.1 hFu).mono hs)) hf hp initial,
    fun G hG hG' => p025_l23 hu hG hFu p.property
      ((hG'.eventuallyEq_of_mem (ho.mem_nhds hp)).trans initial.symm)⟩
abbrev MonodromyOnSimplyConnectedDomain := @exercise_1_2_17

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
