import Kinsey.TopologyOfSurfaces.Chapter05.AngleTotals
import Kinsey.TopologyOfSurfaces.Chapter05.KleinTriangulations
import Kinsey.TopologyOfSurfaces.Chapter07.LiftedMesh

/-! The compact coverings of the torus with two handles. Counting triangles in a lifted
triangulation shows that a connected one with k sheets is the torus with k+1 handles, and every k
occurs: pull the k-th power map of the circle back along a function that winds once around a
handle. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter03 Chapter04 Chapter04.Words Chapter05 Function Set Topology
noncomputable section

private abbrev Sheet := Chapter01.Disc

/-- Two seven-vertex tori, each without the triangle 013, joined along its rim. -/
def doubleTorusTriples : Fin 26 → Corners 11 := ![
    (0,1,5),(0,1,9),(0,2,3),(0,2,6),(0,3,7),(0,4,5),(0,4,6),(0,7,10),(0,8,9),(0,8,10),(1,2,4),
    (1,2,6),(1,3,4),(1,3,8),(1,5,6),(1,7,8),(1,7,10),(1,9,10),(2,3,5),(2,4,5),(3,4,6),(3,5,6),
    (3,7,9),(3,8,10),(3,9,10),(7,8,9)]

private lemma double_closed : ClosedSurfaceIncidence fun i => corners (doubleTorusTriples i) := by
  refine closed_table _ ![0,0,2,2,5,0,3,4,8,1,7]
    ![
      [1,8,9,7,4,2,3,6,5],[1,17,16,15,13,12,10,11,14],[3,11,10,19,18],[4,22,24,23,13,12,20,21,18],
      [6,20,12,10,19],[5,19,18,21,14],[6,20,21,14,11],[7,16,15,25,22],[9,23,13,15,25],
      [8,25,22,24,17],[9,23,24,17,16]]
    ?_ ?_ ?_ ?_ <;> decide +kernel

private lemma double_directed : Directed doubleTorusTriples :=
  ⟨![1,-1,1,-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1],
    by decide +kernel,by decide +kernel⟩

/-- The list on eleven vertices is the torus with two handles. -/
theorem doubleTorus_named :
    Nonempty (MeshSpace (fun i => corners (doubleTorusTriples i)) ≃ₜ Pasted [HandleWord 2]) :=
  closed_named ⟨false,2,0,by simp⟩ rfl doubleTorusTriples 0 (by decide +kernel) double_closed
    (linked_mesh _ 0 ![0,0,3,6,7,0,5,9,1,8,19,14,20,23,0,25,17,1,19,5,6,14,25,9,17,8] 5
      (by decide +kernel) (by decide +kernel))
    ((by decide +kernel : (meshEuler fun i => corners (doubleTorusTriples i)) = -2).trans (by decide))
    ⟨fun _ => rfl,fun _ => double_directed⟩

/-! ### Pulling back a power map -/

lemma circle_exp_onto (z : Circle) : ∃ t : ℝ, Circle.exp t = z := ⟨_,Circle.exp_arg z⟩

/-- The power map of the circle is a covering. -/
lemma circle_power_cover {n : ℕ} (hn : 0 < n) : IsCoveringMap fun z : Circle => z^n := by
  refine isLocalHomeomorph_iff_isCoveringMap.mp ?_
  have e : IsLocalHomeomorph (Circle.exp : ℝ → Circle) := Circle.isCoveringMap_exp.isLocalHomeomorph
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have both : IsLocalHomeomorph ((fun z : Circle => z^n) ∘ (Circle.exp : ℝ → Circle)) := by
    have h : (fun z : Circle => z^n) ∘ (Circle.exp : ℝ → Circle) =
        (Circle.exp : ℝ → Circle) ∘ (Homeomorph.mulLeft₀ (n : ℝ) n0) := by
      funext x
      change Circle.exp x ^ n = Circle.exp (n * x)
      rw [← Circle.exp_nsmul,nsmul_eq_mul]
    rw [h]
    exact e.comp (Homeomorph.isLocalHomeomorph _)
  refine isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr ?_
  rw [← (show Surjective (Circle.exp : ℝ → Circle) from circle_exp_onto).range_eq,← image_univ]
  exact both.isLocalHomeomorphOn.of_comp_right e.isLocalHomeomorphOn

variable {Y : Type} [TopologicalSpace Y]

/-- The pairs of a point of `Y` and an n-th root of its value. -/
def Powers (f : C(Y,Circle)) (n : ℕ) : Type := {w : Y × Circle // f w.1 = w.2^n}

instance (f : C(Y,Circle)) (n : ℕ) : TopologicalSpace (Powers f n) :=
  inferInstanceAs (TopologicalSpace {w : Y × Circle // f w.1 = w.2^n})

instance (f : C(Y,Circle)) (n : ℕ) [T2Space Y] : T2Space (Powers f n) :=
  inferInstanceAs (T2Space {w : Y × Circle // f w.1 = w.2^n})

instance (f : C(Y,Circle)) (n : ℕ) [CompactSpace Y] : CompactSpace (Powers f n) := by
  have : IsClosed {w : Y × Circle | f w.1 = w.2^n} := isClosed_eq (by fun_prop) (by fun_prop)
  exact isCompact_iff_compactSpace.mp this.isCompact

def rootBase (f : C(Y,Circle)) (n : ℕ) (w : Powers f n) : Y := w.val.1

lemma powers_cover (f : C(Y,Circle)) {n : ℕ} (hn : 0 < n) : IsCoveringMap (rootBase f n) := by
  intro y
  obtain ⟨d,U,hy,ho,-,H,hH⟩ := circle_power_cover hn (f y)
  have cb : Continuous (rootBase f n) := continuous_fst.comp continuous_subtype_val
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := ↥((fun z : Circle => z^n) ⁻¹' {f y})) ⟨d,f ⁻¹' U,hy,ho.preimage f.continuous,
      (ho.preimage f.continuous).preimage cb,?_,?_⟩
  · refine
      { toFun := fun w => (⟨w.val.val.1,w.property⟩,(H ⟨w.val.val.2,by
          change w.val.val.2^n ∈ U
          rw [← w.val.property]; exact w.property⟩).2)
        invFun := fun v => ⟨⟨(v.1.val,(H.symm (⟨f v.1.val,v.1.property⟩,v.2)).val),by
          have := hH (H.symm (⟨f v.1.val,v.1.property⟩,v.2))
          rw [H.apply_symm_apply] at this
          exact this⟩,v.1.property⟩
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }
    · rintro ⟨⟨⟨a,z⟩,h⟩,ha⟩
      have hz : z^n ∈ U := by rw [← (h : f a = z^n)]; exact ha
      have key : H.symm (⟨f a,ha⟩,(H ⟨z,hz⟩).2) = ⟨z,hz⟩ := by
        rw [H.symm_apply_eq]
        exact Prod.ext (Subtype.ext ((h : f a = z^n).trans (hH ⟨z,hz⟩).symm)) rfl
      refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
      exact congrArg Subtype.val key
    · rintro ⟨⟨a,ha⟩,i⟩
      refine Prod.ext rfl ?_
      change (H ⟨(H.symm (⟨f a,ha⟩,i)).val,_⟩).2 = i
      rw [Subtype.coe_eta,H.apply_symm_apply]
    · fun_prop
    · fun_prop
  · intro w; rfl

/-- Each point has n roots above it. -/
lemma powers_count (f : C(Y,Circle)) {n : ℕ} (hn : 0 < n) (y : Y) :
    Nonempty (↥(rootBase f n ⁻¹' {y}) ≃ Fin n) := by
  obtain ⟨t,ht⟩ := circle_exp_onto (f y)
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have pi0 : (2*Real.pi) ≠ 0 := by positivity
  have pow (s : ℝ) : Circle.exp s ^ n = Circle.exp (n*s) := by rw [← Circle.exp_nsmul,nsmul_eq_mul]
  let g : Fin n → ↥(rootBase f n ⁻¹' {y}) := fun k =>
    ⟨⟨(y,Circle.exp ((t+k*(2*Real.pi))/n)),by
      change f y = _ ^ n
      rw [pow,mul_div_cancel₀ _ n0,← ht]
      exact (Circle.exp_eq_exp.mpr ⟨k,by push_cast; ring⟩).symm⟩,rfl⟩
  refine ⟨(Equiv.ofBijective g ⟨fun a b h => ?_,fun w => ?_⟩).symm⟩
  · have h1 : Circle.exp ((t+a*(2*Real.pi))/n) = Circle.exp ((t+b*(2*Real.pi))/n) :=
      congrArg (fun w => w.val.val.2) h
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h1
    field_simp at hm
    have hm' : ((a.val : ℤ) : ℝ) = ((b.val + n*m : ℤ) : ℝ) := by
      push_cast
      have : (2*Real.pi)*(a.val - (b.val + n*m) : ℝ) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left pi0
      linarith
    have e : (a.val : ℤ) = b.val + n*m := by exact_mod_cast hm'
    refine Fin.ext ?_
    have := congrArg (· % (n:ℤ)) e
    simp only [Int.add_mul_emod_self_left] at this
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · obtain ⟨⟨⟨a,z⟩,h⟩,rfl⟩ := w
    obtain ⟨s,rfl⟩ := circle_exp_onto z
    have h1 : Circle.exp (n*s) = Circle.exp t := by rw [← pow]; exact h.symm.trans ht.symm
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h1
    have hz : (0:ℤ) < n := by exact_mod_cast hn
    refine ⟨⟨(m % n).toNat,by have := Int.emod_lt_of_pos m hz; have := Int.emod_nonneg m hz.ne'; omega⟩,?_⟩
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change Circle.exp _ = Circle.exp s
    have c : (((m % n).toNat : ℕ) : ℝ) = ((m % n : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg m hz.ne')
    have dm : (m:ℝ) = n * ((m / n : ℤ) : ℝ) + ((m % n : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod m n).symm
    refine Circle.exp_eq_exp.mpr ⟨-(m/n),?_⟩
    change (t + (((m % n).toNat : ℕ) : ℝ)*(2*Real.pi))/n = _
    rw [c,div_eq_iff n0]
    push_cast
    have : (n:ℝ)*s = t + m*(2*Real.pi) := hm
    rw [dm] at this
    linarith

/-- On a surface with a handle there is a circle-valued function whose logarithm grows by one turn
around the handle; the roots of its values then form a connected space. -/
lemma handle_powers {g n : ℕ} (hg : 0 < g) (hn : 0 < n) :
    ∃ f : C(Pasted [HandleWord g],Circle), ConnectedSpace (Powers f n) := by
  obtain ⟨H,hH⟩ := handle_jumps hg (fun c => if c = 0 then 1 else 0)
  have S := handle_seams g
  have len := handle_length g
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let h : C(Sheet,Circle) := ⟨fun z => Circle.exp (2*Real.pi*H z),by fun_prop⟩
  obtain ⟨f,hf⟩ := S.descend h fun c hc t => by
    change Circle.exp _ = Circle.exp _
    rw [len]
    have e := hH c hc t
    change H (Words.side (4*g) (4*(c/2)+c%2+2) (toward false t)) = _ at e
    rw [e]
    refine Circle.exp_eq_exp.mpr ⟨if c = 0 then 1 else 0,?_⟩
    ring
  refine ⟨f,?_⟩
  have pow (s : ℝ) : Circle.exp s ^ n = Circle.exp (n*s) := by rw [← Circle.exp_nsmul,nsmul_eq_mul]
  have ok (k : ℤ) (z : Sheet) : f (Words.tile [HandleWord g] 0 z) =
      Circle.exp ((2*Real.pi*H z + k*(2*Real.pi))/n) ^ n := by
    rw [pow,mul_div_cancel₀ _ n0,hf]
    exact (Circle.exp_eq_exp.mpr ⟨k,rfl⟩).symm
  let s (k : ℤ) (z : Sheet) : Powers f n := ⟨(Words.tile [HandleWord g] 0 z,_),ok k z⟩
  have cs (k) : Continuous (s k) := by
    refine Continuous.subtype_mk (Continuous.prodMk (ContinuousMap.continuous _) ?_) _
    fun_prop
  haveI : ConnectedSpace Sheet := Subtype.connectedSpace
    ((convex_closedBall (0:ℂ) 1).isConnected ⟨0,by simp⟩)
  have meet (k : ℤ) : (range (s k) ∩ range (s (Order.succ k))).Nonempty := by
    -- the first seam joins the two ends of the second side
    let u := Words.side (4*g) 0 1
    let v := Words.side (4*g) 2 0
    have e := hH 0 (by omega) 1
    have e' : H v = H u + 1 := by
      have : unitInterval.symm 1 = 0 := unitInterval.symm_one
      rw [this] at e
      simpa using e
    have same : Words.tile [HandleWord g] 0 u = Words.tile [HandleWord g] 0 v := by
      have h0 := S.meet (c := 0) (by omega) 1
      rw [len] at h0
      have : toward false (1 : unitInterval) = 0 := unitInterval.symm_one
      rw [this] at h0
      exact h0
    refine ⟨s k v,⟨v,rfl⟩,⟨u,?_⟩⟩
    refine Subtype.ext (Prod.ext same ?_)
    change Circle.exp _ = Circle.exp _
    congr 1
    rw [e']
    have : ((Order.succ k : ℤ) : ℝ) = k+1 := by
      rw [Int.succ_eq_succ]; push_cast [Int.succ]; rfl
    rw [this]; ring
  have all : (⋃ k, range (s k)) = univ := by
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨⟨y,z⟩,h⟩ := w
    obtain ⟨d,rfl⟩ := tile_onto (HandleWord g) y
    obtain ⟨t,rfl⟩ := circle_exp_onto z
    have h1 : Circle.exp (n*t) = Circle.exp (2*Real.pi*H d) := by
      rw [← pow]; exact (h.symm.trans (hf d))
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h1
    refine mem_iUnion.mpr ⟨m,d,Subtype.ext (Prod.ext rfl ?_)⟩
    change Circle.exp _ = Circle.exp t
    congr 1
    rw [div_eq_iff n0,← hm]; ring
  rw [connectedSpace_iff_univ,← all]
  exact IsConnected.iUnion_of_chain (fun k => isConnected_range (cs k)) meet

/-! ### The list of covering spaces -/

private abbrev Two := Pasted [HandleWord 2]

private lemma two_surface : Surface Two := (handles 1).1
private instance : T2Space Two := two_surface.1
private instance : ConnectedSpace Two := one_connected _

private lemma open_surface {X : Type} [TopologicalSpace X] (h : Surface X) {O : Set X}
    (hO : IsOpen O) : Surface O := by
  haveI := h.1
  exact ⟨inferInstance,fun x => round_pull hO subset_rfl x x.2 (h.2 x.val)⟩

/-- A connected compact covering of the two-handled torus with k sheets is the torus with k+1
handles. -/
lemma connected_genus {X : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    {p : X → Two} (cov : IsCoveringMap p) {k : ℕ} (num : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin k)) :
    Nonempty (X ≃ₜ Pasted [HandleWord (k+1)]) := by
  obtain ⟨e⟩ := doubleTorus_named
  obtain ⟨b,hb,flat,chi,⟨f⟩⟩ := orientable_cover cov num (triangulateMesh double_closed e) double_closed
    (a := ⟨false,2,0,by simp⟩) rfl rfl (Homeomorph.refl _)
  have g : b.genus = k+1 := by
    simp only [Normal.chi,hb,flat] at chi
    push_cast at chi
    simp at chi
    omega
  have w : b.word = HandleWord (k+1) := by simp [Normal.word,flat,g]
  rw [w] at f
  exact ⟨f⟩

/-- Exercise 7.11(3): by which spaces can the two-handled torus be covered? Each component of a
compact covering is a torus with k+1 handles, where k > 0 is its number of sheets; and for every
k > 0 the torus with k+1 handles is such a covering with k sheets. -/
theorem exercise_7_11_3 :
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (p : X → Pasted [HandleWord 2]),
      definition_7_15 2 p → ∀ x, ∃ k, 0 < k ∧
        (∀ y, Nat.card {z : connectedComponent x // p z.val = y} = k) ∧
        Nonempty (connectedComponent x ≃ₜ Pasted [HandleWord (k+1)])) ∧
    ∀ k, 0 < k → ∃ p : Pasted [HandleWord (k+1)] → Pasted [HandleWord 2],
      definition_7_15 2 p ∧ ∀ y, Nat.card {z // p z = y} = k := by
  constructor
  · intro X _ _ p h x
    have cov := p168_l16_charts h
    haveI : T2Space X := h.1.1
    have op : IsOpen (connectedComponent x) :=
      Angles.component_open (fun z => .inl (h.1.2 z)) x
    let q : connectedComponent x → Two := fun z => p z.val
    haveI : CompactSpace (connectedComponent x) :=
      isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
    haveI : ConnectedSpace (connectedComponent x) := Subtype.connectedSpace isConnected_connectedComponent
    have cq : IsCoveringMap q := isLocalHomeomorph_iff_isCoveringMap.mp
      (cov.isLocalHomeomorph.comp op.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    have hq := covering_manifold (p := q) (open_surface h.1 op) two_surface cq
    obtain ⟨sur,-⟩ := p168_l24_nonempty hq
    have fin (y) : Finite ↥(q ⁻¹' {y}) := by
      haveI := (cq y).1
      haveI : CompactSpace ↥(q ⁻¹' {y}) := isCompact_iff_compactSpace.mp
        ((isClosed_singleton.preimage cq.continuous).isCompact)
      exact finite_of_compact_of_discrete
    let y₀ := q ⟨x,mem_connectedComponent⟩
    have same (y) : Nat.card ↥(q ⁻¹' {y}) = Nat.card ↥(q ⁻¹' {y₀}) := by
      obtain ⟨e⟩ := p169_l02 cq y y₀
      exact Nat.card_congr e
    refine ⟨Nat.card ↥(q ⁻¹' {y₀}),?_,same,?_⟩
    · haveI := fin y₀
      haveI : Nonempty ↥(q ⁻¹' {y₀}) := ⟨⟨⟨x,mem_connectedComponent⟩,rfl⟩⟩
      exact Nat.card_pos
    · refine connected_genus cq fun y => ?_
      haveI := fin y
      exact ⟨Finite.equivFinOfCardEq (same y)⟩
  · intro k hk
    obtain ⟨f,hf⟩ := handle_powers (g := 2) (by norm_num) hk
    have cov := powers_cover f hk
    have num := powers_count f hk
    obtain ⟨e⟩ := connected_genus cov num
    have hp : IsCoveringMap (rootBase f k ∘ e.symm) := cov.comp_homeomorph e.symm
    refine ⟨rootBase f k ∘ e.symm,covering_manifold (handles k).1 two_surface hp,fun y => ?_⟩
    obtain ⟨i⟩ := num y
    have j : {z // (rootBase f k ∘ e.symm) z = y} ≃ ↥(rootBase f k ⁻¹' {y}) :=
      e.symm.toEquiv.subtypeEquiv fun z => Iff.rfl
    rw [Nat.card_congr (j.trans i),Nat.card_eq_fintype_card,Fintype.card_fin]
abbrev SpacesCoveringTwoHandles := @exercise_7_11_3

end
end Kinsey.TopologyOfSurfaces.Chapter07
