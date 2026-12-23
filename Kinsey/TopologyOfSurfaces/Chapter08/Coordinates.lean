import Kinsey.TopologyOfSurfaces.Chapter08.Stars
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Normed.Module.Convex

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter07 Set
open scoped Classical
noncomputable section

/-- Finite geometric complex in barycentric coordinates on its realization.
`fill` is the closed-simplex chart, not a subdivision hypothesis. -/
structure Frame (X : Type) [TopologicalSpace X] where
  V : Type
  [fin : Fintype V]
  w : X → V → ℝ
  cont : ∀ v, Continuous fun x => w x v
  inj : Function.Injective w
  nn : ∀ x v, 0 ≤ w x v
  total : ∀ x, ∑ v, w x v = 1
  used : ∀ v, ∃ x, 0 < w x v
  fill : ∀ x (a : V → ℝ), (∀ v, 0 ≤ a v) → (∑ v, a v) = 1 →
    (∀ v, 0 < a v → 0 < w x v) → ∃ y, w y = a

attribute [instance] Frame.fin

variable {X : Type} [TopologicalSpace X] (K : Frame X)

namespace Frame

def active (x : X) : Finset K.V := Finset.univ.filter fun v => 0 < K.w x v

@[simp] lemma mem_active (x : X) (v : K.V) : v ∈ K.active x ↔ 0 < K.w x v := by
  simp [active]

lemma live (x : X) : (K.active x).Nonempty := by
  by_contra h
  have z : ∑ v, K.w x v = 0 := Finset.sum_eq_zero fun v _ =>
    (le_of_not_gt (fun hv => h ⟨v,(K.mem_active _ _).mpr hv⟩)).antisymm (K.nn x v)
  exact one_ne_zero ((K.total x).symm.trans z)

lemma mass {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) (r : ℝ) :
    (∑ v, if v ∈ s then r else 0) = s.card * r := by
  rw [← Finset.sum_filter,show Finset.univ.filter (fun v => v ∈ s) = s by ext; simp]
  simp

lemma realize (x : X) (s : Finset K.V) (hs : s ⊆ K.active x) (hn : s.Nonempty) :
    ∃ y, K.active y = s := by
  have h : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  obtain ⟨y,hy⟩ := K.fill x (fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0)
    (fun v => by split <;> positivity) (by rw [mass,mul_inv_cancel₀ h.ne'])
    (fun v hv => (K.mem_active _ _).mp (hs (by by_contra he; simp [he] at hv)))
  refine ⟨y,?_⟩
  ext v
  simp only [mem_active,hy]
  by_cases inFace : v ∈ s
  · rw [if_pos inFace]
    exact iff_of_true (inv_pos.mpr h) inFace
  · simp [inFace]

lemma singleton (v : K.V) : ∃ x, K.active x = {v} := by
  obtain ⟨x,hx⟩ := K.used v
  exact K.realize x _ (Finset.singleton_subset_iff.mpr ((K.mem_active x v).mpr hx))
    (Finset.singleton_nonempty _)

lemma delta {x : X} {v : K.V} (h : K.active x = {v}) (u : K.V) :
    K.w x u = if u = v then 1 else 0 := by
  have off (i) (hi : i ≠ v) : K.w x i = 0 := by
    refine le_antisymm (le_of_not_gt fun he => ?_) (K.nn _ _)
    exact hi (Finset.mem_singleton.mp (h ▸ (K.mem_active x i).mpr he))
  split
  · subst u
    exact (Finset.sum_eq_single_of_mem v (Finset.mem_univ v)
      (fun i _ hi => off i hi)).symm.trans (K.total x)
  · exact off _ ‹_›

def support : Supports K.V X where
  face x := ↑(K.active x)
  finite _ := Finset.finite_toSet _
  inhabited := K.live
  lower := by
    intro x s hs hn
    obtain ⟨y,hy⟩ := K.realize x s.toFinset (by simpa using hs) (by simpa using hn)
    exact ⟨y,by simp [hy]⟩
  vertex v := (K.singleton v).choose
  point v := by simp [(K.singleton v).choose_spec]
  unique := by
    intro x v hx
    have h : K.active x = {v} := Finset.coe_injective (by simpa using hx)
    exact K.inj (funext fun u => (K.delta h u).trans (K.delta (K.singleton v).choose_spec u).symm)

lemma star_open (v : K.V) : IsOpen (Star K.support v) := by
  change IsOpen {x | v ∈ K.active x}
  simp only [mem_active]
  exact isOpen_lt continuous_const (K.cont v)

abbrev Tile := {s : Finset K.V // ∃ x, K.active x = s}

variable {K}

lemma tile_live (s : K.Tile) : s.val.Nonempty := by
  obtain ⟨x,e⟩ := s.property
  exact e ▸ K.live x

lemma size_pos (s : K.Tile) : 0 < (s.val.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr (tile_live s)

def floorIn (s : K.Tile) (x : X) : ℝ := s.val.inf' (tile_live s) (K.w x)
def ceilOut (s : K.Tile) (x : X) : ℝ :=
  Finset.univ.sup' ((tile_live s).mono (Finset.subset_univ _))
    (fun i => if i ∈ s.val then 0 else K.w x i)
def gap (s : K.Tile) (x : X) := max (floorIn s x - ceilOut s x) 0

lemma gap_cont (s : K.Tile) : Continuous (gap s) := by
  have a : Continuous (floorIn s) :=
    Continuous.finset_inf'_apply (f := fun i x => K.w x i) _ (fun i _ => K.cont i)
  have b : Continuous (ceilOut s) :=
    Continuous.finset_sup'_apply (f := fun i x => if i ∈ s.val then 0 else K.w x i) _
      (fun i _ => by
        by_cases inFace : i ∈ s.val
        · simp only [if_pos inFace]
          exact continuous_const
        · simp only [if_neg inFace]
          exact K.cont i)
  exact (a.sub b).max continuous_const

lemma gap_nn (s : K.Tile) (x : X) : 0 ≤ gap s x := le_max_right _ _
lemma gap_pos (s : K.Tile) (x : X) : 0 < gap s x ↔ ceilOut s x < floorIn s x := by
  simp [gap,sub_pos]
lemma inside {s : K.Tile} {v : K.V} (hv : v ∈ s.val) (x : X) :
    floorIn s x ≤ K.w x v := Finset.inf'_le _ hv
lemma outside (s : K.Tile) (v : K.V) (x : X) :
    (if v ∈ s.val then 0 else K.w x v) ≤ ceilOut s x :=
  Finset.le_sup' (fun i => if i ∈ s.val then 0 else K.w x i) (Finset.mem_univ v)
lemma outer_nn (s : K.Tile) (x : X) : 0 ≤ ceilOut s x := by
  obtain ⟨v,hv⟩ := tile_live s
  simpa [hv] using outside s v x
lemma above {s : K.Tile} {x : X} (hs : 0 < gap s x) {v : K.V} (hv : v ∈ s.val) :
    ceilOut s x < K.w x v := ((gap_pos s x).mp hs).trans_le (inside hv x)
lemma takeHigh {s : K.Tile} {x : X} {v : K.V} (h : ceilOut s x < K.w x v) : v ∈ s.val := by
  by_contra hv
  exact h.not_ge (by simpa [hv] using outside s v x)

lemma nested {s t : K.Tile} {x : X} (hs : 0 < gap s x) (ht : 0 < gap t x) :
    s.val ⊆ t.val ∨ t.val ⊆ s.val := by
  rcases le_total (ceilOut s x) (ceilOut t x) with e|e
  · exact .inr fun _ hv => takeHigh (e.trans_lt (above ht hv))
  · exact .inl fun _ hv => takeHigh (e.trans_lt (above hs hv))

lemma included {s : K.Tile} {x : X} (h : 0 < gap s x) : s.val ⊆ K.active x :=
  fun v hv => (K.mem_active x v).mpr ((outer_nn s x).trans_lt (above h hv))

lemma reaches {x : X} {v : K.V} (hv : 0 < K.w x v) :
    ∃ s : K.Tile, (∀ i, i ∈ s.val ↔ K.w x v ≤ K.w x i) ∧
      floorIn s x = K.w x v ∧ ceilOut s x < K.w x v := by
  let a := Finset.univ.filter (fun i => K.w x v ≤ K.w x i)
  have ha (i) : i ∈ a ↔ K.w x v ≤ K.w x i := by simp [a]
  have sub : a ⊆ K.active x := fun i hi =>
    (K.mem_active x i).mpr (hv.trans_le ((ha i).mp hi))
  let s : K.Tile := ⟨a,K.realize x a sub ⟨v,(ha v).mpr le_rfl⟩⟩
  refine ⟨s,ha,le_antisymm (inside (s := s) ((ha v).mpr le_rfl) x)
    (Finset.le_inf' _ _ (fun i hi => (ha i).mp hi)),?_⟩
  unfold ceilOut
  apply (Finset.sup'_lt_iff _).mpr
  intro i _
  split
  · exact hv
  · exact lt_of_not_ge (fun e => ‹i ∉ s.val› ((ha i).mpr e))

def layer (s : K.Tile) (x : X) (i : K.V) := if i ∈ s.val then gap s x else 0

/-- Positive layers form a telescope: the next lower coordinate is
the maximum outside the current upper cut. -/
lemma telescope (x : X) (v : K.V) : ∑ s : K.Tile, layer s x v = K.w x v := by
  let rank := fun i => (Finset.univ.filter fun j => K.w x j < K.w x i).card
  suffices ∀ n i, rank i = n → ∑ s : K.Tile, layer s x i = K.w x i from this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    by_cases hp : 0 < K.w x i
    case neg =>
      rw [le_antisymm (le_of_not_gt hp) (K.nn x i)]
      apply Finset.sum_eq_zero
      intro t _
      unfold layer
      split
      · exact le_antisymm (le_of_not_gt fun h => hp ((outer_nn t x).trans_lt
          (above h ‹i ∈ t.val›))) (gap_nn _ _)
      · rfl
    obtain ⟨s,hs,hf,hc⟩ := reaches hp
    have main : layer s x i = K.w x i - ceilOut s x := by
      simp [layer,(hs i).mpr le_rfl,gap,hf,max_eq_left (sub_nonneg.mpr hc.le)]
    have remainder (t : K.Tile) (ht : t ≠ s) (h : 0 < gap t x) (hit : i ∈ t.val) :
        ceilOut t x < ceilOut s x := by
      by_contra! he
      apply ht
      apply Subtype.ext
      ext j
      rw [hs]
      refine ⟨fun hj => ?_,fun e => takeHigh ((above h hit).trans_le e)⟩
      exact (hs j).mp (takeHigh (he.trans_lt (above h hj)))
    by_cases hz : ceilOut s x = 0
    · rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _) _,main,hz,sub_zero]
      intro t _ ht
      unfold layer
      split
      · exact le_antisymm (le_of_not_gt fun h =>
          ((outer_nn t x).trans_lt (remainder t ht h ‹i ∈ t.val›)).ne hz.symm) (gap_nn t x)
      · rfl
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup'
      ((tile_live s).mono (Finset.subset_univ _))
      (fun u => if u ∈ s.val then 0 else K.w x u)
    change ceilOut s x = _ at hj
    split at hj
    · exact (hz hj).elim
    have hji : K.w x j < K.w x i := hj ▸ hc
    have lt : rank j < n := by
      rw [← hi]
      apply Finset.card_lt_card
      refine ⟨Finset.monotone_filter_right _ (fun k _ h => h.trans hji),?_⟩
      intro bad
      have := bad (show j ∈ Finset.univ.filter (fun k => K.w x k < K.w x i) by simp [hji])
      simp at this
    have off (t : K.Tile) (_ : t ∈ Finset.univ) (ht : t ≠ s) :
        layer t x i - layer t x j = 0 := by
      by_cases h : 0 < gap t x
      · have e : i ∈ t.val ↔ j ∈ t.val :=
          ⟨fun hv => takeHigh ((remainder t ht h hv).trans_eq hj),
            fun hv => takeHigh ((above h hv).trans hji)⟩
        simp [layer,e]
      · simp [layer,le_antisymm (le_of_not_gt h) (gap_nn t x)]
    have e := Finset.sum_eq_single_of_mem (f := fun t => layer t x i - layer t x j)
      s (Finset.mem_univ _) off
    rw [Finset.sum_sub_distrib,ih _ lt j rfl,main,
      show layer s x j = 0 by simp [layer,‹j ∉ s.val›]] at e
    linarith

end Frame
end
end Kinsey.TopologyOfSurfaces.Chapter08
