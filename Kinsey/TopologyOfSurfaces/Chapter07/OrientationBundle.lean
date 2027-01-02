import Kinsey.TopologyOfSurfaces.Chapter07.PatchSigns
import Kinsey.TopologyOfSurfaces.Chapter07.Involutions
import Mathlib.Topology.FiberBundle.Basic

/-! The two-fold cover whose points over `x` are the two orientations at `x`. The space need
only have embedded balls as arbitrarily small neighbourhoods, and `x` may lie on the rim. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07.Signs
open Chapter02 Chapter10 Chapter11 Chapter11.Counting Metric Set Function Filter
open scoped Topology
noncomputable section

variable {m : ℕ} {X : Type} [TopologicalSpace X]

/-- An embedded ball. -/
structure Chart (m : ℕ) (X : Type) [TopologicalSpace X] where
  map : Ball m → X
  cont : Continuous map
  inj : Injective map

abbrev Chart.carrier (c : Chart m X) : Set X := range c.map

/-- Every point has arbitrarily small neighbourhoods which are embedded balls. -/
def Fine (m : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ O ∈ 𝓝 x, ∃ c : Chart m X, c.carrier ∈ 𝓝 x ∧ c.carrier ⊆ O

open Classical in
/-- The sign by which two charts differ near `x`. -/
def shift (i j : Chart m X) (x : X) : ℤˣ :=
  if h : ∃ c : Chart m X, c.carrier ∈ 𝓝 x ∧ c.carrier ⊆ i.carrier ∩ j.carrier then
    side i.map h.choose.map * side j.map h.choose.map else 1

section
variable [T2Space X]

omit [T2Space X] in
lemma side_self (c : Chart m X) : side c.map c.map = 1 := by
  apply Units.ext
  refine (side_eq (h := c.map) c.inj continuous_id injective_id fun _ => rfl).trans ?_
  refine Eq.trans ?_ (turn_shift (m := m) 0 one_pos)
  simp

lemma side_mul {i c d : Chart m X} (h : c.carrier ⊆ i.carrier) (k : d.carrier ⊆ c.carrier) :
    side i.map c.map * side c.map d.map = side i.map d.map :=
  side_comp i.cont i.inj c.cont c.inj d.cont d.inj h k

lemma shift_eq (fine : Fine m X) {i j c : Chart m X} {x : X} (hc : c.carrier ∈ 𝓝 x)
    (sub : c.carrier ⊆ i.carrier ∩ j.carrier) :
    shift i j x = side i.map c.map * side j.map c.map := by
  have H : ∃ c : Chart m X, c.carrier ∈ 𝓝 x ∧ c.carrier ⊆ i.carrier ∩ j.carrier := ⟨c,hc,sub⟩
  have key (d : Chart m X) (hd : d.carrier ∈ 𝓝 x) (sd : d.carrier ⊆ i.carrier ∩ j.carrier)
      (e : Chart m X) (k : e.carrier ⊆ d.carrier) :
      side i.map d.map * side j.map d.map = side i.map e.map * side j.map e.map := by
    rw [← side_mul (sd.trans inter_subset_left) k,← side_mul (sd.trans inter_subset_right) k,
      mul_mul_mul_comm,Int.units_mul_self,mul_one]
  obtain ⟨e,-,se⟩ := fine x _ (inter_mem hc H.choose_spec.1)
  rw [shift,dif_pos H,key _ H.choose_spec.1 H.choose_spec.2 e (se.trans inter_subset_right),
    key c hc sub e (se.trans inter_subset_left)]

lemma shift_self (fine : Fine m X) {i : Chart m X} {x : X} (hi : i.carrier ∈ 𝓝 x) :
    shift i i x = 1 := by
  rw [shift_eq fine hi (subset_inter le_rfl le_rfl),Int.units_mul_self]

lemma shift_sub (fine : Fine m X) {i j : Chart m X} {x : X} (hj : j.carrier ∈ 𝓝 x)
    (sub : j.carrier ⊆ i.carrier) : shift i j x = side i.map j.map := by
  rw [shift_eq fine hj (subset_inter sub le_rfl),side_self,mul_one]

lemma shift_mul (fine : Fine m X) {i j k : Chart m X} {x : X} (hi : i.carrier ∈ 𝓝 x)
    (hj : j.carrier ∈ 𝓝 x) (hk : k.carrier ∈ 𝓝 x) :
    shift j k x * shift i j x = shift i k x := by
  obtain ⟨c,hc,sub⟩ := fine x _ (inter_mem (inter_mem hi hj) hk)
  have si := sub.trans (inter_subset_left.trans inter_subset_left)
  have sj := sub.trans (inter_subset_left.trans inter_subset_right)
  have sk := sub.trans inter_subset_right
  rw [shift_eq fine hc (subset_inter sj sk),shift_eq fine hc (subset_inter si sj),
    shift_eq fine hc (subset_inter si sk)]
  generalize side i.map c.map = a
  generalize side j.map c.map = b
  generalize side k.map c.map = d
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;> rfl

lemma shift_near (fine : Fine m X) {i j : Chart m X} {x : X} (hi : i.carrier ∈ 𝓝 x)
    (hj : j.carrier ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, shift i j y = shift i j x := by
  obtain ⟨c,hc,sub⟩ := fine x _ (inter_mem hi hj)
  filter_upwards [interior_mem_nhds.mpr hc] with y hy
  rw [shift_eq fine hc sub,shift_eq fine (mem_interior_iff_mem_nhds.mp hy) sub]

/-- The orientation bundle. -/
def sheets (fine : Fine m X) : FiberBundleCore (Chart m X) X ℤˣ where
  baseSet c := interior c.carrier
  isOpen_baseSet _ := isOpen_interior
  indexAt x := (fine x univ univ_mem).choose
  mem_baseSet_at x := mem_interior_iff_mem_nhds.mpr (fine x univ univ_mem).choose_spec.1
  coordChange i j x v := shift i j x * v
  coordChange_self i x hx v := by
    rw [shift_self fine (mem_interior_iff_mem_nhds.mp hx),one_mul]
  coordChange_comp i j k x hx v := by
    rw [← mul_assoc,shift_mul fine (mem_interior_iff_mem_nhds.mp hx.1.1)
      (mem_interior_iff_mem_nhds.mp hx.1.2) (mem_interior_iff_mem_nhds.mp hx.2)]
  continuousOn_coordChange i j := by
    intro z hz
    have hc : Continuous fun y : X × ℤˣ => shift i j z.1 * y.2 :=
      continuous_of_discreteTopology.comp continuous_snd
    refine ContinuousAt.continuousWithinAt (hc.continuousAt.congr ?_)
    filter_upwards [continuous_fst.continuousAt.eventually (shift_near fine
      (mem_interior_iff_mem_nhds.mp hz.1.1) (mem_interior_iff_mem_nhds.mp hz.1.2))] with y hy
    exact congrArg (· * y.2) hy.symm

/-- The space of local orientations. -/
abbrev Oriented (fine : Fine m X) : Type := (sheets fine).TotalSpace

variable {fine : Fine m X}

abbrev below : Oriented fine → X := (sheets fine).proj

/-- The sheet of a point, and the point of a sheet. -/
def sheet (e : Oriented fine) : ℤˣ := e.2
def point (x : X) (v : ℤˣ) : Oriented fine := ⟨x,v⟩

/-- The sign of a local orientation in a chart around its base point. -/
def sign (e : Oriented fine) (c : Chart m X) : ℤˣ :=
  shift ((sheets fine).indexAt e.1) c e.1 * sheet e

lemma index_near (x : X) : ((sheets fine).indexAt x).carrier ∈ 𝓝 x :=
  mem_interior_iff_mem_nhds.mp ((sheets fine).mem_baseSet_at x)

lemma sign_shift (e : Oriented fine) {c d : Chart m X} (hc : c.carrier ∈ 𝓝 (below e))
    (hd : d.carrier ∈ 𝓝 (below e)) : sign e d = shift c d (below e) * sign e c := by
  rw [sign,sign,← mul_assoc]
  exact congrArg (· * sheet e) (shift_mul fine (index_near _) hc hd).symm

lemma sign_near (e : Oriented fine) {c : Chart m X} (hc : c.carrier ∈ 𝓝 (below e)) :
    ∀ᶠ d in 𝓝 e, sign d c = sign e c := by
  let T := (sheets fine).localTriv c
  have he : e ∈ T.source := ((sheets fine).mem_localTriv_source c e).mpr
    (mem_interior_iff_mem_nhds.mpr hc)
  have h : ContinuousAt (fun d => (T d).2) e := continuousAt_snd.comp
    (T.continuousAt he)
  exact h.eventually ((isOpen_discrete ({(T e).2} : Set ℤˣ)).mem_nhds (mem_singleton _))

lemma cover (fine : Fine m X) : IsCoveringMap (below (fine := fine)) := by
  have ev (x) : IsEvenlyCovered (below (fine := fine)) x ℤˣ :=
    .of_trivialization ((sheets fine).mem_localTrivAt_baseSet x)
  exact fun b => (ev b).to_isEvenlyCovered_preimage

theorem cover_double (fine : Fine m X) : Double (below (fine := fine)) := by
  refine ⟨cover fine,fun x => ⟨point x 1,rfl⟩,fun x => ?_⟩
  have ev : IsEvenlyCovered (below (fine := fine)) x ℤˣ :=
    .of_trivialization ((sheets fine).mem_localTrivAt_baseSet x)
  rw [← Nat.card_congr ev.fiberHomeomorph.toEquiv,Nat.card_eq_fintype_card]
  rfl

instance : T2Space (Oriented fine) := ⟨fun a b ne => by
  by_cases h : below a = below b
  · exact (cover fine).isSeparatedMap a b h ne
  · obtain ⟨U,V,oU,oV,aU,bV,d⟩ := t2_separation h
    exact ⟨_,_,oU.preimage (cover fine).continuous,oV.preimage (cover fine).continuous,
      aU,bV,d.preimage _⟩⟩

/-- Changing both orientations. -/
def turnOver (e : Oriented fine) : Oriented fine := point e.1 (-sheet e)

lemma over_over (e : Oriented fine) : turnOver (turnOver e) = e := by
  change point e.1 (- -sheet e) = e
  rw [neg_neg]; rfl

lemma two_over {a b : Oriented fine} (h : below a = below b) : b = a ∨ b = turnOver a := by
  obtain ⟨x,v⟩ := a; obtain ⟨y,w⟩ := b
  obtain rfl : x = y := h
  have units (v w : ℤˣ) : w = v ∨ w = -v := by revert v w; decide
  exact (units v w).imp (congrArg (point x)) (congrArg (point x))

lemma over_ne (e : Oriented fine) : turnOver e ≠ e := by
  obtain ⟨x,v⟩ := e
  intro h
  have k : -(show ℤˣ from v) = (show ℤˣ from v) := eq_of_heq (Bundle.TotalSpace.mk.inj h).2
  have units (v : ℤˣ) : -v ≠ v := by revert v; decide
  exact units _ k

lemma over_cont : Continuous (turnOver (fine := fine)) := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  let c := (sheets fine).indexAt e.1
  let T := (sheets fine).localTriv c
  have hb : e.1 ∈ T.baseSet := (sheets fine).mem_baseSet_at e.1
  refine T.continuousAt_of_comp_left (f := turnOver) (x := e) (cover fine).continuous.continuousAt hb ?_
  refine ContinuousAt.prodMk (f := fun d => (T (turnOver d)).1) (g := fun d => (T (turnOver d)).2) ?_ ?_
  · exact (cover fine).continuous.continuousAt
  · have near := sign_near e (c := c) (index_near _)
    refine (continuousAt_const (y := -sign e c)).congr ?_
    filter_upwards [near] with d hd
    change _ = shift _ c d.1 * -sheet d
    rw [mul_neg,← hd]; rfl

end
end
end Kinsey.TopologyOfSurfaces.Chapter07.Signs
