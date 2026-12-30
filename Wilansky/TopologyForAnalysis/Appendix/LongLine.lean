import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Wilansky.TopologyForAnalysis.Chapter14.OrdinalIntervals
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sum.Order
import Mathlib.Order.Completion
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter07 Chapter14
open OrderDual (toDual ofDual)
open scoped Cardinal

local notation "W" => CountableOrdinals
-- Complete the rational blocks on both sides together: the cut at the
-- join gives one origin, and the two end cuts are not points of the line.
abbrev LongBlocks := (W ×ₗ ℚ)ᵒᵈ ⊕ₗ (W ×ₗ ℚ)
abbrev LongCompletion := DedekindCut LongBlocks
scoped instance : TopologicalSpace LongCompletion := Preorder.topology _
scoped instance : OrderTopology LongCompletion := ⟨rfl⟩
abbrev LongLine := ↥(Ioo (⊥ : LongCompletion) ⊤)

private def west (a : W) : LongBlocks := Sum.inlₗ (toDual (toLex (a,0)))
private def east (a : W) : LongBlocks := Sum.inrₗ (toLex (a,0))

private theorem wider {a b : W} (h : a ≤ b) : west b ≤ west a ∧ east a ≤ east b := by
  have compare : toLex (a,(0 : ℚ)) ≤ toLex (b,0) :=
    Prod.Lex.le_iff.mpr (h.lt_or_eq.imp_right fun same => ⟨same,le_rfl⟩)
  exact ⟨Sum.Lex.inl_le_inl_iff.mpr compare,Sum.Lex.inr_le_inr_iff.mpr compare⟩

private theorem surround : ∀ t : LongBlocks, ∃ a, west a < t ∧ t < east a := by
  rw [Lex.forall,Sum.forall]
  constructor
  · intro t
    refine ⟨nextOrdinal (ofLex (ofDual t)).1,Sum.Lex.inl_lt_inl_iff.mpr ?_,
      Sum.Lex.inl_lt_inr _ _⟩
    exact Prod.Lex.lt_iff.mpr (Or.inl (belowNext (ofLex (ofDual t)).1))
  · intro t
    exact ⟨nextOrdinal (ofLex t).1,Sum.Lex.inl_lt_inr _ _,
      Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.lt_iff.mpr (Or.inl (belowNext (ofLex t).1)))⟩

private def pointOfBlock (t : LongBlocks) : LongLine :=
  ⟨DedekindCut.principal t,by
    obtain ⟨a,lo,hi⟩ := surround t
    exact ⟨bot_le.trans_lt (DedekindCut.principal_lt_principal.mpr lo),
      (DedekindCut.principal_lt_principal.mpr hi).trans_le le_top⟩⟩

private theorem boundedCut (x : LongLine) :
    ∃ a, pointOfBlock (west a) < x ∧ x < pointOfBlock (east a) := by
  obtain ⟨s,_,below⟩ := DedekindCut.lt_iff_exists.mp x.property.1
  obtain ⟨t,above,_⟩ := DedekindCut.lt_iff_exists'.mp x.property.2
  obtain ⟨a,lo,_⟩ := surround s
  obtain ⟨b,_,hi⟩ := surround t
  refine ⟨max a b,?_,?_⟩
  · change DedekindCut.principal (west (max a b)) < x.val
    exact (DedekindCut.principal_lt_principal.mpr
      ((wider (le_max_left a b)).1.trans_lt lo)).trans_le below
  · change x.val < DedekindCut.principal (east (max a b))
    exact above.trans_lt (DedekindCut.principal_lt_principal.mpr
      (hi.trans_le (wider (le_max_right a b)).2))

private theorem boundedSequence (s : ℕ → LongLine) :
    ∃ a, ∀ n, s n ∈ Icc (pointOfBlock (west a)) (pointOfBlock (east a)) := by
  choose index bounds using fun n => boundedCut (s n)
  obtain ⟨a,upper,_⟩ := lemma_14_5_1 index
  refine ⟨a,fun n => ?_⟩
  obtain ⟨lo,hi⟩ := wider (upper (mem_range_self n))
  have left : pointOfBlock (west a) ≤ pointOfBlock (west (index n)) :=
    DedekindCut.principal_le_principal.mpr lo
  have right : pointOfBlock (east (index n)) ≤ pointOfBlock (east a) :=
    DedekindCut.principal_le_principal.mpr hi
  exact ⟨left.trans (bounds n).1.le,(bounds n).2.le.trans right⟩

private theorem distinctEnds : (⊥ : LongCompletion) < ⊤ :=
  (pointOfBlock (east ordinalZero)).property.1.trans (pointOfBlock (east ordinalZero)).property.2

theorem p355_l121 : ¬ CompactSpace LongLine := by
  intro compact
  obtain ⟨x,_,greatest⟩ := (isCompact_univ (X := LongLine)).exists_isGreatest
    ⟨pointOfBlock (east ordinalZero),trivial⟩
  obtain ⟨a,_,larger⟩ := boundedCut x
  exact larger.not_ge (greatest (mem_univ (pointOfBlock (east a))))
abbrev LongLineNotCompact := p355_l121

theorem p359_l105 : CountablyCompactSpace LongLine := by
  apply theorem_7_1_2_ii.mpr
  intro s
  obtain ⟨a,inside⟩ := boundedSequence s
  have compact : IsCompact (Icc (pointOfBlock (west a)) (pointOfBlock (east a))) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_subtype_val_Icc]
    exact isCompact_Icc
  obtain ⟨x,_,cluster⟩ := p143_l37.mp compact.isCountablyCompact s inside
  exact ⟨x,cluster⟩
abbrev LongLineCountablyCompact := p359_l105

theorem p369_l84 : ¬ MetrizableSpace LongLine := by
  intro metric
  letI := metrizableSpaceMetric LongLine
  exact p355_l121 (theorem_7_2_1.1.mpr p359_l105)
abbrev LongLineNotMetrizable := p369_l84

theorem p376_l22 : LocallyCompactSpace LongLine ∧ ConnectedSpace LongLine ∧
    T2Space LongLine ∧ ¬ SigmaCompactSpace LongLine := by
  refine ⟨isOpen_Ioo.locallyCompactSpace,isConnected_iff_connectedSpace.mp
    (isConnected_Ioo distinctEnds),inferInstance,fun cover => ?_⟩
  haveI := p359_l105
  exact p355_l121 Chapter05.theorem_5_4_1
abbrev ConnectedLocallyCompactHausdorffNotSigmaCompact := p376_l22

private theorem countableBand (a : W) : (Icc (west a) (east a)).Countable := by
  have initial : (Iio (Order.succ a.val)).Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one,Cardinal.mk_Iio_ordinal,Cardinal.lift_lt_aleph_one]
    exact Cardinal.lt_omega_iff_card_lt.mp (mem_Iio.mp (nextOrdinal a).property)
  have small : (Iic a).Countable := (initial.preimage
    (Subtype.val_injective : Function.Injective (Subtype.val : W → Ordinal))).mono
      fun x h => (show x.val ≤ a.val from mem_Iic.mp h).trans_lt (Order.lt_succ a.val)
  have rows := small.prod (countable_univ : (univ : Set ℚ).Countable)
  let left : W × ℚ → LongBlocks := fun p => Sum.inlₗ (toDual (toLex p))
  let right : W × ℚ → LongBlocks := fun p => Sum.inrₗ (toLex p)
  have first {p : W ×ₗ ℚ} (below : p ≤ toLex (a,0)) : (ofLex p).1 ∈ Iic a :=
    mem_Iic.mpr (Prod.Lex.monotone_fst _ _ below)
  apply ((rows.image left).union (rows.image right)).mono
  rw [Set.subset_def,Lex.forall,Sum.forall]
  constructor
  · intro t h
    have below : toDual (toLex (a,(0 : ℚ))) ≤ t := Sum.Lex.inl_le_inl_iff.mp h.1
    exact Or.inl ⟨ofLex (ofDual t),⟨first (p := ofDual t) below,trivial⟩,rfl⟩
  · intro t h
    exact Or.inr ⟨ofLex t,⟨first (p := t) (Sum.Lex.inr_le_inr_iff.mp h.2),trivial⟩,rfl⟩

-- The ordinal bound and the lower trace in that countable band determine a cut.
private theorem longLineSize : #LongLine ≤ 𝔠 := by
  choose index bounds using boundedCut
  choose label injective using fun a => countable_iff_exists_injOn.mp (countableBand a)
  let trace (a : W) (x : LongLine) := label a '' {t ∈ Icc (west a) (east a) |
    DedekindCut.principal t ≤ x.val}
  have separates (x y : LongLine) (a : W) (hx : pointOfBlock (west a) < x)
      (hy : y < pointOfBlock (east a)) (less : x < y) : trace a x ≠ trace a y := by
    obtain ⟨t,after,before⟩ := DedekindCut.lt_iff_exists.mp (show x.val < y.val from less)
    change DedekindCut.principal (west a) < x.val at hx
    change y.val < DedekindCut.principal (east a) at hy
    have member : t ∈ Icc (west a) (east a) :=
      ⟨DedekindCut.principal_le_principal.mp (hx.le.trans after.le),
        DedekindCut.principal_le_principal.mp (before.trans hy.le)⟩
    intro same
    have hit : label a t ∈ trace a x := same.symm ▸
      (show label a t ∈ trace a y from ⟨t,⟨member,before⟩,rfl⟩)
    obtain ⟨s,⟨inside,below⟩,equal⟩ := hit
    exact after.not_ge ((injective a inside member equal) ▸ below)
  let code (x : LongLine) := (index x,trace (index x) x)
  have distinct : Function.Injective code := by
    intro x y same
    change (index x,trace (index x) x) = (index y,trace (index y) y) at same
    obtain ⟨eq,agree⟩ := Prod.mk.inj same
    have bx := bounds x
    have by' := bounds y
    rw [eq] at bx agree
    rcases lt_trichotomy x y with less | equal | more
    · exact (separates x y _ bx.1 by'.2 less agree).elim
    · exact equal
    · exact (separates y x _ by'.1 bx.2 more agree.symm).elim
  have size : #W ≤ 𝔠 := by
    unfold CountableOrdinals Chapter14.p339_l31
    rw [Cardinal.mk_Iio_ordinal,Ordinal.card_omega,Cardinal.lift_le_continuum]
    exact Cardinal.aleph_one_le_continuum
  apply (Cardinal.mk_le_of_injective distinct).trans
  rw [Cardinal.mk_prod,Cardinal.mk_set_nat,Cardinal.lift_continuum,Cardinal.lift_uzero]
  exact (mul_le_mul' size le_rfl).trans_eq Cardinal.continuum_mul_self

theorem p379_l66 : ConnectedSpace LongLine ∧ OrderTopology LongLine ∧
    #LongLine ≤ 𝔠 ∧ ¬ SeparableSpace LongLine := by
  refine ⟨p376_l22.2.1,inferInstance,longLineSize,fun separable => ?_⟩
  haveI : Nonempty LongLine := ⟨pointOfBlock (east ordinalZero)⟩
  obtain ⟨s,dense⟩ := exists_dense_seq LongLine
  obtain ⟨a,inside⟩ := boundedSequence s
  have bounded : range s ⊆ Iic (pointOfBlock (east a)) := by
    rintro _ ⟨n,rfl⟩
    exact mem_Iic.mpr (inside n).2
  have more : pointOfBlock (east a) < pointOfBlock (east (nextOrdinal a)) :=
    DedekindCut.principal_lt_principal.mpr (Sum.Lex.inr_lt_inr_iff.mpr
      (Prod.Lex.lt_iff.mpr (Or.inl (belowNext a))))
  exact more.not_ge (mem_Iic.mp (closure_minimal bounded isClosed_Iic (dense _)))
abbrev NonseparableConnectedOrderOfSizeAtMostContinuum := p379_l66

end Wilansky.TopologyForAnalysis.Appendix
