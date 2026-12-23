import Wilansky.TopologyForAnalysis.Chapter10.Orders
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Topology Cardinal
open scoped Cardinal

private abbrev Space := ℝ × ℝ × ℝ

private structure RingData where
  anchor : Space
  slope : ℝ
  scale : ℝ
  nonzero : scale ≠ 0

private def ringMap (ring : RingData) (z : Circle) : Space :=
  let offset := ring.scale * (1 - (z : ℂ).re)
  (ring.anchor.1 + offset,ring.anchor.2.1 + ring.slope * offset,
    ring.anchor.2.2 + ring.scale * (z : ℂ).im)

private def trace (ring : RingData) := range (ringMap ring)

private theorem anchorMember (ring : RingData) : ring.anchor ∈ trace ring :=
  ⟨1,by simp [ringMap]⟩

private theorem ringEmbedding (ring : RingData) : IsEmbedding (ringMap ring) := by
  have continuous : Continuous (ringMap ring) := by
    have coe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    have offset : Continuous (fun z : Circle => ring.scale * (1 - (z : ℂ).re)) :=
      continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp coe))
    exact (continuous_const.add offset).prodMk
      ((continuous_const.add (continuous_const.mul offset)).prodMk
        (continuous_const.add (continuous_const.mul (Complex.continuous_im.comp coe))))
  refine (continuous.isClosedEmbedding ?_).isEmbedding
  intro z w same
  have first := congrArg Prod.fst same
  have last := congrArg (fun p : Space => p.2.2) same
  dsimp [ringMap] at first last
  apply Subtype.ext
  apply Complex.ext
  · linarith [mul_left_cancel₀ ring.nonzero (add_left_cancel first)]
  · exact mul_left_cancel₀ ring.nonzero (add_left_cancel last)

private theorem location {ring : RingData} {q : Space} (member : q ∈ trace ring) :
    q.2.1 = ring.anchor.2.1 + ring.slope * (q.1 - ring.anchor.1) ∧
    (q.1 - ring.anchor.1)^2 + (q.2.2 - ring.anchor.2.2)^2 =
      2 * ring.scale * (q.1 - ring.anchor.1) := by
  obtain ⟨z,rfl⟩ := member
  have unit := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe,Complex.normSq_apply] at unit
  dsimp [ringMap]
  constructor
  · ring
  · linear_combination -ring.scale ^ 2 * unit

private def requiredScale (p q : Space) :=
  ((q.1 - p.1)^2 + (q.2.2 - p.2.2)^2) / (2 * (q.1 - p.1))

private theorem determinesScale {ring : RingData} {q : Space} (member : q ∈ trace ring)
    (different : q ≠ ring.anchor) : requiredScale ring.anchor q = ring.scale := by
  obtain ⟨plane,circle⟩ := location member
  have away : q.1 - ring.anchor.1 ≠ 0 := by
    intro zero
    rw [zero] at plane circle
    apply different
    exact Prod.ext (sub_eq_zero.mp zero)
      (Prod.ext (by linarith) (by nlinarith [sq_nonneg (q.2.2 - ring.anchor.2.2)]))
  exact (div_eq_iff (mul_ne_zero two_ne_zero away)).mpr (by linarith)

private def planeCut (p : Space) (slope : ℝ) (old : RingData) : Set Space :=
  {q ∈ trace old | q.2.1 = p.2.1 + slope * (q.1 - p.1)}

private theorem finiteCut (p : Space) {slope : ℝ} (old : RingData)
    (fresh : slope ≠ old.slope) : (planeCut p slope old).Finite := by
  rcases (planeCut p slope old).eq_empty_or_nonempty with empty | ⟨q,member⟩
  · rw [empty]; exact finite_empty
  let reflected : Space := (q.1,q.2.1,2 * old.anchor.2.2 - q.2.2)
  apply ((finite_singleton reflected).insert q).subset
  rintro r ⟨onOld,onPlane⟩
  obtain ⟨planeQ,circleQ⟩ := location member.1
  obtain ⟨planeR,circleR⟩ := location onOld
  have sameX : r.1 = q.1 := by
    have relation : (slope - old.slope) * (r.1 - q.1) = 0 := by
      linear_combination planeR - planeQ - onPlane + member.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp relation).resolve_left (sub_ne_zero.mpr fresh))
  rw [sameX] at planeR circleR
  have sameY := planeR.trans planeQ.symm
  have relation : (r.2.2 - q.2.2) * (r.2.2 - (2 * old.anchor.2.2 - q.2.2)) = 0 := by
    linear_combination circleR - circleQ
  rcases mul_eq_zero.mp relation with same | mirror
  · exact .inl (Prod.ext sameX (Prod.ext sameY (sub_eq_zero.mp same)))
  · exact .inr (Prod.ext sameX (Prod.ext sameY (sub_eq_zero.mp mirror)))

private theorem freshReal {bad : Set ℝ} (small : bad.Countable) : ∃ r, r ∉ bad := by
  by_contra! all
  exact not_countable_univ (α := ℝ) ((eq_univ_of_forall all) ▸ small)

private theorem newRing (p : Space) {earlier : Set RingData} (small : earlier.Countable)
    (newPoint : ∀ old ∈ earlier, p ∉ trace old) :
    ∃ ring, p ∈ trace ring ∧ ∀ old ∈ earlier, Disjoint (trace ring) (trace old) := by
  obtain ⟨slope,fresh⟩ := freshReal (small.image RingData.slope)
  have cuts := small.biUnion (fun old member => (finiteCut p old
    (show slope ≠ old.slope from fun same => fresh ⟨old,member,same.symm⟩)).countable)
  obtain ⟨scale,avoids⟩ := freshReal ((cuts.image (requiredScale p)).insert 0)
  let ring : RingData := ⟨p,slope,scale,fun zero => avoids (.inl zero)⟩
  refine ⟨ring,anchorMember ring,fun old member => disjoint_left.mpr ?_⟩
  intro q onNew onOld
  have different : q ≠ ring.anchor := by
    intro same
    change q = p at same
    exact newPoint old member (same ▸ onOld)
  exact avoids (.inr ⟨q,mem_iUnion₂.mpr ⟨old,member,onOld,(location onNew).1⟩,
    determinesScale onNew different⟩)

-- The recursion follows the chosen well-order, not the coordinatewise order on triples.
private def previous (order : LinearOrder Space) {p : Space}
    (past : ∀ q, order.lt q p → Option RingData) : Set RingData :=
  {ring | ∃ q, ∃ h : order.lt q p, past q h = some ring}

private theorem stage (order : LinearOrder Space) (p : Space)
    (small : {q | order.lt q p}.Countable) (past : ∀ q, order.lt q p → Option RingData) :
    ∃ result : Option RingData,
      (result = none → ∃ old ∈ previous order past, p ∈ trace old) ∧
      ∀ ring, result = some ring → p ∈ trace ring ∧
        ∀ old ∈ previous order past, Disjoint (trace ring) (trace old) := by
  by_cases covered : ∃ old ∈ previous order past, p ∈ trace old
  · exact ⟨none,fun _ => covered,by simp⟩
  letI : Countable {q : Space // order.lt q p} := small.to_subtype
  have few : (previous order past).Countable := by
    apply ((countable_range (fun q : {q // order.lt q p} => past q.val q.property)).preimage
      (show Function.Injective (some : RingData → Option RingData) from
        fun _ _ equal => Option.some.inj equal)).mono
    rintro old ⟨q,less,hit⟩
    exact ⟨⟨q,less⟩,hit⟩
  obtain ⟨ring,hit,apart⟩ := newRing p few (fun old member inRing => covered ⟨old,member,inRing⟩)
  refine ⟨some ring,by simp,?_⟩
  rintro other equal
  cases Option.some.inj equal
  exact ⟨hit,apart⟩

theorem problem_10_2_204 (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ parts : Set (Set (ℝ × ℝ × ℝ)), ⋃₀ parts = Set.univ ∧ parts.PairwiseDisjoint id ∧
      ∀ part ∈ parts, ∃ e : Circle → ℝ × ℝ × ℝ, IsEmbedding e ∧ range e = part := by
  classical
  obtain ⟨order,founded,smaller⟩ := problem_10_2_202 Space
  have spaceSize : #Space = 𝔠 := by simp [Space,mk_prod,mk_real,continuum_mul_self]
  have small (p : Space) : {q | order.lt q p}.Countable := by
    rw [countable_iff_lt_aleph_one,← ch]
    exact (smaller p).trans_eq spaceSize
  let step := fun p past => (stage order p (small p) past).choose
  let select := founded.wf.fix (C := fun _ : Space => Option RingData) step
  have rule (p : Space) : select p = step p (fun q _ => select q) :=
    founded.wf.fix_eq step p
  let parts := {A : Set Space | ∃ p ring, select p = some ring ∧ trace ring = A}
  refine ⟨parts,eq_univ_of_forall ?_,?_,?_⟩
  · intro p
    have data := (stage order p (small p) (fun q _ => select q)).choose_spec
    cases result : select p with
    | none =>
      obtain ⟨old,⟨q,_,chosen⟩,member⟩ := data.1 ((rule p).symm.trans result)
      exact mem_sUnion.mpr ⟨_,⟨q,old,chosen,rfl⟩,member⟩
    | some ring =>
      exact mem_sUnion.mpr ⟨_,⟨p,ring,result,rfl⟩,
        (data.2 ring ((rule p).symm.trans result)).1⟩
  · rintro _ ⟨p,left,first,rfl⟩ _ ⟨q,right,second,rfl⟩ distinct
    have separates {a b : Space} {r s : RingData} (less : order.lt a b)
        (ra : select a = some r) (sb : select b = some s) : Disjoint (trace s) (trace r) :=
      ((stage order b (small b) (fun c _ => select c)).choose_spec.2 s
        ((rule b).symm.trans sb)).2 r ⟨a,less,ra⟩
    rcases @lt_trichotomy Space order p q with before | same | before
    · exact (separates before first second).symm
    · subst q
      exact (distinct (congrArg trace (Option.some.inj (first.symm.trans second)))).elim
    · exact separates before second first
  · rintro _ ⟨_,ring,_,rfl⟩
    exact ⟨_,ringEmbedding ring,rfl⟩
abbrev DisjointCirclePartitionOfThreeSpaceUnderCH := problem_10_2_204

end Wilansky.TopologyForAnalysis.Chapter10
