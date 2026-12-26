import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces
import Mathlib.Order.Ideal

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Filter Topology Metric Chapter02

namespace Matching

-- Each rectangle of possible pairs is a pair of open cells. Refining a
-- cell must never discard an already chosen pair.
structure Stage (X Y : Type*) [MetricSpace X] [MetricSpace Y] where
  possible : X → Y → Prop
  chosen : X → Y → Prop
  leftOpen : ∀ y, IsOpen {x | possible x y}
  rightOpen : ∀ x, IsOpen {y | possible x y}
  rectangular : ∀ {x y u v}, possible x y → possible u y → possible u v → possible x v
  domain : ∀ x, ∃ y, possible x y
  image : ∀ y, ∃ x, possible x y
  finiteLeft : {x | ∃ y, chosen x y}.Finite
  finiteRight : {y | ∃ x, chosen x y}.Finite
  uniqueLeft : ∀ {x y u}, chosen x y → chosen u y → x = u
  uniqueRight : ∀ {x y v}, chosen x y → chosen x v → y = v
  respects : ∀ {x y}, chosen x y → possible x y

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

instance : Preorder (Stage X Y) where
  le P Q := (∀ ⦃x y⦄, P.chosen x y → Q.chosen x y) ∧
    (∀ ⦃x y⦄, Q.possible x y → P.possible x y)
  le_refl _ := ⟨fun _ _ h => h,fun _ _ h => h⟩
  le_trans _ _ _ first second :=
    ⟨fun _ _ h => second.1 (first.1 h),fun _ _ h => first.2 (second.2 h)⟩

def start [Nonempty X] [Nonempty Y] : Stage X Y where
  possible _ _ := True
  chosen _ _ := False
  leftOpen _ := isOpen_univ
  rightOpen _ := isOpen_univ
  rectangular _ _ _ := trivial
  domain _ := ⟨Classical.arbitrary _,trivial⟩
  image _ := ⟨Classical.arbitrary _,trivial⟩
  finiteLeft := by simp
  finiteRight := by simp
  uniqueLeft h := h.elim
  uniqueRight h := h.elim
  respects h := h.elim

def Stage.reverse (P : Stage X Y) : Stage Y X where
  possible y x := P.possible x y
  chosen y x := P.chosen x y
  leftOpen := P.rightOpen
  rightOpen := P.leftOpen
  rectangular h k m := P.rectangular m k h
  domain := P.image
  image := P.domain
  finiteLeft := P.finiteRight
  finiteRight := P.finiteLeft
  uniqueLeft := P.uniqueRight
  uniqueRight := P.uniqueLeft
  respects := P.respects

private theorem reserve (P : Stage X Y) (x : X) (crowded : ∀ y : Y, ¬ IsOpen {y}) :
    ∃ Q : Stage X Y, P ≤ Q ∧ ∃ y, Q.chosen x y := by
  by_cases used : ∃ y, P.chosen x y
  · exact ⟨P,le_rfl,used⟩
  obtain ⟨v,possible⟩ := P.domain x
  obtain ⟨y,allowed,fresh⟩ : ∃ y, P.possible x y ∧ ¬ ∃ u, P.chosen u y := by
    by_contra! allUsed
    exact crowded v (isOpen_singleton_of_finite_mem_nhds v
      ((P.rightOpen x).mem_nhds possible) (P.finiteRight.subset (fun w h => allUsed w h)))
  let Q : Stage X Y := { P with
    chosen := fun u v => P.chosen u v ∨ u = x ∧ v = y
    finiteLeft := (P.finiteLeft.insert x).subset (by
      rintro u ⟨w,old | new⟩
      · exact Or.inr ⟨w,old⟩
      exact Or.inl new.1)
    finiteRight := (P.finiteRight.insert y).subset (by
      rintro w ⟨u,old | new⟩
      · exact Or.inr ⟨u,old⟩
      exact Or.inl new.2)
    uniqueLeft := by
      rintro u w t (a | first) (b | second)
      · exact P.uniqueLeft a b
      · exact (fresh ⟨u,second.2 ▸ a⟩).elim
      · exact (fresh ⟨t,first.2 ▸ b⟩).elim
      · exact first.1.trans second.1.symm
    uniqueRight := by
      rintro u w t (a | first) (b | second)
      · exact P.uniqueRight a b
      · exact (used ⟨w,second.1 ▸ a⟩).elim
      · exact (used ⟨t,first.1 ▸ b⟩).elim
      · exact first.2.trans second.2.symm
    respects := by
      rintro u w (old | ⟨rfl,rfl⟩)
      · exact P.respects old
      exact allowed }
  exact ⟨Q,⟨fun _ _ h => Or.inl h,fun _ _ h => h⟩,y,Or.inr ⟨rfl,rfl⟩⟩

private theorem patch [Countable X] (x : X) (crowded : ¬ IsOpen {x})
    {cell : Set X} (opened : IsOpen cell) (member : x ∈ cell)
    {used : Set X} (few : used.Finite) (n : ℕ) :
    ∃ U, IsClopen U ∧ x ∈ U ∧ U ⊆ cell ∧ U ⊆ ball x (reciprocal n) ∧
      (∀ u ∈ used, u ∈ U → u = x) ∧ ∃ z ∈ cell, z ∉ U := by
  obtain ⟨z,inside,distinct⟩ : ∃ z ∈ cell, z ≠ x := by
    by_contra! alone
    have singleton : cell = {x} := Set.ext fun u =>
      ⟨alone u,by rintro rfl; exact member⟩
    exact crowded (singleton ▸ opened)
  let removed := insert z (used \ {x})
  have finite : removed.Finite := (few.subset sdiff_subset).insert _
  have near : x ∈ cell ∩ ball x (reciprocal n) ∩ removedᶜ :=
    ⟨⟨member,mem_ball_self (reciprocalPositive n)⟩,by simp [removed,distinct.symm]⟩
  obtain ⟨U,both,atPoint,small⟩ := clopenLocalTest.mp Chapter04.problem_4_3_108 x _ near
    ((opened.inter isOpen_ball).inter finite.isClosed.isOpen_compl)
  exact ⟨U,both,atPoint,fun _ h => (small h).1.1,fun _ h => (small h).1.2,
    fun _ listed h => Classical.byContradiction fun ne => (small h).2 (Or.inr ⟨listed,ne⟩),
    z,inside,fun h => (small h).2 (Or.inl rfl)⟩

private theorem sectionOpen {cell U : Set X} (opened : IsOpen cell) (both : IsClopen U)
    (condition : Prop) : IsOpen {x | x ∈ cell ∧ (x ∈ U ↔ condition)} := by
  by_cases holds : condition
  · simpa [holds,Set.setOf_and] using opened.inter both.isOpen
  simp only [holds,iff_false,Set.setOf_and]
  exact opened.inter both.isClosed.isOpen_compl

def precise (P : Stage X Y) (x : X) (n : ℕ) :=
  ∃ y, P.chosen x y ∧ ∀ᶠ u in 𝓝 x, ∀ v, P.possible u v → dist v y < reciprocal n

variable [Countable X] [Countable Y]

theorem refineAt (P : Stage X Y) (x : X) (n : ℕ)
    (left : ∀ u : X, ¬ IsOpen {u}) (right : ∀ v : Y, ¬ IsOpen {v}) :
    ∃ Q, precise Q x n ∧ P ≤ Q := by
  obtain ⟨M,larger,y,pair⟩ := reserve P x right
  obtain ⟨U,clopenU,inU,cellU,_,onlyX,x',allowedX,outX⟩ :=
    patch x (left x) (M.leftOpen y) (M.respects pair) M.finiteLeft n
  obtain ⟨V,clopenV,inV,cellV,small,onlyY,y',allowedY,outY⟩ :=
    patch y (right y) (M.rightOpen x) (M.respects pair) M.finiteRight n
  let Q : Stage X Y := { M with
    possible := fun u v => M.possible u v ∧ (u ∈ U ↔ v ∈ V)
    leftOpen := fun v => sectionOpen (M.leftOpen v) clopenU (v ∈ V)
    rightOpen := fun u => by
      have equal : {v | M.possible u v ∧ (u ∈ U ↔ v ∈ V)} =
          {v | M.possible u v ∧ (v ∈ V ↔ u ∈ U)} :=
        Set.ext fun _ => and_congr_right fun _ => iff_comm
      rw [equal]
      exact sectionOpen (M.rightOpen u) clopenV (u ∈ U)
    rectangular := fun a b c => ⟨M.rectangular a.1 b.1 c.1,a.2.trans (b.2.symm.trans c.2)⟩
    domain := by
      intro u
      by_cases member : u ∈ U
      · exact ⟨y,cellU member,iff_of_true member inV⟩
      obtain ⟨v,allowed⟩ := M.domain u
      by_cases inside : v ∈ V
      · exact ⟨y',M.rectangular allowed (cellV inside) allowedY,iff_of_false member outY⟩
      exact ⟨v,allowed,iff_of_false member inside⟩
    image := by
      intro v
      by_cases member : v ∈ V
      · exact ⟨x,cellV member,iff_of_true inU member⟩
      obtain ⟨u,allowed⟩ := M.image v
      by_cases inside : u ∈ U
      · exact ⟨x',M.rectangular allowedX (cellU inside) allowed,iff_of_false outX member⟩
      exact ⟨u,allowed,iff_of_false inside member⟩
    respects := by
      intro u v chosen
      refine ⟨M.respects chosen,?_,?_⟩
      · intro member
        have eq := onlyX u ⟨v,chosen⟩ member
        subst u
        exact (M.uniqueRight pair chosen) ▸ inV
      intro member
      have eq := onlyY v ⟨u,chosen⟩ member
      subst v
      exact (M.uniqueLeft pair chosen) ▸ inU }
  refine ⟨Q,⟨y,pair,?_⟩,larger.trans (show M ≤ Q from ⟨fun _ _ h => h,fun _ _ h => h.1⟩)⟩
  filter_upwards [clopenU.isOpen.mem_nhds inU] with u member
  exact fun v possible => small (possible.2.mp member)

end Matching

open Matching

theorem problem_6_6_206_corrected {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Countable X] [Countable Y] [Nonempty X] [Nonempty Y]
    (left : ∀ x : X, ¬ IsOpen {x}) (right : ∀ y : Y, ¬ IsOpen {y}) : Nonempty (X ≃ₜ Y) := by
  classical
  letI := Classical.choice (nonempty_encodable ((X × ℕ) ⊕ (Y × ℕ)))
  let tasks : (X × ℕ) ⊕ (Y × ℕ) → Order.Cofinal (Stage X Y)
    | .inl (x,n) => ⟨{P | precise P x n},fun P => refineAt P x n left right⟩
    | .inr (y,n) => ⟨{P | precise P.reverse y n},fun P => by
        obtain ⟨Q,small,larger⟩ := refineAt P.reverse y n right left
        exact ⟨Q.reverse,small,⟨fun _ _ h => larger.1 h,fun _ _ h => larger.2 h⟩⟩⟩
  let family := Order.idealOfCofinals start tasks
  have forward (x : X) (n : ℕ) : ∃ P ∈ family, precise P x n := by
    obtain ⟨P,h,member⟩ := Order.cofinal_meets_idealOfCofinals start tasks (.inl (x,n))
    exact ⟨P,member,h⟩
  have backward (y : Y) (n : ℕ) : ∃ P ∈ family, precise P.reverse y n := by
    obtain ⟨P,h,member⟩ := Order.cofinal_meets_idealOfCofinals start tasks (.inr (y,n))
    exact ⟨P,member,h⟩
  choose A belongsA f pairsA _nearA using fun x => forward x 0
  choose B belongsB g pairsB _nearB using fun y => backward y 0
  have inverse (x : X) : g (f x) = x := by
    obtain ⟨P,_,one,two⟩ := family.directed _ (belongsA x) _ (belongsB (f x))
    exact P.uniqueLeft (two.1 (pairsB (f x))) (one.1 (pairsA x))
  have direct (y : Y) : f (g y) = y := by
    obtain ⟨P,_,one,two⟩ := family.directed _ (belongsA (g y)) _ (belongsB y)
    exact P.uniqueRight (one.1 (pairsA (g y))) (two.1 (pairsB y))
  refine ⟨⟨⟨f,g,inverse,direct⟩,Metric.continuous_iff'.mpr ?_,Metric.continuous_iff'.mpr ?_⟩⟩
  · intro x ε positive
    obtain ⟨n,bound⟩ := smallReciprocal positive
    obtain ⟨P,member,y,pair,near⟩ := forward x n
    obtain ⟨Q,_,one,two⟩ := family.directed _ member _ (belongsA x)
    have same : y = f x := Q.uniqueRight (one.1 pair) (two.1 (pairsA x))
    subst y
    filter_upwards [near] with u close
    obtain ⟨R,_,earlier,later⟩ := family.directed _ member _ (belongsA u)
    exact (close (f u) (earlier.2 (R.respects (later.1 (pairsA u))))).trans bound
  intro y ε positive
  obtain ⟨n,bound⟩ := smallReciprocal positive
  obtain ⟨P,member,x,pair,near⟩ := backward y n
  obtain ⟨Q,_,one,two⟩ := family.directed _ member _ (belongsB y)
  have same : x = g y := Q.uniqueLeft (one.1 pair) (two.1 (pairsB y))
  subst x
  filter_upwards [near] with v close
  obtain ⟨R,_,earlier,later⟩ := family.directed _ member _ (belongsB v)
  exact (close (g v) (earlier.2 (R.respects (later.1 (pairsB v))))).trans bound
abbrev NonemptyCountableCrowdedMetricSpacesHomeomorphic := @problem_6_6_206_corrected

theorem problem_6_6_206_counterexample :
    (∀ x : Empty, ¬ IsOpen {x}) ∧ (∀ y : ℚ, ¬ IsOpen {y}) ∧ ¬ Nonempty (Empty ≃ₜ ℚ) :=
  ⟨fun x => isEmptyElim x,fun y => not_isOpen_singleton y,fun ⟨e⟩ => isEmptyElim (e.symm 0)⟩
abbrev EmptyAndRationalsHaveNoIsolatedPoints := problem_6_6_206_counterexample

theorem problem_6_6_207_a : Nonempty (ℚ ≃ₜ ℚ × ℚ) ∧ Composite ℚ := by
  have crowded (p : ℚ × ℚ) : ¬ IsOpen {p} := by
    intro opened
    have slice : IsOpen {x : ℚ | (x,p.2) = p} :=
      opened.preimage (continuous_id.prodMk continuous_const)
    exact not_isOpen_singleton p.1 (by simpa [Prod.ext_iff] using slice)
  have square := problem_6_6_206_corrected (fun q : ℚ => not_isOpen_singleton q) crowded
  exact ⟨square,ℚ,ℚ,inferInstance,inferInstance,inferInstance,inferInstance,square⟩
abbrev RationalLineIsComposite := problem_6_6_207_a

end Wilansky.TopologyForAnalysis.Chapter06
