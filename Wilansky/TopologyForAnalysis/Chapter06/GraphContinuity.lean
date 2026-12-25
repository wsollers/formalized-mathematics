import Wilansky.TopologyForAnalysis.Chapter06.Graphs
import Mathlib.Topology.UrysohnsLemma

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Topology Function Set Filter TopologicalSpace Metric

private theorem graphUpperBound {f : ℝ → ℝ} (closed : ClosedGraph f)
    (connected : IsPreconnected (Graph f)) (g : ℝ → ℝ) (regular : Continuous g)
    (injective : Injective g) (onto : Surjective g) (x : ℝ) {c : ℝ} (low : g (f x) < c) :
    ∀ᶠ y in 𝓝 x, g (f y) < c := by
  obtain ⟨level,rfl⟩ := onto c
  have off : (x,level) ∈ (Graph f)ᶜ := fun same =>
    low.ne (congrArg g (show level = f x from same).symm)
  have near := ((show IsClosed (Graph f) from closed).isOpen_compl.preimage
    (show Continuous fun t : ℝ => (t,level) from continuous_id.prodMk continuous_const))
  obtain ⟨δ,positive,avoids⟩ := Metric.isOpen_iff.mp near x off
  filter_upwards [ball_mem_nhds x positive] with y close
  by_contra notLow
  have different : y ≠ x := by rintro rfl; exact notLow low
  let orient (t : ℝ) := if x < y then t else -t
  have oriented : orient x < orient y := by
    rcases lt_or_gt_of_ne different with before | after
    · simp [orient,before.not_gt,before]
    simp [orient,after]
  have regularOrient : Continuous orient := by
    by_cases order : x < y
    · simpa only [orient,if_pos order] using (continuous_id : Continuous (@id ℝ))
    simpa only [orient,if_neg order] using (continuous_neg : Continuous (Neg.neg : ℝ → ℝ))
  have oneToOne : Injective orient := by
    intro a b equal
    by_cases order : x < y <;> simpa [orient,order] using equal
  have avoidsLevel (t : ℝ) (lower : orient x ≤ orient t) (upper : orient t ≤ orient y) :
      g (f t) ≠ g level := by
    have inside : t ∈ ball x δ := by
      rw [mem_ball,Real.dist_eq,abs_lt] at close ⊢
      by_cases order : x < y <;> simp [orient,order] at lower upper <;>
        constructor <;> linarith [close.1,close.2]
    exact fun same => avoids inside (show (t,level) ∈ Graph f from (injective same).symm)
  let left : Set (ℝ × ℝ) := {p | orient p.1 < orient x} ∪
    ({p | orient p.1 < orient y} ∩ {p | g p.2 < g level})
  let right : Set (ℝ × ℝ) := {p | orient y < orient p.1} ∪
    ({p | orient x < orient p.1} ∩ {p | g level < g p.2})
  have first := regularOrient.comp (continuous_fst : Continuous (@Prod.fst ℝ ℝ))
  have second := regular.comp (continuous_snd : Continuous (@Prod.snd ℝ ℝ))
  have openLeft : IsOpen left := (isOpen_lt first continuous_const).union
    ((isOpen_lt first continuous_const).inter (isOpen_lt second continuous_const))
  have openRight : IsOpen right := (isOpen_lt continuous_const first).union
    ((isOpen_lt continuous_const first).inter (isOpen_lt continuous_const second))
  have high := lt_of_le_of_ne (le_of_not_gt notLow) (avoidsLevel y oriented.le le_rfl).symm
  have cover : Graph f ⊆ left ∪ right := by
    rintro ⟨t,v⟩ (same : v = f t)
    subst v
    rcases lt_trichotomy (orient t) (orient x) with before | equal | after
    · exact Or.inl (Or.inl before)
    · obtain rfl := oneToOne equal
      exact Or.inl (Or.inr ⟨oriented,low⟩)
    rcases lt_trichotomy (orient t) (orient y) with before | equal | later
    · rcases (avoidsLevel t after.le before.le).lt_or_gt with below | above
      · exact Or.inl (Or.inr ⟨before,below⟩)
      exact Or.inr (Or.inr ⟨after,above⟩)
    · obtain rfl := oneToOne equal
      exact Or.inr (Or.inr ⟨oriented,high⟩)
    exact Or.inr (Or.inl later)
  obtain ⟨p,_,inLeft,inRight⟩ := connected left right openLeft openRight cover
    ⟨(x,f x),rfl,Or.inr ⟨oriented,low⟩⟩ ⟨(y,f y),rfl,Or.inr ⟨oriented,high⟩⟩
  simp only [left,right,mem_union,mem_inter_iff,mem_setOf_eq] at inLeft inRight
  rcases inLeft with before | ⟨before,below⟩ <;>
    rcases inRight with after | ⟨after,above⟩ <;> linarith

theorem problem_6_7_206 {f : ℝ → ℝ} (closed : ClosedGraph f)
    (connected : IsPreconnected (Graph f)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [graphUpperBound closed connected id continuous_id injective_id surjective_id x
    (show id (f x) < f x + ε from lt_add_of_pos_right _ positive),
    graphUpperBound closed connected Neg.neg continuous_neg neg_injective
      (fun t : ℝ => ⟨-t,neg_neg t⟩) x (lt_add_of_pos_right _ positive)] with y upper lower
  rw [Real.dist_eq,abs_lt]
  change f y < f x + ε at upper
  change -f y < -f x + ε at lower
  constructor <;> linarith
abbrev ClosedConnectedRealGraphContinuous := @problem_6_7_206

theorem problem_6_7_209 {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (pin : IsGδ (diagonal X)) : SecondCountableTopology X := by
  classical
  obtain ⟨U,opened,equal⟩ := isGδ_iff_eq_iInter_nat.mp pin
  let separates (test : C(X,ℝ)) := {p : X × X | test p.1 ≠ test p.2}
  have observable (test : C(X,ℝ)) : IsOpen (separates test) :=
    (isClosed_eq (test.continuous.comp continuous_fst)
      (test.continuous.comp continuous_snd)).isOpen_compl
  have cover (n : ℕ) : (U n)ᶜ ⊆ ⋃ test, separates test := by
    rintro ⟨x,y⟩ outside
    have distinct : x ≠ y := fun same =>
      outside (mem_iInter.mp (equal ▸ (show (x,y) ∈ diagonal X from same)) n)
    obtain ⟨test,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr distinct)
    exact mem_iUnion.mpr ⟨test,fun same =>
      zero_ne_one ((show test x = (0:ℝ) from zero rfl).symm.trans
        (same.trans (show test y = (1:ℝ) from one rfl)))⟩
  choose finite captures using fun n =>
    (opened n).isClosed_compl.isCompact.elim_finite_subcover separates observable (cover n)
  let family : Set C(X,ℝ) := ⋃ n, (finite n : Set C(X,ℝ))
  have countable : family.Countable := countable_iUnion fun n => (finite n).finite_toSet.countable
  letI := countable.to_subtype
  let evaluate (x : X) (test : family) := test.val x
  have regular : Continuous evaluate := continuous_pi fun test => test.val.continuous
  have distinguishes : Injective evaluate := by
    intro x y same
    change (x,y) ∈ diagonal X
    rw [equal]
    apply mem_iInter.mpr
    intro n
    by_contra outside
    obtain ⟨test,selected,diff⟩ := mem_iUnion₂.mp (captures n outside)
    exact diff (congrFun same ⟨test,mem_iUnion.mpr ⟨n,selected⟩⟩)
  exact (regular.isClosedEmbedding distinguishes).isEmbedding.secondCountableTopology
abbrev CompactHausdorffGDeltaDiagonalCountableBasis := @problem_6_7_209

end Wilansky.TopologyForAnalysis.Chapter06
