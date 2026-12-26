import Wilansky.TopologyForAnalysis.Chapter09.Category
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology

private def flatFrom (D : ℕ → ℝ → ℝ) (n : ℕ) :=
  {x : ℝ | ∀ k ≥ n, D k x = 0}

private def boundedOrder (D : ℕ → ℝ → ℝ) :=
  ⋃ n, interior (flatFrom D n)

variable {D : ℕ → ℝ → ℝ}
    (smooth : ∀ n x, HasDerivAt (D n) (D (n+1) x) x)

private theorem higherOrder {n m : ℕ} (order : n ≤ m) :
    flatFrom D n ⊆ flatFrom D m :=
  fun _ vanishes k later => vanishes k (order.trans later)

include smooth in
private theorem closedOrder (n : ℕ) : IsClosed (flatFrom D n) := by
  rw [show flatFrom D n = ⋂ k, ⋂ _ : n ≤ k, {x | D k x = 0} by
    ext; simp [flatFrom]]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq
    (continuous_iff_continuousAt.mpr fun x => (smooth k x).continuousAt) continuous_const

-- Lower a uniform order on a connected open set using a single boundary jet.
include smooth in
private theorem lowerOrder {U : Set ℝ} (opened : IsOpen U) (joined : IsPreconnected U)
    {x : ℝ} (adherent : x ∈ closure U) {n : ℕ} (flat : x ∈ flatFrom D n)
    {m : ℕ} (uniform : U ⊆ flatFrom D m) : U ⊆ flatFrom D n := by
  suffices ∀ j, U ⊆ flatFrom D (n+j) → U ⊆ flatFrom D n from
    this m (uniform.trans (higherOrder (Nat.le_add_left m n)))
  intro j
  induction j with
  | zero => exact id
  | succ j previous =>
    intro bound
    apply previous
    have regular : Differentiable ℝ (D (n+j)) :=
      fun y => (smooth (n+j) y).differentiableAt
    have stationary : U.EqOn (deriv (D (n+j))) 0 := by
      intro y inside
      exact (smooth (n+j) y).deriv.trans (bound inside _ le_rfl)
    obtain ⟨c, constant⟩ := opened.exists_is_const_of_deriv_eq_zero joined
      regular.differentiableOn stationary
    have atLimit : D (n+j) x = c := closure_minimal
      (show U ⊆ {y | D (n+j) y = c} from fun y inside => constant y inside)
      (isClosed_eq regular.continuous continuous_const) adherent
    intro y inside k later
    rcases later.eq_or_lt with rfl | after
    · exact (constant y inside).trans (atLimit.symm.trans (flat _ (Nat.le_add_right ..)))
    · exact bound inside k (Nat.succ_le_of_lt after)

include smooth in
private theorem commonOrder {U : Set ℝ} (joined : IsPreconnected U)
    (inhabited : U.Nonempty) (good : U ⊆ boundedOrder D) :
    ∃ n, U ⊆ flatFrom D n := by
  obtain ⟨x, inside⟩ := inhabited
  obtain ⟨n, near⟩ := mem_iUnion.mp (good inside)
  refine ⟨n, Subset.trans (joined.subset_of_closure_inter_subset isOpen_interior
    ⟨x, inside, near⟩ ?_) interior_subset⟩
  rintro y ⟨adherent, member⟩
  obtain ⟨m, around⟩ := mem_iUnion.mp (good member)
  obtain ⟨a, b, center, uniform⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp around)
  have flat := closure_minimal interior_subset (closedOrder smooth n) adherent
  exact interior_maximal (lowerOrder smooth isOpen_Ioo isPreconnected_Ioo
    (subset_closure center) flat uniform) isOpen_Ioo center

include smooth in
private theorem exceptionalCrowded : Preperfect (boundedOrder D)ᶜ := by
  apply preperfect_iff_nhds.mpr
  intro x exceptional U near
  by_contra isolated
  have good (y : ℝ) (inside : y ∈ U) (apart : y ≠ x) : y ∈ boundedOrder D :=
    not_not.mp fun outside => isolated ⟨y, ⟨inside, outside⟩, apart⟩
  obtain ⟨a, b, ⟨left, right⟩, smaller⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨m, before⟩ := commonOrder smooth isPreconnected_Ioo (nonempty_Ioo.mpr left)
    (fun y bounds => good y (smaller ⟨bounds.1, bounds.2.trans right⟩) bounds.2.ne)
  obtain ⟨n, after⟩ := commonOrder smooth isPreconnected_Ioo (nonempty_Ioo.mpr right)
    (fun y bounds => good y (smaller ⟨left.trans bounds.1, bounds.2⟩) bounds.1.ne')
  have atCenter : x ∈ flatFrom D m := closure_minimal before (closedOrder smooth m)
    (by rw [closure_Ioo left.ne]; exact ⟨left.le, le_rfl⟩)
  apply exceptional
  refine mem_iUnion.mpr ⟨max m n, interior_maximal ?_ isOpen_Ioo
    (show x ∈ Ioo a b from ⟨left, right⟩)⟩
  intro y bounds
  rcases lt_trichotomy y x with earlier | rfl | later
  · exact higherOrder (le_max_left ..) (before ⟨bounds.1, earlier⟩)
  · exact higherOrder (le_max_left ..) atCenter
  · exact higherOrder (le_max_right ..) (after ⟨later, bounds.2⟩)

include smooth in
private theorem propagateZero {S : Set ℝ} (crowded : Preperfect S) {n : ℕ}
    (vanishes : ∀ x ∈ S, D n x = 0) : S ⊆ flatFrom D n := by
  suffices ∀ k ≥ n, ∀ x ∈ S, D k x = 0 from fun x inside k order => this k order x inside
  intro k order
  induction k, order using Nat.le_induction with
  | base => exact vanishes
  | succ k _ previous =>
    intro x inside
    have unique : UniqueDiffWithinAt ℝ S x := (crowded x inside).uniqueDiffWithinAt
    have zero : HasDerivWithinAt (D k) 0 S x :=
      (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_mem previous inside
    exact ((smooth k x).hasDerivWithinAt.derivWithin unique).symm.trans
      (zero.derivWithin unique)

include smooth in
private theorem noExceptionalPoints (pointwise : ∀ x, ∃ n, D n x = 0) :
    (univ : Set ℝ) ⊆ boundedOrder D := by
  let F := (boundedOrder D)ᶜ
  have opened : IsOpen (boundedOrder D) := isOpen_iUnion fun _ => isOpen_interior
  intro z _
  by_contra bad
  haveI : Nonempty (↥F) := ⟨⟨z, bad⟩⟩
  haveI : CompleteSpace (↥F) := opened.isClosed_compl.isComplete.completeSpace_coe
  let Z (n : ℕ) := {x : F | D n x.val = 0}
  have closed (n : ℕ) : IsClosed (Z n) := isClosed_eq
    ((show Continuous (D n) from continuous_iff_continuousAt.mpr fun x =>
      (smooth n x).continuousAt).comp continuous_subtype_val) continuous_const
  have cover : ⋃ n, Z n = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (pointwise x.val)
  obtain ⟨n, x, inside⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨W, near, trace⟩ := (mem_nhds_subtype F x (Z n)).mp
    (mem_interior_iff_mem_nhds.mp inside)
  obtain ⟨a, b, center, fits⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  have flat : Ioo a b ∩ F ⊆ flatFrom D n :=
    propagateZero smooth ((exceptionalCrowded smooth).open_inter isOpen_Ioo)
      (fun y both => trace (show (⟨y, both.2⟩ : F) ∈ Subtype.val ⁻¹' W from fits both.1))
  apply x.property
  refine mem_iUnion.mpr ⟨n, interior_maximal ?_ isOpen_Ioo center⟩
  intro y member
  by_cases good : y ∈ boundedOrder D
  · let V := Ioo a b ∩ boundedOrder D
    let C := connectedComponentIn V y
    have here : y ∈ C := mem_connectedComponentIn ⟨member, good⟩
    have within : C ⊆ V := connectedComponentIn_subset _ _
    have openC : IsOpen C := (isOpen_Ioo.inter opened).connectedComponentIn
    have joined : IsPreconnected C := isPreconnected_connectedComponentIn
    obtain ⟨m, uniform⟩ := commonOrder smooth joined ⟨y, here⟩ (within.trans inter_subset_right)
    have boundary : ∃ p ∈ closure C ∩ Ioo a b, p ∉ C := by
      by_contra missing
      have full := isPreconnected_Ioo.subset_of_closure_inter_subset openC
        ⟨y, member, here⟩ (fun p both => not_not.mp fun outside => missing ⟨p, both, outside⟩)
      exact x.property (within (full center)).2
    obtain ⟨p, ⟨adherent, localPoint⟩, outside⟩ := boundary
    have exceptional : p ∈ F := by
      intro bounded
      have enlarged : IsPreconnected (insert p C) := joined.subset_closure
        (subset_insert ..) (insert_subset adherent subset_closure)
      exact outside (enlarged.subset_connectedComponentIn (mem_insert_of_mem _ here)
        (insert_subset (show p ∈ V from ⟨localPoint, bounded⟩) within) (mem_insert ..))
    exact lowerOrder smooth openC joined adherent (flat ⟨localPoint, exceptional⟩) uniform here
  · exact flat ⟨member, good⟩

private theorem primitive (p : Polynomial ℝ) : ∃ q : Polynomial ℝ, q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q first second =>
    obtain ⟨P, rfl⟩ := first
    obtain ⟨Q, rfl⟩ := second
    exact ⟨P + Q, map_add _ _ _⟩
  | monomial n c =>
    refine ⟨Polynomial.monomial (n+1) (c / ((n:ℝ)+1)), ?_⟩
    rw [Polynomial.derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]

private theorem polynomialOfTermination (n : ℕ) (tower : ℕ → ℝ → ℝ)
    (regular : ∀ k x, HasDerivAt (tower k) (tower (k+1) x) x)
    (terminates : ∀ x, tower n x = 0) :
    ∃ p : Polynomial ℝ, ∀ x, p.eval x = tower 0 x := by
  induction n generalizing tower with
  | zero => exact ⟨0, fun x => by simp [terminates]⟩
  | succ n previous =>
    obtain ⟨p, represents⟩ := previous (fun k => tower (k+1)) (fun k => regular (k+1)) terminates
    obtain ⟨q, integral⟩ := primitive p
    have differentiable : Differentiable ℝ (tower 0) := fun x => (regular 0 x).differentiableAt
    obtain ⟨c, identity⟩ := isOpen_univ.exists_eq_add_of_deriv_eq isPreconnected_univ
      differentiable.differentiableOn q.differentiable.differentiableOn (by
        intro x _
        rw [(regular 0 x).deriv, (q.hasDerivAt x).deriv, integral]
        exact (represents x).symm)
    refine ⟨q + Polynomial.C c, fun x => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_C]
    exact (identity (mem_univ x)).symm

theorem example_9_3_3_brunk (f : ℝ → ℝ)
    (regular : ∀ k, Differentiable ℝ (iteratedDeriv k f))
    (pointwise : ∀ x, ∃ k, iteratedDeriv k f x = 0) :
    ∃ p : Polynomial ℝ, ∀ x, p.eval x = f x := by
  let D := fun k => iteratedDeriv k f
  have tower (k : ℕ) (x : ℝ) : HasDerivAt (D k) (D (k+1) x) x := by
    unfold D
    rw [iteratedDeriv_succ]
    exact (regular k x).hasDerivAt
  obtain ⟨n, bound⟩ := commonOrder tower isPreconnected_univ univ_nonempty
    (noExceptionalPoints tower pointwise)
  simpa only [D, iteratedDeriv_zero] using polynomialOfTermination n D tower
    (fun x => bound (mem_univ x) n le_rfl)
abbrev PointwiseTerminatingSmoothJetIsPolynomial := example_9_3_3_brunk

end Wilansky.TopologyForAnalysis.Chapter09
