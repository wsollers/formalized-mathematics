import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.ConnectedSets
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.Exercises01
import Mathlib.Analysis.Convex.PathConnected

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

theorem exercise_2_19a {X : Type*} [MetricSpace X] (A B : Set X)
    (hA : definition_2_18d A) (hB : definition_2_18d B) (hd : Disjoint A B) :
    definition_2_45_separated A B := by
  rw [helper_separated_iff,((helper_closed_iff _).mp hA).closure_eq,
    ((helper_closed_iff _).mp hB).closure_eq]
  exact ⟨hd,hd⟩
abbrev DisjointClosedSetsAreSeparated := @exercise_2_19a

theorem exercise_2_19b {X : Type*} [MetricSpace X] (A B : Set X)
    (hA : definition_2_18f A) (hB : definition_2_18f B) (hd : Disjoint A B) :
    definition_2_45_separated A B := by
  rw [helper_separated_iff]
  have hAB : A ⊆ Bᶜ := Set.disjoint_left.mp hd
  have hBA : B ⊆ Aᶜ := Set.disjoint_left.mp hd.symm
  have hcA := closure_minimal hAB ((helper_open_iff _).mp hB).isClosed_compl
  have hcB := closure_minimal hBA ((helper_open_iff _).mp hA).isClosed_compl
  constructor <;> rw [Set.disjoint_left]
  · intro x hx hcl; exact hcB hcl hx
  · intro x hcl hx; exact hcA hcl hx
abbrev DisjointOpenSetsAreSeparated := @exercise_2_19b

theorem exercise_2_19c {X : Type*} [MetricSpace X] (p : X) (δ : ℝ) :
    definition_2_45_separated {q | dist p q < δ} {q | δ < dist p q} := by
  apply exercise_2_19b
  · exact (helper_open_iff _).mpr (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
  · exact (helper_open_iff _).mpr (isOpen_lt continuous_const (continuous_const.dist continuous_id))
  · rw [Set.disjoint_left]; intro q hq hq'; exact (not_lt_of_ge (show dist p q ≤ δ from hq.le)) (show δ < dist p q from hq')
abbrev DistanceSublevelAndStrictSuperlevelAreSeparated := @exercise_2_19c

theorem exercise_2_19d (X : Type*) [MetricSpace X] [Nontrivial X]
    (hX : definition_2_45 (Set.univ : Set X)) : definition_2_4_uncountable X := by
  obtain ⟨p,q,hpq⟩ := exists_pair_ne X
  have hd : 0 < dist p q := dist_pos.mpr hpq
  have hc : IsPreconnected (Set.range (fun x : X => dist p x)) := by
    simpa using ((helper_connected_iff _).mp hX).image _
      (continuous_const.dist continuous_id).continuousOn
  have hi : Set.Icc (0:ℝ) (dist p q) ⊆ Set.range (fun x : X => dist p x) :=
    (isPreconnected_iff_ordConnected.mp hc).out ⟨p,dist_self p⟩ (Set.mem_range_self q)
  apply (helper_uncountable_iff _).mpr
  intro hcount
  letI := hcount
  have h := (Set.countable_range (fun x : X => dist p x)).mono hi
  exact (not_le_of_gt hd) (Cardinal.Real.Icc_countable_iff.mp h)
abbrev NontrivialConnectedMetricSpacesAreUncountable := @exercise_2_19d

theorem exercise_2_20_closure {X : Type*} [MetricSpace X] (E : Set X)
    (hE : definition_2_45 E) : definition_2_45 (definition_2_26 E) := by
  rw [helper_connected_iff,helper_closure_iff]
  exact ((helper_connected_iff _).mp hE).closure
abbrev ClosureOfConnectedSetIsConnected := @exercise_2_20_closure

def exercise_2_20_set : Set ℂ := {z | z.re ≠ 0 ∨ z = 0}
abbrev PlaneWithoutNonzeroImaginaryAxis := @exercise_2_20_set

theorem helper_counterexample_connected : definition_2_45 exercise_2_20_set := by
  apply (helper_connected_iff _).mpr
  have hs : StarConvex ℝ (0:ℂ) exercise_2_20_set := by
    intro y hy a b _ hb _
    simp only [smul_zero,zero_add]
    rcases hy with hy | rfl
    · by_cases hb0 : b=0
      · simp [hb0,exercise_2_20_set]
      · exact Or.inl (by simpa using mul_ne_zero hb0 hy)
    · exact Or.inr (smul_zero b)
  exact (hs.isPathConnected (Or.inr rfl)).isConnected.isPreconnected
abbrev ImaginaryAxisCounterexampleIsConnected := @helper_counterexample_connected

theorem helper_counterexample_interior : interior exercise_2_20_set = {z : ℂ | z.re ≠ 0} := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hz0
    have hre : z.re=0 := not_not.mp hz0
    have hmem := interior_subset hz
    have he : z=0 := hmem.resolve_left (not_not.mpr hre)
    subst z
    obtain ⟨r,hr,hball⟩ := (helper_interior_iff exercise_2_20_set 0).mpr hz
    let w : ℂ := ((r/2:ℝ):ℂ)*Complex.I
    have hw : w ∈ Metric.ball 0 r := by
      change dist w 0 < r
      rw [dist_zero_right]
      simp only [w,norm_mul,Complex.norm_real,Complex.norm_I,mul_one]
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
    have hwm := hball hw
    have hwr : w.re=0 := by simp [w]
    have hwi : w.im=r/2 := by simp [w]
    have hwz : w=0 := hwm.resolve_left (not_not.mpr hwr)
    have hh := congrArg Complex.im hwz
    simp only [Complex.zero_im,hwi] at hh
    linarith
  · apply interior_maximal
    · intro z hz; exact Or.inl hz
    · exact isOpen_ne.preimage Complex.continuous_re
abbrev InteriorOfImaginaryAxisCounterexample := @helper_counterexample_interior

theorem exercise_2_20_interior : definition_2_45 exercise_2_20_set ∧
    ¬ definition_2_45 (exercise_2_9_interior exercise_2_20_set) := by
  refine ⟨helper_counterexample_connected,?_⟩
  intro h
  rw [helper_connected_iff,helper_source_interior_eq,helper_counterexample_interior] at h
  have hc := h.image Complex.re Complex.continuous_re.continuousOn
  have hm : (-1:ℝ) ∈ Complex.re '' {z : ℂ | z.re ≠ 0} := ⟨-1,by norm_num,by norm_num⟩
  have hp : (1:ℝ) ∈ Complex.re '' {z : ℂ | z.re ≠ 0} := ⟨1,by norm_num,by norm_num⟩
  obtain ⟨z,hz,hz0⟩ := (isPreconnected_iff_ordConnected.mp hc).out hm hp
    (show (0:ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  exact hz hz0
abbrev InteriorOfConnectedPlaneSetNeedNotBeConnected := @exercise_2_20_interior

theorem helper_separated_preimages {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (hf : Continuous f) (A B : Set Y) (hs : definition_2_45_separated A B) :
    definition_2_45_separated (f ⁻¹' A) (f ⁻¹' B) := by
  obtain ⟨hA,hB⟩ := (helper_separated_iff _ _).mp hs
  apply (helper_separated_iff _ _).mpr
  constructor <;> rw [Set.disjoint_left]
  · intro x hx hc; exact Set.disjoint_left.mp hA hx (hf.closure_preimage_subset B hc)
  · intro x hc hx; exact Set.disjoint_left.mp hB (hf.closure_preimage_subset A hc) hx
abbrev ContinuousPreimagesPreserveSeparation := @helper_separated_preimages

theorem helper_connected_crossing {X : Type*} [MetricSpace X] (K A B : Set X)
    (hK : IsPreconnected K) (hs : definition_2_45_separated A B)
    (hA : (K ∩ A).Nonempty) (hB : (K ∩ B).Nonempty) : ¬ K ⊆ A ∪ B := by
  intro hcover
  obtain ⟨hsepA,hsepB⟩ := (helper_separated_iff _ _).mp hs
  have hc : K ⊆ closure A ∪ closure B := hcover.trans (Set.union_subset_union subset_closure subset_closure)
  have he : K ∩ (closure A ∩ closure B) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hxa,hxb⟩
    rcases hcover hx with h | h
    · exact Set.disjoint_left.mp hsepA h hxb
    · exact Set.disjoint_left.mp hsepB hxa h
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hK _ _ isClosed_closure isClosed_closure hc he with h | h
  · obtain ⟨x,hx,hb⟩ := hB; exact Set.disjoint_left.mp hsepB (h hx) hb
  · obtain ⟨x,hx,ha⟩ := hA; exact Set.disjoint_left.mp hsepA ha (h hx)
abbrev ConnectedSetCannotCrossSeparatedCover := @helper_connected_crossing

def exercise_2_21_path {k : ℕ} (a b : EuclideanSpace ℝ (Fin k)) (t : ℝ) := (1-t) • a+t • b
abbrev AffinePathBetweenEuclideanPoints := @exercise_2_21_path

theorem exercise_2_21a {k : ℕ} (A B : Set (EuclideanSpace ℝ (Fin k)))
    (a b : EuclideanSpace ℝ (Fin k)) (hs : definition_2_45_separated A B) :
    definition_2_45_separated (exercise_2_21_path a b ⁻¹' A) (exercise_2_21_path a b ⁻¹' B) :=
  helper_separated_preimages _ (by unfold exercise_2_21_path; fun_prop) A B hs
abbrev AffinePathPreimagesOfSeparatedSetsAreSeparated := @exercise_2_21a

theorem exercise_2_21b {k : ℕ} (A B : Set (EuclideanSpace ℝ (Fin k)))
    (a b : EuclideanSpace ℝ (Fin k)) (ha : a ∈ A) (hb : b ∈ B)
    (hs : definition_2_45_separated A B) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, exercise_2_21_path a b t ∉ A ∪ B := by
  by_contra! h
  apply helper_connected_crossing (Set.Icc (0:ℝ) 1) _ _ isPreconnected_Icc
    (exercise_2_21a A B a b hs) ⟨0,by norm_num,by simpa [exercise_2_21_path] using ha⟩
    ⟨1,by norm_num,by simpa [exercise_2_21_path] using hb⟩
  intro t ht
  rcases ht.1.eq_or_lt with he | hp
  · subst t; exact Or.inl (by simpa [exercise_2_21_path] using ha)
  rcases ht.2.eq_or_lt with he | hq
  · subst t; exact Or.inr (by simpa [exercise_2_21_path] using hb)
  exact h t ⟨hp,hq⟩
abbrev AffinePathMustEscapeSeparatedEndpointSets := @exercise_2_21b

theorem exercise_2_21c {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k)))
    (hE : definition_2_17_convex E) : definition_2_45 E :=
  (helper_connected_iff _).mpr (((helper_convex_iff _).mp hE).isPreconnected)
abbrev EveryConvexEuclideanSetIsConnected := @exercise_2_21c

theorem exercise_2_19 (X : Type*) [MetricSpace X] [Nontrivial X] :
    (∀ A B : Set X, definition_2_18d A → definition_2_18d B → Disjoint A B → definition_2_45_separated A B) ∧
    (∀ A B : Set X, definition_2_18f A → definition_2_18f B → Disjoint A B → definition_2_45_separated A B) ∧
    (∀ p : X, ∀ δ : ℝ, definition_2_45_separated {q | dist p q < δ} {q | δ < dist p q}) ∧
    (definition_2_45 (Set.univ : Set X) → definition_2_4_uncountable X) :=
  ⟨exercise_2_19a,exercise_2_19b,exercise_2_19c,exercise_2_19d X⟩
abbrev SeparationCriteriaAndUncountabilityOfConnectedSpaces := @exercise_2_19

theorem exercise_2_20 {X : Type*} [MetricSpace X] (E : Set X) (hE : definition_2_45 E) :
    definition_2_45 (definition_2_26 E) ∧ ∃ F : Set ℂ,
      definition_2_45 F ∧ ¬ definition_2_45 (exercise_2_9_interior F) :=
  ⟨exercise_2_20_closure E hE,exercise_2_20_set,exercise_2_20_interior⟩
abbrev ClosurePreservesConnectednessButInteriorNeedNot := @exercise_2_20

theorem exercise_2_21 {k : ℕ} (A B : Set (EuclideanSpace ℝ (Fin k)))
    (a b : EuclideanSpace ℝ (Fin k)) (ha : a ∈ A) (hb : b ∈ B)
    (hs : definition_2_45_separated A B) :
    definition_2_45_separated (exercise_2_21_path a b ⁻¹' A) (exercise_2_21_path a b ⁻¹' B) ∧
    (∃ t ∈ Set.Ioo (0:ℝ) 1, exercise_2_21_path a b t ∉ A ∪ B) ∧
    ∀ E : Set (EuclideanSpace ℝ (Fin k)), definition_2_17_convex E → definition_2_45 E :=
  ⟨exercise_2_21a A B a b hs,exercise_2_21b A B a b ha hb hs,exercise_2_21c⟩
abbrev LineSegmentPreimagesOfSeparatedSets := @exercise_2_21

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
