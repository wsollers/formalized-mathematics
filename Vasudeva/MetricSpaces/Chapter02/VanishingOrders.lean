import Vasudeva.MetricSpaces.Chapter02.CantorExercises
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric
open scoped Topology

variable {F : ℕ → ℝ → ℝ}
private def flatFrom (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) := ∀ i ≥ n, F i x = 0
private def patch (F : ℕ → ℝ → ℝ) (n : ℕ) :=
  interior {x | x ∈ segment → flatFrom F n x}
private def singular (F : ℕ → ℝ → ℝ) := segment \ ⋃ n, patch F n

private lemma continuousOrder (chain : ∀ n, DerivativeChain F n) (i : ℕ) :
    ContinuousOn (F i) segment :=
  fun x member => (chain (i+1) i (by omega) x member).continuousWithinAt

private lemma intervalConstant (chain : ∀ n, DerivativeChain F n)
    {J : Set ℝ} (interval : J.OrdConnected) (within : J ⊆ segment)
    (i : ℕ) (zero : ∀ z ∈ J, F (i+1) z = 0) {x y : ℝ} (left : x ∈ J) (right : y ∈ J) :
    F i x = F i y := by
  have forward {a b} (first : a ∈ J) (last : b ∈ J) (less : a < b) : F i b = F i a := by
    have inside : Icc a b ⊆ J := interval.out first last
    have derivative (t : ℝ) (member : t ∈ Icc a b) : HasDerivWithinAt (F i) 0 (Icc a b) t := by
      rw [← zero t (inside member)]
      exact (chain (i+1) i (by omega) t (within (inside member))).mono (inside.trans within)
    exact constant_of_derivWithin_zero
      (fun t member => (derivative t member).differentiableWithinAt)
      (fun t member => (derivative t (mem_Icc_of_Ico member)).derivWithin
        (uniqueDiffOn_Icc less t (mem_Icc_of_Ico member))) b (right_mem_Icc.mpr less.le)
  rcases lt_trichotomy x y with less | same | greater
  · exact (forward left right less).symm
  · rw [same]
  · exact forward right left greater

private def stratum (F : ℕ → ℝ → ℝ) (k : ℕ) (c : ℝ) :=
  {x | x ∈ segment ∧ F k x = c ∧ flatFrom F (k+1) x}

private lemma locallyStratified (chain : ∀ n, DerivativeChain F n)
    {x : ℝ} {k : ℕ} {c : ℝ} (member : x ∈ stratum F k c) (regular : x ∉ singular F) :
    x ∈ interior (segmentᶜ ∪ stratum F k c) := by
  obtain ⟨n, near⟩ := mem_iUnion.mp (show x ∈ ⋃ n, patch F n from
    Classical.byContradiction fun missing => regular ⟨member.1, missing⟩)
  obtain ⟨r, positive, fits⟩ := (definition_2_1_12 _ _).mp near
  rw [Real.ball_eq_Ioo] at fits
  let J := segment ∩ Ioo (x-r) (x+r)
  have inside : x ∈ J := ⟨member.1, by constructor <;> linarith⟩
  have uniform (d : ℕ) (large : n ≤ k+1+d) : ∀ y ∈ J, flatFrom F (k+1+d) y := by
    intro y belongs i order
    exact fits belongs.2 belongs.1 i (large.trans order)
  have lower (d : ℕ) (top : ∀ y ∈ J, flatFrom F (k+1+d) y) : ∀ y ∈ J, flatFrom F (k+1) y := by
    induction d with
    | zero => exact top
    | succ d previous =>
      apply previous
      intro y belongs i order
      rcases order.eq_or_lt with equal | greater
      · subst i
        exact (intervalConstant chain (J := J) inferInstance inter_subset_left (k+1+d)
          (fun z hz => top z hz _ le_rfl) belongs inside).trans
          (member.2.2 (k+1+d) (Nat.le_add_right (k+1) d))
      · exact top y belongs i greater
  have zeros := lower n (uniform n (by omega))
  apply mem_interior.mpr
  refine ⟨Ioo (x-r) (x+r), ?_, isOpen_Ioo, inside.2⟩
  intro y belongs
  by_cases onDomain : y ∈ segment
  · have localPoint : y ∈ J := ⟨onDomain, belongs⟩
    exact Or.inr ⟨onDomain, (intervalConstant chain (J := J) inferInstance inter_subset_left k
      (fun z hz => zeros z hz _ le_rfl) localPoint inside).trans member.2.1, zeros y localPoint⟩
  · exact Or.inl onDomain

private lemma topReachesSingular (chain : ∀ n, DerivativeChain F n)
    {J : Set ℝ} (interval : J.OrdConnected) (within : J ⊆ segment)
    (bad : (J ∩ singular F).Nonempty) {y : ℝ} (point : y ∈ J) (regular : y ∉ singular F)
    {i : ℕ} (nonzero : F i y ≠ 0) :
    ∃ z ∈ J ∩ singular F, ∃ k ≥ i, F k z ≠ 0 ∧ flatFrom F (k+1) z := by
  obtain ⟨n, near⟩ := mem_iUnion.mp (show y ∈ ⋃ n, patch F n from
    Classical.byContradiction fun missing => regular ⟨within point, missing⟩)
  have bound : flatFrom F n y := interior_subset near (within point)
  let indices := {j | F j y ≠ 0}
  have finite : indices.Finite := (finite_Iio n).subset
    (fun j value => lt_of_not_ge fun later => value (bound j later))
  obtain ⟨k, value, last⟩ := Set.exists_max_image indices id finite ⟨i, nonzero⟩
  have atTop : y ∈ stratum F k (F k y) := by
    refine ⟨within point, rfl, fun j later => ?_⟩
    by_contra nonzero'
    exact (show k < j from later).not_ge (last j nonzero')
  let S := stratum F k (F k y)
  have closed : IsClosed S := by
    let layer := fun j c => segment ∩ (F j ⁻¹' ({c} : Set ℝ))
    have each (j c) : IsClosed (layer j c) :=
      (continuousOrder chain j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have equality : S = layer k (F k y) ∩ ⋂ j ≥ k+1, layer j 0 := by
      ext z; simp only [S, stratum, flatFrom, layer, mem_inter_iff, mem_iInter, mem_setOf_eq,
        mem_preimage, mem_singleton_iff]; grind
    rw [equality]
    exact (each _ _).inter (isClosed_biInter fun _ _ => each _ _)
  have reaches : ∃ z ∈ J ∩ singular F, z ∈ S := by
    by_contra! misses
    have cover : J ⊆ interior (segmentᶜ ∪ S) ∪ Sᶜ := by
      intro z inside
      by_cases belongs : z ∈ S
      · exact Or.inl (locallyStratified chain belongs fun singularity =>
          misses z ⟨inside, singularity⟩ belongs)
      exact Or.inr belongs
    obtain ⟨x, inside, singularity⟩ := bad
    obtain ⟨z, inJ, nearS, outside⟩ := (isPreconnected_iff_ordConnected.mpr interval) _ _
      isOpen_interior closed.isOpen_compl cover ⟨y, point, locallyStratified chain atTop regular⟩
      ⟨x, inside, misses x ⟨inside, singularity⟩⟩
    exact outside ((interior_subset nearS).resolve_left (not_not.mpr (within inJ)))
  obtain ⟨z, belongs, stratumPoint⟩ := reaches
  exact ⟨z, belongs, k, last i nonzero, fun zero => value (stratumPoint.2.1.symm.trans zero),
    stratumPoint.2.2⟩

private lemma singularPatchImpossible (chain : ∀ n, DerivativeChain F n)
    {U : Set ℝ} (opened : IsOpen U) (interval : U.OrdConnected)
    (bad : (singular F ∩ U).Nonempty) (n : ℕ)
    (tail : ∀ z ∈ singular F ∩ U, flatFrom F n z) : False := by
  obtain ⟨x, singularity, inside⟩ := bad
  apply singularity.2
  refine mem_iUnion.mpr ⟨n, mem_interior.mpr ⟨U, ?_, opened, inside⟩⟩
  intro y belongs onDomain i later
  by_cases irregular : y ∈ singular F
  · exact tail y ⟨irregular, belongs⟩ i later
  by_contra nonzero
  letI := interval
  obtain ⟨z, ⟨⟨_, near⟩, singularZ⟩, k, order, value, _⟩ := topReachesSingular chain
    (J := segment ∩ U) inferInstance inter_subset_left ⟨x, ⟨singularity.1, inside⟩, singularity⟩
    ⟨onDomain, belongs⟩ irregular nonzero
  exact value (tail z ⟨singularZ, near⟩ k (later.trans order))

private lemma noIsolatedSingularity (chain : ∀ n, DerivativeChain F n) :
    singular F ⊆ derivedSet (singular F) := by
  intro x bad
  rw [definition_2_1_17]
  intro r positive
  by_contra! isolated
  let U := Ioo (x-r) (x+r)
  have center : x ∈ U := ⟨by linarith, by linarith⟩
  have only (z : ℝ) (singularity : z ∈ singular F) (near : z ∈ U) : z = x := by
    by_contra different
    exact (isolated z singularity different).not_gt
      (show z ∈ ball x r by rw [Real.ball_eq_Ioo]; exact near)
  have all : ∃ n, flatFrom F n x := by
    by_cases zero : ∀ i, F i x = 0
    · exact ⟨0, fun i _ => zero i⟩
    obtain ⟨i, value⟩ := not_forall.mp zero
    have continuous := continuousOrder chain i x bad.1
    have neighborhood : ∀ᶠ y in 𝓝[segment] x, F i y ≠ 0 :=
      continuous.eventually (isOpen_ne.mem_nhds value)
    obtain ⟨V, opened, contains, nonzero⟩ := mem_nhdsWithin.mp neighborhood
    obtain ⟨δ, large, fits⟩ := Metric.isOpen_iff.mp (opened.inter isOpen_Ioo) x ⟨contains, center⟩
    have accumulation : x ∈ derivedSet segment := (uniqueDiffOn_Icc_zero_one x bad.1).accPt
    obtain ⟨y, domain, different, near⟩ := (definition_2_1_17 _ _).mp accumulation δ large
    obtain ⟨inV, inU⟩ := fits near
    have regular : y ∉ singular F := fun singularity => different (only _ singularity inU)
    obtain ⟨z, ⟨⟨_, localZ⟩, singularity⟩, k, _, _, flat⟩ := topReachesSingular chain
      (J := segment ∩ U) inferInstance inter_subset_left ⟨x, ⟨bad.1, center⟩, bad⟩
      ⟨domain, inU⟩ regular (i := i) (nonzero ⟨inV, domain⟩)
    exact ⟨k+1, only _ singularity localZ ▸ flat⟩
  obtain ⟨n, tail⟩ := all
  exact singularPatchImpossible chain (U := U) isOpen_Ioo inferInstance ⟨x, bad, center⟩ n
    (fun z member => (only z member.1 member.2).symm ▸ tail)

theorem exercise_2_5_18_pointwise (F : ℕ → ℝ → ℝ) (chain : ∀ n, DerivativeChain F n)
    (flat : ∀ x ∈ segment, ∃ n, F n x = 0) :
    ∃ n : ℕ, ∃ c : ℕ → ℝ, ∀ x ∈ segment, F 0 x = ∑ i ∈ Finset.range n, c i * x^i := by
  have cover : segment ⊆ ⋃ n, patch F n := by
    intro x onDomain
    by_contra missing
    have closed : IsClosed (singular F) :=
      isClosed_Icc.inter (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl
    letI : CompleteSpace (singular F) := proposition_2_2_6 closed
    letI : Nonempty (singular F) := ⟨⟨x, onDomain, missing⟩⟩
    let zeros := fun n => {z : singular F | F n z = 0}
    have each (n) : IsClosed (zeros n) := by
      have continuous := (continuousOrder chain n).mono
        (show singular F ⊆ segment from fun _ member => member.1)
      exact isClosed_eq (continuousOn_iff_continuous_restrict.mp continuous) continuous_const
    obtain ⟨n, z, inside⟩ := nonempty_interior_of_iUnion_of_closed each
      (eq_univ_of_forall fun z => mem_iUnion.mpr (flat z z.property.1))
    obtain ⟨V, opened, equality⟩ := (theorem_2_2_2_i _).mp (isOpen_interior (s := zeros n))
    rw [← equality] at inside
    obtain ⟨r, positive, fits⟩ := Metric.isOpen_iff.mp opened z inside
    rw [Real.ball_eq_Ioo] at fits
    let U := Ioo (z.val-r) (z.val+r)
    let S := singular F ∩ U
    have perfect : S ⊆ derivedSet S := by
      intro y member
      obtain ⟨δ, large, contained⟩ := Metric.isOpen_iff.mp (show IsOpen U from isOpen_Ioo) y member.2
      rw [definition_2_1_17]
      intro ε pos
      obtain ⟨w, bad, different, near⟩ := (definition_2_1_17 _ _).mp
        (noIsolatedSingularity chain member.1) _ (lt_min large pos)
      exact ⟨w, ⟨bad, contained (lt_min_iff.mp near).1⟩, different, (lt_min_iff.mp near).2⟩
    have all (i : ℕ) (later : n ≤ i) : ∀ y ∈ S, F i y = 0 := by
      induction i, later using Nat.le_induction with
      | base =>
        intro y member
        change (⟨y, member.1⟩ : singular F) ∈ zeros n
        apply interior_subset
        rw [← equality]
        exact fits member.2
      | succ i _ previous =>
        intro y member
        have unique : UniqueDiffWithinAt ℝ S y := (mem_derivedSet.mp (perfect member)).uniqueDiffWithinAt
        have zeroDerivative : HasDerivWithinAt (F i) 0 S y :=
          (hasDerivWithinAt_const y S (0 : ℝ)).congr_of_mem previous member
        have derivative := (chain (i+1) i (by omega) y member.1.1).mono
          (show S ⊆ segment from fun _ h => h.1.1)
        exact (derivative.derivWithin unique).symm.trans (zeroDerivative.derivWithin unique)
    exact singularPatchImpossible chain (U := U) isOpen_Ioo inferInstance
      ⟨z, z.property, by constructor <;> linarith⟩ n (fun y member i later => all i later y member)
  have mono : Monotone (patch F) := fun _ _ order =>
    interior_mono fun _ localZero member i later => localZero member i (order.trans later)
  obtain ⟨n, bound⟩ := isCompact_Icc.elim_directed_cover (patch F)
    (fun _ => isOpen_interior) cover mono.directed_le
  exact ⟨n, exercise_2_5_18_uniform n F (chain n)
    (fun x member => interior_subset (bound member) member n le_rfl)⟩
abbrev PointwiseVanishingDerivativePolynomial := exercise_2_5_18_pointwise
end Vasudeva.MetricSpaces.Chapter02
