import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Wilansky.TopologyForAnalysis.Chapter14.FineCompleteness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology Chapter04 Chapter10 Chapter12
open scoped Uniformity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem commonTranslations (shift : G → G ≃ₜ G) (fixed : ∀ x, shift x 1 = x)
    (control : ∀ f : C(G,ℝ), f ∈ BoundedContinuousFunctions G → ∃ V ∈ 𝓝 (1 : G),
      ∀ x h, h ∈ V → dist (f x) (f (shift x h)) < 1)
    (unbounded : ¬ Pseudocompact G) (U : ℕ → Set G) (near : ∀ n, U n ∈ 𝓝 1) :
    (⋂ n, U n) ∈ 𝓝 1 := by
  haveI := theorem_12_1_4_regular (G := G)
  obtain ⟨O,opened,inhabited,discrete,apart⟩ := problem_10_2_110 unbounded
  choose x hit using inhabited
  let W (n : ℕ) := shift (x n) ⁻¹' O n
  have around (n : ℕ) : W n ∈ 𝓝 1 :=
    (shift (x n)).continuous.continuousAt.preimage_mem_nhds
      ((opened n).mem_nhds (by rw [fixed]; exact hit n))
  -- The nth peak controls both the nth test and entry into the next patch.
  have shrink (n : ℕ) : ∃ V : Set G, IsOpen V ∧ x n ∈ V ∧ V ⊆ O n ∧
      ∀ h, shift (x n) h ∈ V → h ∈ U n ∩ W (n+1) := by
    obtain ⟨V,inside,good,member⟩ := mem_nhds_iff.mp (inter_mem (near n) (around (n+1)))
    refine ⟨O n ∩ shift (x n) '' V,(opened n).inter ((shift _).isOpenMap _ good),
      ⟨hit n,1,member,fixed _⟩,inter_subset_left,?_⟩
    rintro h ⟨_,k,hk,equal⟩
    have same : k = h := (shift (x n)).injective equal
    exact inside (same ▸ hk)
  choose V good member inside step using shrink
  obtain ⟨b,peak,supported,bounds⟩ := p212_l12 good member
  have finite : LocallyFinite (fun n => Function.support (b n)) :=
    (discreteFinite discrete).subset (fun n => (supported n).trans (inside n))
  let f : C(G,ℝ) := ⟨fun y => ∑ᶠ n, b n y,
    continuous_finsum (f := fun n y => b n y) (fun n => (b n).continuous) finite⟩
  have value (n : ℕ) (y : G) (hy : y ∈ O n) : f y = b n y := by
    change (∑ᶠ i, b i y) = b n y
    apply finsum_eq_single _ n
    intro i different
    exact Classical.byContradiction fun active =>
      disjoint_left.mp (apart different) (inside i (supported i active)) hy
  have bounded (y : G) : f y ∈ Icc (0 : ℝ) 1 := by
    by_cases existsPatch : ∃ n, y ∈ O n
    · obtain ⟨n,hy⟩ := existsPatch
      rw [value n y hy]
      exact bounds n y
    have zero : f y = 0 := by
      change (∑ᶠ i, b i y) = 0
      apply finsum_eq_zero_of_forall_eq_zero
      exact fun n => Classical.byContradiction fun active =>
        existsPatch ⟨n,inside n (supported n active)⟩
    simp [zero]
  obtain ⟨A,small,close⟩ := control f
    ⟨⟨1,by rintro _ ⟨y,rfl⟩; exact (bounded y).2⟩,
      ⟨0,by rintro _ ⟨y,rfl⟩; exact (bounded y).1⟩⟩
  refine mem_of_superset (inter_mem small (around 0)) ?_
  intro h hh
  have advance (n : ℕ) (here : h ∈ W n) : h ∈ U n ∩ W (n+1) := by
    apply step n h
    apply supported n
    intro zero
    have estimate := close (x n) h hh.1
    rw [value n (x n) (hit n),peak n,value n (shift (x n) h) here,zero] at estimate
    norm_num at estimate
  have stays (n : ℕ) : h ∈ W n := by
    induction n with
    | zero => exact hh.2
    | succ n ih => exact (advance n ih).2
  exact mem_iInter.mpr fun n => (advance n (stays n)).1

theorem groupTestDichotomy {u : UniformSpace G} (side : u = LeftStructure G ∨ u = RightStructure G)
    (tests : BoundedRealUniform G u) (unbounded : ¬ Pseudocompact G) :
    ∀ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 1) → (⋂ n, U n) ∈ 𝓝 1 := by
  rcases side with rfl | rfl
  · refine commonTranslations Homeomorph.mulLeft mul_one ?_ unbounded
    intro f bounded
    obtain ⟨V,near,control⟩ := ((theorem_12_1_1 (G := G)).1.tendsto_iff
      Metric.uniformity_basis_dist).mp (tests.2 f bounded) 1 zero_lt_one
    refine ⟨V,near,fun x h hit => control (x,x*h) ?_⟩
    change x⁻¹ * (x*h) ∈ V
    simpa using hit
  · refine commonTranslations Homeomorph.mulRight one_mul ?_ unbounded
    intro f bounded
    obtain ⟨V,near,control⟩ := ((problem_12_1_18_a (G := G)).tendsto_iff
      Metric.uniformity_basis_dist).mp (tests.2 f bounded) 1 zero_lt_one
    refine ⟨V,near,fun x h hit => control (x,h*x) ?_⟩
    change h*x*x⁻¹ ∈ V
    simpa using hit

theorem p339_l14 {u : UniformSpace G} (side : u = LeftStructure G ∨ u = RightStructure G)
    (tests : BoundedRealUniform G u) : RealUniform G u := by
  refine ⟨tests.1,fun f => ?_⟩
  by_cases bounded : Pseudocompact G
  · exact tests.2 f (bounded f)
  have common := groupTestDichotomy side tests bounded
  have meet (R : ℕ → Set (G × G)) (near : ∀ n, R n ∈ 𝓤[u]) : (⋂ n, R n) ∈ 𝓤[u] := by
    rcases side with rfl | rfl
    · choose V atOne inside using fun n => (theorem_12_1_1 (G := G)).1.mem_iff.mp (near n)
      refine theorem_12_1_1.1.mem_iff.mpr ⟨_,common V atOne,?_⟩
      exact fun _ h => mem_iInter.mpr fun n => inside n (mem_iInter.mp h n)
    · choose V atOne inside using fun n => (problem_12_1_18_a (G := G)).mem_iff.mp (near n)
      refine problem_12_1_18_a.mem_iff.mpr ⟨_,common V atOne,?_⟩
      exact fun _ h => mem_iInter.mpr fun n => inside n (mem_iInter.mp h n)
  let clip (n : ℕ) : C(G,ℝ) := ⟨fun x => max (-(n : ℝ)) (min (n : ℝ) (f x)),
    continuous_const.max (continuous_const.min f.continuous)⟩
  have uniform (n : ℕ) : UniformContinuous[u,inferInstance] (clip n) := by
    apply tests.2
    constructor
    · refine ⟨n,?_⟩
      rintro _ ⟨x,rfl⟩
      exact max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)
    · exact ⟨-(n : ℝ),by rintro _ ⟨x,rfl⟩; exact le_max_left _ _⟩
  apply Metric.uniformity_basis_dist.tendsto_right_iff.mpr
  intro ε positive
  let R (n : ℕ) := {p : G × G | dist (clip n p.1) (clip n p.2) < ε}
  have near (n : ℕ) : R n ∈ 𝓤[u] :=
    Metric.uniformity_basis_dist.tendsto_right_iff.mp (uniform n) ε positive
  refine mem_of_superset (meet R near) ?_
  rintro ⟨x,y⟩ hit
  obtain ⟨n,large⟩ := exists_nat_gt (max |f x| |f y|)
  have same (z : G) (small : |f z| < n) : clip n z = f z := by
    change max _ (min _ _) = _
    rw [min_eq_right (abs_lt.mp small).2.le,max_eq_right (abs_lt.mp small).1.le]
  have bound : dist (clip n x) (clip n y) < ε := mem_iInter.mp hit n
  rw [same x (max_lt_iff.mp large).1,same y (max_lt_iff.mp large).2] at bound
  exact bound
abbrev BoundedRealTestsSufficeForEitherGroupUniformity := @p339_l14

end Wilansky.TopologyForAnalysis.Chapter14
