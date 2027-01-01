import Kinsey.TopologyOfSurfaces.Chapter08.Realization
import Kinsey.TopologyOfSurfaces.Chapter08.Contiguity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.UnitInterval

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter07 Frame Set MeasureTheory
noncomputable section

theorem p180_l05_counterexample :
    Measure.dirac (0 : ℝ) {t | (fun _ : ℝ => t) 0 ∈ ({0,1} : Set ℝ)} = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Continuous (fun _ : ℝ => t) ∧
      MapsTo (fun _ : ℝ => t) (Icc 0 1) (Icc 0 1)) :=
  ⟨Measure.dirac_apply_of_mem (by simp),fun _ h => ⟨continuous_const,fun _ _ => h⟩⟩
abbrev ConcentrateOnConstantEndpoint := p180_l05_counterexample

-- No single point is hit with positive probability: added because of Errata Kinsey-041.
theorem p180_l05_corrected {Ω S T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → S → T) (v : S) (V : Set T) (hV : V.Countable)
    (h : ∀ y, μ {ω | f ω v = y} = 0) : μ {ω | f ω v ∈ V} = 0 := by
  rw [show {ω | f ω v ∈ V} = ⋃ y ∈ V, {ω | f ω v = y} by ext; simp]
  exact (measure_biUnion_null_iff hV).mpr fun y _ => h y
abbrev AtomlessImageMissesVertices := @p180_l05_corrected

theorem p181_l23 {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    (s : Set E) (f : E → Y) (hf : ContinuousOn f (convexHull ℝ s)) :
    IsPreconnected (f '' convexHull ℝ s) ∧ f '' s ⊆ f '' convexHull ℝ s :=
  ⟨(convex_convexHull ℝ s).isPreconnected.image f hf,image_mono (subset_convexHull _ _)⟩
abbrev ImageJoinsVertexValues := @p181_l23

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def definition_8_13 {S T : Graded} (u v : X → Y) (a b : Action S T) :=
  definition_7_11 u S T a.m ∧ definition_7_11 v S T b.m ∧
    ∃ F : X × unitInterval → Y, ∃ A : Action (ProductCellChains S) T,
      definition_7_11 F (ProductCellChains S) T A.m ∧
      (∀ x, F (x,0) = u x ∧ F (x,1) = v x) ∧
      ∀ k z, A.m k (lower S k z) = a.m k z ∧ A.m k (upper S k z) = b.m k z
abbrev ChainFunctionHomotopy := @definition_8_13

variable [CompactSpace Y]
  {K : Frame X} {L : Frame Y} {g h : K.V → L.V} {f : X → Y}

theorem theorem_8_16 (p : Approximates K.support L.support f g)
    (q : Approximates K.support L.support f h) {u v : X → Y}
    (hu : p157_l14 K.support L.support u g) (hv : p157_l14 K.support L.support v h) :
    ChainFunctionHomotopy u v (Morph.vertex p.2.1).action (Morph.vertex q.2.1).action := by
  let a := fun z : X × unitInterval => fun i =>
    (1 - (z.2 : ℝ)) * L.w (u z.1) i + (z.2 : ℝ) * L.w (v z.1) i
  have get (z : X × unitInterval) : ∃ y, L.w y = a z := by
    refine L.fill (f z.1) _ (fun i => add_nonneg
      (mul_nonneg (sub_nonneg.mpr z.2.property.2) (L.nn _ _))
      (mul_nonneg z.2.property.1 (L.nn _ _))) ?_ ?_
    · unfold a
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,L.total,L.total]
      ring
    · intro i hi
      by_contra hnot
      have no : i ∉ L.support.face (f z.1) := fun he => hnot ((L.mem_active _ _).mp he)
      have first : L.w (u z.1) i = 0 := by
        apply le_antisymm _ (L.nn _ _)
        apply le_of_not_gt
        intro e
        apply no
        apply p182_l11 p
        rw [← (p157_l15 _ _ hu).1]
        exact (L.mem_active _ _).mpr e
      have second : L.w (v z.1) i = 0 := by
        apply le_antisymm _ (L.nn _ _)
        apply le_of_not_gt
        intro e
        apply no
        apply p182_l11 q
        rw [← (p157_l15 _ _ hv).1]
        exact (L.mem_active _ _).mpr e
      simp [a,first,second] at hi
  choose F hF using get
  obtain ⟨A,hA⟩ := theorem_8_16_chains p q
  refine ⟨⟨hu.1,(Morph.vertex p.2.1).action.comm⟩,⟨hv.1,(Morph.vertex q.2.1).action.comm⟩,
    F,A,⟨?_,A.comm⟩,?_,hA⟩
  · apply ((continuous_pi L.cont).isClosedEmbedding L.inj).isEmbedding.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    simp only [Function.comp_apply,hF,a]
    have t : Continuous (fun z : X × unitInterval => (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub t).mul ((L.cont i).comp (hu.1.comp continuous_fst))).add
      (t.mul ((L.cont i).comp (hv.1.comp continuous_fst)))
  · intro x
    constructor <;> apply L.inj <;> rw [hF] <;> funext i <;> simp [a]
abbrev ApproximantsChainHomotopic := @theorem_8_16

theorem p187_l20 (p : Approximates K.support L.support f g)
    (q : Approximates K.support L.support f h) :
    ∃ u v : X → Y, p157_l14 K.support L.support u g ∧ p157_l14 K.support L.support v h ∧
      ChainFunctionHomotopy u v (Morph.vertex p.2.1).action (Morph.vertex q.2.1).action := by
  obtain ⟨u,hu,_⟩ := p181_l21 (K := K) (L := L) p.2.1
  obtain ⟨v,hv,_⟩ := p181_l21 (K := K) (L := L) q.2.1
  exact ⟨u,v,hu,hv,theorem_8_16 p q hu hv⟩
abbrev RealizedHomotopyWithCylinderAction := @p187_l20

end
end Kinsey.TopologyOfSurfaces.Chapter08
