import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionTheorem
import Zorich.MathematicalAnalysis2.Chapter10.OperatorInverseDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z] [CompleteSpace Y]
variable {p : X × Y} {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 116:39–45. Center the construction at a new zero q and
-- restrict the translated expansion to a box inside W. The
-- partial derivative in y is continuous at q by the extension's
-- hypothesis. Continuity of the full derivative at q is unnecessary.
private theorem implicitGraphAtNearbyZero (data : ImplicitHypotheses p α β F D)
    {q : X × Y} (inside : q ∈ implicitRectangle p α β) (zero : F q = 0)
    (continuous : ContinuousAt F q)
    (partialContinuous : ContinuousAt (fun z => secondPartialOperator (D z)) q)
    (invertible : secondPartialOperator (D q) ∈ invertibleOperators K Y Z) :
    ∃ r > 0, ImplicitGraph q r r F := by
  have domain : IsOpen (implicitRectangle p α β) := isOpen_ball.prod isOpen_ball
  obtain ⟨r, positive, subset⟩ := Metric.isOpen_iff.mp domain q inside
  have translated := data.translated q
  have shift : ContinuousAt (fun z => q + z) 0 := continuousAt_const.add continuousAt_id
  have equation : q + 0 = q := add_zero _
  have localData : ImplicitIterationData r r (translateImplicit q F) (translateImplicit q D) := by
    refine ⟨positive, positive, by simp [translateImplicit, zero], ?_, ?_, ?_, ?_⟩
    · exact ContinuousAt.comp (g := F) (f := fun z => q + z)
        (show ContinuousAt F (q + 0) by rwa [equation]) shift
    · have box : implicitRectangle (0 : X × Y) r r ⊆ implicitRectangle (p - q) α β := by
        intro z hz
        apply (implicitRectangleTranslated q z).mpr
        apply subset
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
        obtain ⟨first, second⟩ := hz
        change z.1 ∈ ball (0 : X) r at first
        change z.2 ∈ ball (0 : Y) r at second
        rw [mem_ball, dist_zero_right] at first second
        exact max_lt first second
      intro z member
      obtain ⟨_, remainder, expansion, small⟩ := translated.derivative z (box member)
      have openBox : IsOpen (implicitRectangle (0 : X × Y) r r) := isOpen_ball.prod isOpen_ball
      refine ⟨openBox.interior_eq.symm ▸ member, remainder, ?_, ?_⟩
      · exact fun h insideBox => expansion h (box insideBox)
      · exact small.mono (nhdsWithin_mono _ (fun h allowed => ⟨allowed.1, box allowed.2⟩))
    · exact ContinuousAt.comp (g := fun z => secondPartialOperator (D z)) (f := fun z => q + z)
        (show ContinuousAt (fun z => secondPartialOperator (D z)) (q + 0) by rwa [equation]) shift
    · rw [translateImplicit, equation]
      exact invertible
  have centered := implicitGraphAtOriginOfContinuousPartial localData
  have restore : translateImplicit (-q) (translateImplicit q F) = F := by
    funext z
    simp [translateImplicit]
  exact ⟨r, positive, by simpa only [restore, zero_sub, neg_neg] using centered.translated (-q)⟩

-- PDF 116:25–46. The nearby graph points have invertible
-- second partials by §10.3 Example 6. Compare their local
-- solutions with the original graph on a common neighborhood.
theorem extension_10_7_1 (data : ImplicitHypotheses p α β F D)
    {W : Set (X × Y)} (around : W ∈ 𝓝 p) (continuous : ContinuousOn F W)
    (partialContinuous : ContinuousOn (fun q => secondPartialOperator (D q)) W)
    {U : Set X} {V : Set Y} {f : X → Y} (first : U ∈ 𝓝 p.1) (second : V ∈ 𝓝 p.2)
    (subset : U ×ˢ V ⊆ implicitRectangle p α β)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1) :
    ∀ᶠ x in 𝓝 p.1, ContinuousAt f x := by
  have regular := data.secondPartialContinuous.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators data.invertible))
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
  have along : Tendsto (fun x => (x, f x)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds into
  filter_upwards [interior_mem_nhds.mpr first, into (interior_mem_nhds.mpr second),
    along (interior_mem_nhds.mpr around), along regular] with x hx hy nearby invertible
  have hx' := interior_subset hx
  have hy' : f x ∈ V := interior_subset hy
  have zero := (graph x hx' (f x) hy').mpr rfl
  have neighborhood : W ∈ 𝓝 (x, f x) := mem_interior_iff_mem_nhds.mp nearby
  obtain ⟨_, _, A, a, B, b, g, maps, _, newGraph, center, localContinuity⟩ :=
    implicitGraphAtNearbyZero data (subset (show (x, f x) ∈ U ×ˢ V from ⟨hx', hy'⟩)) zero
      (continuous.continuousAt neighborhood) (partialContinuous.continuousAt neighborhood) invertible
  have atPoint : ContinuousAt g x := localContinuity
  have close : V ∈ 𝓝 (g x) := by
    rw [← show f x = g x from center]
    exact mem_interior_iff_mem_nhds.mp hy
  have agreement : g =ᶠ[𝓝 x] f := by
    filter_upwards [a, mem_interior_iff_mem_nhds.mp hx, atPoint.preimage_mem_nhds close]
      with t ha hu hv
    exact (graph t hu (g t) hv).mp ((newGraph t ha (g t) (maps ha)).mpr rfl)
  exact atPoint.congr_of_eventuallyEq agreement.symm

abbrev ImplicitFunctionContinuousNearCenter := @extension_10_7_1

end Zorich.MathematicalAnalysis2.Chapter10
