import Tao.Analysis2.Chapter06.NormalizedMap
import Tao.Analysis2.Chapter06.InverseSequence

/-! Undo the three reductions of Theorem 6.7.2 (PDF 150–151).
First transform the target by the original derivative L, then
translate the source, then translate the target. Each inverse
identity is checked on its own domain. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] {E U V : Set (RowVector n)} {x : RowVector n}
variable {f g L K : RowVector n → RowVector n}

theorem p151_l05 (hL : LinearTransformation L) (hb : Bijective L) (ho : IsOpen V) :
    L '' V = invFun L ⁻¹' V ∧ IsOpen (L '' V) := by
  have he : L '' V = invFun L ⁻¹' V := by
    ext t
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact show invFun L (L y) ∈ V by rwa [leftInverse_invFun hb.1 y]
    · exact fun h => ⟨_,h,rightInverse_invFun hb.2 _⟩
  exact ⟨he,he.symm ▸ ho.preimage (exercise_6_1_4 (lemma_6_7_1 hL hb)).2⟩

abbrev LinearImageOpen := @p151_l05

theorem p151_l08 (hL : LinearTransformation L) (hb : Bijective L)
    (h : InverseNeighborhoods E (invFun L ∘ f) x U V g)
    (hd : HasTotalDerivative V g (invFun L (f x)) id) :
    InverseNeighborhoods E f x U (L '' V) (g ∘ invFun L) ∧
    HasTotalDerivative (L '' V) (g ∘ invFun L) (f x) (invFun L) := by
  obtain ⟨he,ho⟩ := p151_l05 hL hb h.target
  rw [he] at ho ⊢
  have hu : MapsTo f U (invFun L ⁻¹' V) := fun _ hy => h.bijection.1 hy
  have hv : MapsTo (g ∘ invFun L) (invFun L ⁻¹' V) U := fun _ hy => h.mapsBack hy
  have hi : InvOn (g ∘ invFun L) f U (invFun L ⁻¹' V) := by
    refine ⟨fun _ hy => h.inverse.1 hy,fun t ht => ?_⟩
    exact (rightInverse_invFun hb.2).injective (h.inverse.2 ht)
  have hx : f x ∈ interior (invFun L ⁻¹' V) := by rw [ho.interior_eq]; exact h.value
  have hk := lemma_6_7_1 hL hb
  have hl := totalDerivativeOfLinear hk (interior_subset hx) (interiorAccumulation hx)
  refine ⟨⟨h.source,ho,h.subset,h.point,h.value,hi.bijOn hu hv,hv,hi⟩,?_⟩
  exact relativeChain (show MapsTo (invFun L) (invFun L ⁻¹' V) V from fun _ ht => ht) hl hd

abbrev UndoLinearNormalization := @p151_l08

theorem p150_l30_inverse (h : InverseNeighborhoods (translateDomain E x)
    (fun y => f (x+y)) 0 U V g) (hd : HasTotalDerivative V g (f x) K) :
    InverseNeighborhoods E f x ((fun z => z-x) ⁻¹' U) V (fun y => x+g y) ∧
    HasTotalDerivative V (fun y => x+g y) (f x) K := by
  let W := (fun z => z-x) ⁻¹' U
  have hw : IsOpen W := h.source.preimage (by fun_prop : Continuous (fun z => z-x))
  have hs : W ⊆ E := fun z hz => by
    have he : x+(z-x) ∈ E := h.subset hz
    simpa using he
  have hx : x ∈ W := by simpa [W] using h.point
  have hu : MapsTo f W V := fun z hz => by
    have he : f (x+(z-x)) ∈ V := h.bijection.1 hz
    simpa using he
  have hv : MapsTo (fun y => x+g y) V W := fun y hy => by simpa [W] using h.mapsBack hy
  have hi : InvOn (fun y => x+g y) f W V := by
    refine ⟨fun z hz => ?_,fun _ hy => h.inverse.2 hy⟩
    have he : g (f (x+(z-x))) = z-x := h.inverse.1 hz
    simpa using congrArg (fun t => x+t) he
  refine ⟨⟨hw,h.target,hs,hx,hu hx,hi.bijOn hu hv,hv,hi⟩,?_⟩
  exact translatedOutput (by rw [h.target.interior_eq]; exact hu hx) hd x

abbrev UndoSourceTranslation := @p150_l30_inverse

theorem p150_l25_inverse (h : InverseNeighborhoods E (centerOutput f x) x U V g)
    (hd : HasTotalDerivative V g 0 K) :
    InverseNeighborhoods E f x U ((fun z => z-f x) ⁻¹' V) (fun y => g (y-f x)) ∧
    HasTotalDerivative ((fun z => z-f x) ⁻¹' V) (fun y => g (y-f x)) (f x) K := by
  let W := (fun z => z-f x) ⁻¹' V
  have hw : IsOpen W := h.target.preimage (by fun_prop : Continuous (fun z => z-f x))
  have hu : MapsTo f U W := fun _ hy => h.bijection.1 hy
  have hv : MapsTo (fun y => g (y-f x)) W U := fun _ hy => h.mapsBack hy
  have hi : InvOn (fun y => g (y-f x)) f U W := by
    refine ⟨fun _ hy => h.inverse.1 hy,fun z hz => ?_⟩
    have he : f (g (z-f x)) - f x = z-f x := h.inverse.2 hz
    exact sub_left_inj.mp he
  refine ⟨⟨h.source,hw,h.subset,h.point,hu h.point,hi.bijOn hu hv,hv,hi⟩,?_⟩
  have hx : f x ∈ interior W := by rw [hw.interior_eq]; exact hu h.point
  have ht := shiftedOutput hx (derivativeIdentity hx) (f x)
  have he : HasTotalDerivative V g (f x - f x) K := by rwa [sub_self]
  exact relativeChain (show MapsTo (fun z => z-f x) W V from fun _ hz => hz) ht he

abbrev UndoTargetTranslation := @p150_l25_inverse

end

end Tao.Analysis2.Chapter06
