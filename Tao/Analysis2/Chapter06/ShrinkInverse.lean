import Tao.Analysis2.Chapter06.NonsingularSet
import Tao.Analysis2.Chapter06.InverseFunction

/-! Exercise 6.7.4 (PDF 153). Shrink any given inverse pair.
On the nonsingular part of the source, apply the inverse theorem
at each point. The local inverses agree with the given inverse
there. Its derivative is thus the inverse derivative field
evaluated at the corresponding preimage. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] {E U V W : Set (RowVector n)} {x : RowVector n}
variable {f g L : RowVector n → RowVector n} {A : RowVector n → RowVector n → RowVector n}

theorem InverseNeighborhoods.restrict (h : InverseNeighborhoods E f x U V g)
    (hw : IsOpen W) (hs : W ⊆ U) (hx : x ∈ W) (ho : IsOpen (f '' W)) :
    InverseNeighborhoods E f x W (f '' W) g := by
  have hu : MapsTo g (f '' W) W := by
    rintro _ ⟨y,hy,rfl⟩
    rwa [h.inverse.1 (hs hy)]
  have hv : f '' W ⊆ V := fun _ ⟨_,hy,he⟩ => he ▸ h.bijection.1 (hs hy)
  exact ⟨hw,ho,hs.trans h.subset,hx,mem_image_of_mem _ hx,
    (h.bijection.2.1.mono hs).bijOn_image,hu,
    ⟨fun _ hy => h.inverse.1 (hs hy),fun _ hy => h.inverse.2 (hv hy)⟩⟩

theorem p153_l44 (h : InverseNeighborhoods E f x U V g) (ha : DerivativeField U f A)
    (hb : ∀ t ∈ U, Bijective (A t)) (y : RowVector n) (hy : y ∈ V) :
    HasTotalDerivative V g y (invFun (A (g y))) := by
  have hu := h.mapsBack hy
  obtain ⟨W,Y,k,hk,hd⟩ := theorem_6_7_2 h.source ((continuousDerivativeField h.source).mpr
    ⟨A,ha⟩) hu (ha.derivative _ hu) (hb _ hu)
  have he : EqOn k g Y := by
    intro z hz
    have ht := h.inverse.1 (hk.subset (hk.mapsBack hz))
    rwa [hk.inverse.2 hz,eq_comm] at ht
  have ht := transferTotalDerivative hd he
  rw [h.inverse.2 hy] at ht
  have hv := hk.value
  rw [h.inverse.2 hy] at hv
  exact derivativeInterior (by rwa [hk.target.interior_eq]) ht (by rwa [h.target.interior_eq])

abbrev InverseDerivativeOnTarget := @p153_l44

theorem inverseField (h : InverseNeighborhoods E f x U V g) (ha : DerivativeField U f A)
    (hb : ∀ t ∈ U, Bijective (A t)) :
    DerivativeField V g (fun y => invFun (A (g y))) := by
  have hd := p153_l44 h ha hb
  have hc : ContinuousOn g V := fun y hy => continuousWithinDerivative (hd y hy)
  exact ⟨h.target,hd,fun v => (p153_l45 ha hb v).comp hc h.mapsBack⟩

theorem exercise_6_7_4 (ho : IsOpen E) (hf : ContinuouslyDifferentiable E f)
    (hd : HasTotalDerivative E f x L) (hb : Bijective L)
    (h : InverseNeighborhoods E f x U V g) :
    ∃ W Y, W ⊆ U ∧ Y ⊆ V ∧ InverseNeighborhoods E f x W Y g ∧
      (∀ t ∈ W, ∃ T, HasTotalDerivative E f t T ∧ Bijective T ∧
        HasTotalDerivative Y g (f t) (invFun T)) ∧
      (∀ y ∈ Y, ∃ K, HasTotalDerivative Y g y K) ∧ ContinuouslyDifferentiable Y g := by
  obtain ⟨A,hA⟩ := (continuousDerivativeField ho).mp hf
  have he : A x = L := lemma_6_2_4 (by rw [ho.interior_eq]; exact hd.1)
    (hA.derivative _ hd.1) hd
  let W := {t | t ∈ U ∧ Bijective (A t)}
  have hw : IsOpen W := p153_l43 (hA.restrict h.source h.subset)
  have hs : W ⊆ U := fun _ ht => ht.1
  have hx : x ∈ W := ⟨h.point,by rwa [he]⟩
  have ha := hA.restrict hw (hs.trans h.subset)
  have hv : IsOpen (f '' W) := openImage hw ((continuousDerivativeField hw).mpr ⟨A,ha⟩)
    (fun t ht => ⟨A t,ha.derivative t ht,ht.2⟩) hw (Subset.rfl)
  have hi := h.restrict hw hs hx hv
  have hk := inverseField hi ha (fun _ ht => ht.2)
  refine ⟨W,f '' W,hs,(image_mono hs).trans h.bijection.1.image_subset,hi,fun t ht => ?_,
    fun y hy => ⟨_,hk.derivative y hy⟩,(continuousDerivativeField hv).mpr ⟨_,hk⟩⟩
  have hu := hk.derivative (f t) (mem_image_of_mem f ht)
  rw [hi.inverse.1 ht] at hu
  exact ⟨A t,hA.derivative _ (hi.subset ht),ht.2,hu⟩

abbrev ContinuouslyDifferentiableLocalInverse := @exercise_6_7_4

end

end Tao.Analysis2.Chapter06
