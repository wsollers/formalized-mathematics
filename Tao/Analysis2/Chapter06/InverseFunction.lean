import Tao.Analysis2.Chapter06.RestoreInverse

/-! Theorem 6.7.2 and Exercise 6.7.3. Apply the special case
at the origin with identity derivative and undo the reductions.
For the open map assertion, apply the local theorem to the
given open set at each of its points. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] {E : Set (RowVector n)} {x : RowVector n}
variable {f L : RowVector n → RowVector n}

theorem theorem_6_7_2 (ho : IsOpen E) (hf : ContinuouslyDifferentiable E f)
    (hx : x ∈ E) (hd : HasTotalDerivative E f x L) (hb : Bijective L) :
    ∃ U V g, InverseNeighborhoods E f x U V g ∧ HasTotalDerivative V g (f x) (invFun L) := by
  obtain ⟨A,hA⟩ := (continuousDerivativeField ho).mp hf
  obtain ⟨h,_,hz,ht⟩ := p150_l37 hA hx hd hb
  obtain ⟨U,V,g,hi,hg⟩ := p151_l11 h hz ht
  have he : normalizeMap f L x = invFun L ∘ centerBoth f x := rfl
  rw [he] at hi
  rw [he,Function.comp_apply] at hz
  obtain ⟨h₁,d₁⟩ := p151_l08 hd.2.2.1 hb hi (by rw [hz]; exact hg)
  have hy : centerBoth f x 0 = centerOutput f x x := by simp [centerBoth,p150_l28]
  rw [hy] at d₁
  obtain ⟨h₂,d₂⟩ := p150_l30_inverse (f := centerOutput f x) h₁ d₁
  rw [(p150_l25 hA x).2] at d₂
  exact ⟨_,_,_,p150_l25_inverse h₂ d₂⟩

abbrev InverseFunctionTheorem := @theorem_6_7_2

theorem p153_l17 (ho : IsOpen E) (hf : ContinuouslyDifferentiable E f) (hx : x ∈ E)
    (hd : ∃ L, HasTotalDerivative E f x L ∧ Bijective L) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ U ⊆ E ∧ x ∈ U ∧ f x ∈ V ∧ BijOn f U V := by
  obtain ⟨_,hd,hb⟩ := hd
  obtain ⟨U,V,_,h,_⟩ := theorem_6_7_2 ho hf hx hd hb
  exact ⟨U,V,h.source,h.target,h.subset,h.point,h.value,h.bijection⟩

abbrev LocalInvertibilityCriterion := @p153_l17

theorem openImage (ho : IsOpen E) (hf : ContinuouslyDifferentiable E f)
    (hd : ∀ x ∈ E, ∃ L, HasTotalDerivative E f x L ∧ Bijective L)
    {W : Set (RowVector n)} (hw : IsOpen W) (hs : W ⊆ E) : IsOpen (f '' W) := by
  obtain ⟨A,hA⟩ := (continuousDerivativeField ho).mp hf
  have hu := (continuousDerivativeField hw).mpr ⟨A,hA.restrict hw hs⟩
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨L,hL,hb⟩ := hd x (hs hx)
  have ht := derivativeInterior (by rw [ho.interior_eq]; exact hs hx) hL
    (U := W) (by rwa [hw.interior_eq])
  obtain ⟨U,V,_,h,_⟩ := theorem_6_7_2 hw hu hx ht hb
  exact ⟨V,h.bijection.2.2.trans (image_mono h.subset),h.target,h.value⟩

theorem exercise_6_7_3 (hf : ContinuouslyDifferentiable univ f)
    (hd : ∀ x, ∃ L, HasTotalDerivative univ f x L ∧ Bijective L) : IsOpenMap f :=
  fun W hw => openImage isOpen_univ hf (fun x _ => hd x) hw (subset_univ W)

abbrev NonsingularMapIsOpen := @exercise_6_7_3

end

end Tao.Analysis2.Chapter06
