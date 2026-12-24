import Tao.Analysis2.Chapter06.SegmentIntegral

/-! PDF 152. Apply Lemma 6.6.6 to the remainder. Control the
distance of an inverse image from zero. Restrict the source
ball by the preimage of the half-radius target ball. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Metric Function

variable {n : ℕ} [NeZero n] {E U V : Set (RowVector n)} {r : ℝ}
variable {f g : RowVector n → RowVector n} {A : RowVector n → RowVector n → RowVector n}

structure InverseNeighborhoods (E : Set (RowVector n)) (f : RowVector n → RowVector n)
    (x : RowVector n) (U V : Set (RowVector n)) (g : RowVector n → RowVector n) : Prop where
  source : IsOpen U
  target : IsOpen V
  subset : U ⊆ E
  point : x ∈ U
  value : f x ∈ V
  bijection : BijOn f U V
  mapsBack : MapsTo g V U
  inverse : InvOn g f U V

theorem p152_l13 (h : halfPerturbation (subtractIdentity f) r) (hz : f 0 = 0) :
    InjOn f (ball 0 r) ∧ ball 0 (r/2) ⊆ f '' ball 0 r := by
  have he : (fun x => x+subtractIdentity f x) = f := by
    funext x
    unfold subtractIdentity
    abel
  exact he ▸ lemma_6_6_6 h (by simp [subtractIdentity,hz])

abbrev NormalizedImageContainsBall := @p152_l13

theorem p152_l16 (h : halfPerturbation (subtractIdentity f) r) (hz : f 0 = 0)
    {x : RowVector n} (hx : x ∈ ball 0 r) :
    ‖f x - x‖ ≤ 1/2 * ‖x‖ ∧ 1/2 * ‖x‖ ≤ ‖f x‖ ∧ ‖f x‖ ≤ 3/2 * ‖x‖ := by
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hx)
  have ht := h x hx 0 (mem_ball_self hr)
  simp only [subtractIdentity,hz,sub_zero] at ht
  refine ⟨ht,?_,?_⟩
  · linarith [(abs_le.mp (abs_norm_sub_norm_le (f x) x)).1]
  · linarith [norm_sub_norm_le (f x) x]

abbrev NormalizedLengthBounds := @p152_l16

theorem p152_l24 (h : DerivativeField E f A) (hs : ball 0 r ⊆ E) (hr : 0 < r)
    (hz : f 0 = 0) (hb : halfPerturbation (subtractIdentity f) r) :
    let V := ball (0 : RowVector n) (r/2)
    let U := ball (0 : RowVector n) r ∩ f ⁻¹' V
    InverseNeighborhoods E f 0 U V (invFunOn f U) := by
  intro V U
  obtain ⟨hi,hv⟩ := p152_l13 hb hz
  have hu : U ⊆ ball 0 r := inter_subset_left
  have he : f 0 ∈ V := by rw [hz]; exact mem_ball_self (half_pos hr)
  have hj : BijOn f U V := by
    refine ⟨fun _ hx => hx.2,hi.mono hu,fun y hy => ?_⟩
    obtain ⟨x,hx,heq⟩ := hv hy
    exact ⟨x,⟨hx,show f x ∈ V by rwa [heq]⟩,heq⟩
  exact ⟨(h.continuousOn.mono hs).isOpen_inter_preimage isOpen_ball isOpen_ball,
    isOpen_ball,hu.trans hs,⟨mem_ball_self hr,he⟩,he,hj,hj.2.2.mapsTo_invFunOn,hj.invOn_invFunOn⟩

abbrev OpenInverseNeighborhoods := @p152_l24

end

end Tao.Analysis2.Chapter06
