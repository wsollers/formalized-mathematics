import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Parameters

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Complex Metric Filter Set
open scoped Topology

namespace VerticalFaces

/-- The four lines are the axes, the diagonal and the line w = iz. -/
def fourLines (x : ℂ × ℂ) := x.1 * x.2 * (x.2-x.1) * (x.2-I*x.1)

def onFace (r s : ℝ) (y : ℂ × ℂ) :=
  (‖y.1‖ = r ∧ ‖y.2‖ < s) ∨ (‖y.1‖ < r ∧ ‖y.2‖ = s)

lemma unequal (L : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) {r s : ℝ} (pr : 0 < r) (ps : 0 < s)
    {x : ℂ × ℂ} (root : fourLines x = 0) (lt : r * ‖(L x).2‖ < s * ‖(L x).1‖) :
    ∃ y, fourLines y = 0 ∧ ‖(L y).1‖ = r ∧ ‖(L y).2‖ < s := by
  have pos : 0 < ‖(L x).1‖ := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) lt) ps.le
  let t : ℂ := ↑(r / ‖(L x).1‖)
  have norm : ‖t‖ = r / ‖(L x).1‖ := by simp [t,abs_of_pos pr]
  refine ⟨t • x,?_,?_,?_⟩
  · simp only [fourLines,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold fourLines at root
    linear_combination t^4 * root
  · rw [map_smul,Prod.smul_fst,norm_smul,norm,div_mul_cancel₀ _ pos.ne']
  · rw [map_smul,Prod.smul_snd,norm_smul,norm,div_mul_eq_mul_div]
    exact (div_lt_iff₀ pos).mpr lt

/-- Polarization in two coordinates, tested on four projective
directions. The two cross terms come from slopes 1 and i. -/
lemma polar (a b z w : ℂ) :
    normSq (z*a + w*b) =
      normSq z * normSq a + normSq w * normSq b +
      (z.re*w.re + z.im*w.im) * (normSq (a+b) - normSq a - normSq b) +
      (z.re*w.im - z.im*w.re) * (normSq (a + I*b) - normSq a - normSq b) := by
  simp only [normSq_apply,add_re,add_im,mul_re,mul_im,I_re,I_im]
  ring

end VerticalFaces
open VerticalFaces

/-- No linear change of coordinates and no two positive radii
avoid both relatively open faces for this reduced plane curve. -/
theorem p191_l10_counterexample (L : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    {r s : ℝ} (pr : 0 < r) (ps : 0 < s) :
    ∃ x, fourLines x = 0 ∧ onFace r s (L x) := by
  by_contra avoid
  have balanced (x) (root : fourLines x = 0) :
      r^2 * normSq (L x).2 = s^2 * normSq (L x).1 := by
    rcases lt_trichotomy (r * ‖(L x).2‖) (s * ‖(L x).1‖) with lt | eq | gt
    · obtain ⟨y,hy,left,right⟩ := unequal L pr ps root lt
      exact (avoid ⟨y,hy,Or.inl ⟨left,right⟩⟩).elim
    · rw [← Complex.sq_norm,← Complex.sq_norm,← mul_pow,← mul_pow,eq]
    · obtain ⟨y,hy,left,right⟩ :=
        unequal (L.trans (LinearEquiv.prodComm ℂ ℂ ℂ)) ps pr root gt
      exact (avoid ⟨y,hy,Or.inr ⟨right,left⟩⟩).elim
  let a : ℂ × ℂ := (1,0)
  let b : ℂ × ℂ := (0,1)
  have ha := balanced a (by simp [fourLines,a])
  have hb := balanced b (by simp [fourLines,b])
  have hd := balanced (a+b) (by simp [fourLines,a,b])
  have hi := balanced (a+I • b) (by simp [fourLines,a,b])
  simp only [map_add,map_smul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at hd hi
  have every (x : ℂ × ℂ) : r^2 * normSq (L x).2 = s^2 * normSq (L x).1 := by
    have decomp : x = x.1 • a + x.2 • b := by ext <;> simp [a,b]
    rw [decomp]
    simp only [map_add,map_smul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul]
    rw [polar,polar (L a).1 (L b).1 x.1 x.2]
    linear_combination normSq x.1 * ha + normSq x.2 * hb +
      (x.1.re*x.2.re+x.1.im*x.2.im) * (hd-ha-hb) +
      (x.1.re*x.2.im-x.1.im*x.2.re) * (hi-ha-hb)
  have bad := every (L.symm (0,1))
  simp [pr.ne'] at bad

/-- In each coordinate system take an isolating circle on the
vertical axis. Compactness gives its own horizontal radius. All
these boxes contain a common smaller neighborhood of the origin. -/
theorem p191_l10_separate {n m : ℕ} (F : Fin m → Space n × ℂ → ℂ)
    (r : Fin m → ℝ) (pos : ∀ i, 0 < r i)
    (regular : ∀ i, ∀ w ∈ sphere (0 : ℂ) (r i),
      ContinuousAt (F i) (0,w) ∧ F i (0,w) ≠ 0) :
    ∃ δ > 0, ∀ i, δ < r i ∧ ∀ x ∈ ball (0 : Space n) δ,
      ∀ w ∈ sphere (0 : ℂ) (r i), F i (x,w) ≠ 0 := by
  have all (i) : ∀ᶠ x in 𝓝 (0 : Space n),
      ∀ w ∈ sphere (0 : ℂ) (r i), F i (x,w) ≠ 0 :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      (fun w hw => (regular i w hw).1.eventually_ne (regular i w hw).2)
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr all)
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), t < a ∧ ∀ i, t < r i :=
    Eventually.and (gt_mem_nhds ha)
      (eventually_all.mpr fun i => gt_mem_nhds (pos i))
  obtain ⟨δ,⟨lt,below⟩,pd⟩ := ((small.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
  exact ⟨δ,pd,fun i => ⟨below i,fun _ hx => sub (ball_subset_ball lt.le hx) i⟩⟩

abbrev CommonFaceObstruction := @p191_l10_counterexample
abbrev SeparateVerticalBoxes := @p191_l10_separate

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
