import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Roots

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Set
open scoped Real

private lemma restrictBio {U V S T : Set ℂ} {f : ℂ → ℂ} (b : Biholomorphism f U V)
    (s : S ⊆ U) (t : T ⊆ V) (e : ∀ z ∈ U, z ∈ S ↔ f z ∈ T) :
    Biholomorphism f S T := by
  obtain ⟨a,h,g,i,k⟩ := b
  refine ⟨⟨fun z hz => (e z (s hz)).mp hz,a.injOn.mono s,?_⟩,
    fun z hz => h z (s hz),g,⟨i.1.mono s,i.2.mono t⟩,fun z hz => k z (t hz)⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := a.surjOn (t hw)
  exact ⟨z,(e _ hz).mpr hw,rfl⟩

def exteriorPair : Set ℂ := {z | 1 < ‖z-I‖ ∧ 1 < ‖z+I‖}
def shifted (z : ℂ) := π * (z + I/2)

theorem p037_l17 (z : ℂ) (n : z ≠ 0) :
    (‖z-I‖ = 1 ↔ (z⁻¹).im = -1/2) ∧ (‖z+I‖ = 1 ↔ (z⁻¹).im = 1/2) ∧
    (z ∈ exteriorPair ↔ shifted z⁻¹ ∈ strip) := by
  have a : ‖z-I‖^2 = normSq z + 1 - 2*z.im := by
    simp [← normSq_eq_norm_sq,normSq_sub]
  have b : ‖z+I‖^2 = normSq z + 1 + 2*z.im := by
    simp [← normSq_eq_norm_sq,normSq_add]
  have d := normSq_pos.mpr n
  have h : (shifted z⁻¹).im = π * (-z.im / normSq z + 1/2) := by
    simp [shifted,inv_im,div_im]
  rw [inv_im,exteriorPair,strip,mem_setOf,mem_setOf,h,mul_pos_iff_of_pos_left Real.pi_pos,
    mul_lt_iff_lt_one_right Real.pi_pos]
  have k := norm_nonneg (z-I)
  have l := norm_nonneg (z+I)
  refine ⟨?_,?_,?_⟩
  · rw [div_eq_iff d.ne']; constructor <;> intro <;> nlinarith
  · rw [div_eq_iff d.ne']; constructor <;> intro <;> nlinarith
  · rw [← neg_lt_iff_pos_add',← lt_sub_iff_add_lt,neg_div, neg_neg, div_lt_iff₀ d,← neg_div,div_lt_iff₀ d]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> nlinarith
abbrev InvertTangentCircles := p037_l17

theorem exercise_2_2_18 :
    Biholomorphism (fun z => cay (exp (shifted z⁻¹))) exteriorPair punctured := by
  let mid := π*I/2
  let S := strip \ {mid}
  have n {z : ℂ} (h : z ∈ exteriorPair) : z ≠ 0 := by
    intro e; subst z; simp [exteriorPair] at h
  have a : Biholomorphism (fun z => shifted z⁻¹) exteriorPair S := by
    let g := fun w : ℂ => (w/π-I/2)⁻¹
    have pn : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    have k {w : ℂ} (hw : w ∈ S) : w/π-I/2 ≠ 0 := by
      intro e; apply hw.2; change w = mid; unfold mid
      field_simp at e ⊢; linear_combination e
    have l : LeftInvOn g (fun z => shifted z⁻¹) exteriorPair := by
      intro z _; simp [g,shifted,mul_div_cancel_left₀ _ pn]
    have r : RightInvOn g (fun z => shifted z⁻¹) S := by
      intro w _; simp [shifted,g,mul_div_cancel₀ _ pn]
    refine ⟨⟨fun z hz => ⟨(p037_l17 z (n hz)).2.2.mp hz,?_⟩,l.injOn,
      r.surjOn (fun w hw => (p037_l17 _ (inv_ne_zero (k hw))).2.2.mpr ?_)⟩,?_,g,⟨l,r⟩,?_⟩
    · intro eq
      have u := congrArg g (show shifted z⁻¹ = mid from eq)
      rw [show g (shifted z⁻¹) = z from l hz] at u
      exact n hz (u.trans (by unfold g mid; rw [show (π:ℂ)*I/2/π = I/2 by field_simp,sub_self,inv_zero]))
    · rw [show shifted (g w)⁻¹ = w from r hw]; exact hw.1
    · intro z hz
      exact (differentiableAt_const (π:ℂ)).mul ((differentiableAt_id.inv (n hz)).add_const _)
    · intro w hw; exact ((differentiableAt_id.div_const _).sub_const _).inv (k hw)
  have m : mid ∈ strip := by simp [mid,strip,div_im,Real.pi_pos]; all_goals linarith [Real.pi_pos]
  have q : (cay ∘ exp) mid = 0 := by
    simp [mid,cay,mul_div_right_comm,exp_pi_div_two_mul_I]
  refine composeBio (g := cay ∘ exp) a ?_
  apply restrictBio exercise_2_2_15_b diff_subset (fun _ h => h.1)
  intro z hz
  have i := exercise_2_2_15_b.1.injOn
  have r := exercise_2_2_15_b.1.mapsTo hz
  exact ⟨fun h => ⟨r,fun u => h.2 (i hz m (u.trans q.symm))⟩,
    fun h => ⟨hz,fun e => h.2 ((congrArg (cay ∘ exp) e).trans q)⟩⟩
abbrev ExteriorToPuncturedDisc := exercise_2_2_18

def quarter : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.re ∧ 0 < z.im}
def halfDisc : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
def lowerRight : Set ℂ := {z | 0 < z.re ∧ z.im < 0}
def slitDisc : Set ℂ := {z | ‖z‖ < 1 ∧ (z.re < 0 ∨ z.im ≠ 0)}
def slitRight : Set ℂ := {z | 0 < z.re ∧ (1 < z.re ∨ z.im ≠ 0)}
def M (z : ℂ) := (1-z)/(1+z)

private lemma Mparts {z : ℂ} (n : 1+z ≠ 0) :
    ((M z).re > 0 ↔ ‖z‖ < 1) ∧ ((M z).im < 0 ↔ 0 < z.im) ∧
    ((M z).im ≠ 0 ↔ z.im ≠ 0) ∧
    (z.im = 0 → (1 < (M z).re ↔ z.re * (1+z.re) < 0)) := by
  have d := normSq_pos.mpr n
  have e : (M z).re = (1 - ‖z‖^2)/normSq (1+z) := by
    unfold M; rw [div_re,← normSq_eq_norm_sq]; simp [normSq_apply]; ring
  have i : (M z).im = (-2*z.im)/normSq (1+z) := by
    unfold M; rw [div_im]; simp; ring
  rw [e,i,gt_iff_lt,lt_div_iff₀ d,div_lt_iff₀ d,div_ne_zero_iff]
  refine ⟨by constructor <;> intro <;> nlinarith [norm_nonneg z],
    by constructor <;> intro <;> linarith,by simp [d.ne'],?_⟩
  intro h
  rw [lt_div_iff₀ d,← normSq_eq_norm_sq,normSq_apply,normSq_apply]
  simp [h]; constructor <;> intro <;> nlinarith

private lemma mb : Biholomorphism M disc right := by
  have u (z : ℂ) (n : 1+z ≠ 0) : M (M z) = z ∧ 1+M z ≠ 0 := by
    have k : 1 + M z = 2/(1+z) := by unfold M; field_simp; ring
    exact ⟨by rw [M,k]; unfold M; field_simp; ring,
      by rw [k]; exact div_ne_zero two_ne_zero n⟩
  have a {z : ℂ} (hz : z ∈ disc) : 1+z ≠ 0 := by
    intro e; have h : z = -1 := by linear_combination e
    simp [disc,h] at hz
  have b {z : ℂ} (hz : z ∈ right) : 1+z ≠ 0 := by
    intro e; have h := congrArg re e; simp at h; linarith [show 0 < z.re from hz]
  have d (z : ℂ) (n : 1+z ≠ 0) : DifferentiableAt ℂ M z :=
    ((differentiableAt_const (1:ℂ)).sub differentiableAt_id).div ((differentiableAt_const (1:ℂ)).add differentiableAt_id) n
  have l : LeftInvOn M M disc := fun z hz => (u z (a hz)).1
  have r : RightInvOn M M right := fun z hz => (u z (b hz)).1
  exact ⟨⟨fun _ hz => (Mparts (a hz)).1.mpr hz,l.injOn,
    r.surjOn (fun z hz => (Mparts (u z (b hz)).2).1.mp (by rw [r hz]; exact hz))⟩,
    fun z hz => d z (a hz),M,⟨l,r⟩,fun z hz => d z (b hz)⟩

private lemma upperSquare : Biholomorphism (fun z => z^2) halfDisc slitDisc := by
  have n {z : ℂ} (hz : z ∈ halfDisc) : z ≠ 0 := fun e => by simp [halfDisc,e] at hz
  refine bioOfRegular ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const continuous_im)) ?_ (fun _ _ => differentiableAt_id.pow 2)
    (fun z hz => exercise_2_2_16_a.2 z (n hz))
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨h,k⟩
    refine ⟨by rw [norm_pow]; nlinarith [norm_nonneg z],?_⟩
    dsimp only; rw [sq,mul_re,mul_im]
    by_cases e : z.re = 0
    · left; rw [e]; nlinarith
    · right; rw [mul_comm z.im,← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero e k.ne')
  · intro z hz w hw e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact h
    subst z; simp [halfDisc] at hz; linarith [hw.2]
  · rintro w ⟨hw,kw⟩
    have a := rootSquare w
    have l : ‖sqrt w‖ < 1 := by
      have t := congrArg norm a; rw [norm_pow] at t; nlinarith
    have i : (sqrt w).im ≠ 0 := by
      intro e; rw [← a,sq,mul_re,mul_im,e] at kw
      simp at kw; nlinarith
    rcases lt_or_gt_of_ne i with h|h
    · exact ⟨-sqrt w,⟨by simpa using l,by simpa using h⟩,by dsimp only; rw [neg_sq,a]⟩
    · exact ⟨sqrt w,⟨l,h⟩,a⟩

theorem exercise_2_2_19 :
    Biholomorphism (fun z => (1-z^4)/(1+z^4)) quarter slitRight ∧
    Biholomorphism (fun z => I*((1-z^2)/(1+z^2))^2) quarter right := by
  have q : Biholomorphism (fun z => z^2) quarter halfDisc := by
    apply restrictBio exercise_2_2_16_b (fun _ h => h.2.1) (fun _ h => Or.inr h.2.ne')
    intro z hz
    have a : 0 < z.re := hz
    simp only [quarter,halfDisc,mem_setOf,norm_mul,sq,mul_im,a,true_and]
    rw [mul_comm z.im,← two_mul,← mul_assoc,mul_pos_iff_of_pos_left (by positivity : 0 < 2*z.re)]
    exact and_congr_left' (by constructor <;> intro <;> nlinarith [norm_nonneg z])
  have k {z : ℂ} (hz : z ∈ disc) := Mparts (slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hz))
  have a : Biholomorphism M slitDisc slitRight := by
    apply restrictBio mb (fun _ h => h.1) (fun _ h => h.1)
    intro z hz
    have h : -1 < z.re := (abs_lt.mp ((abs_re_le_norm z).trans_lt hz)).1
    simp only [slitDisc,slitRight,mem_setOf,(k hz).1.mpr hz,show ‖z‖ < 1 from hz,true_and,
      (k hz).2.2.1]
    by_cases e : z.im = 0
    · have t : 0 < 1+z.re := by linarith
      simp [e,(k hz).2.2.2 e,mul_neg_iff,t,not_lt.mpr t.le]
    · simp [e]
  have b : Biholomorphism M halfDisc lowerRight := by
    apply restrictBio mb (fun _ h => h.1) (fun _ h => h.1)
    intro z hz
    exact and_congr (k hz).1.symm (k hz).2.1.symm
  have c : Biholomorphism (fun z => z^2) lowerRight {z | z.im < 0} := by
    apply restrictBio exercise_2_2_16_b (fun _ h => h.1) (fun _ h => Or.inr (ne_of_lt h))
    intro z hz
    have h : 0 < z.re := hz
    change _ ↔ (z^2).im < 0
    simp [lowerRight,h,sq,mul_im,mul_comm z.im,← two_mul,mul_neg_iff,
      not_lt.mpr h.le,show ¬(2:ℝ) < 0 by norm_num]
  have rot : Biholomorphism (fun z => I*z) {z | z.im < 0} right := by
    have r : Biholomorphism (fun z => I*z) univ univ := by
      simpa using (show Biholomorphism (fun z => I*z+0) univ univ from exercise_2_2_14 _ _ I_ne_zero)
    exact restrictBio r (subset_univ _) (subset_univ _) (fun z _ => by simp [right])
  refine ⟨?_,composeBio (composeBio (composeBio q b) c) rot⟩
  simpa [Function.comp_def,M,← pow_mul] using composeBio (composeBio q upperSquare) a
abbrev QuarterDiscImages := exercise_2_2_19

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
