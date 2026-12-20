import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Inverse
import Mathlib.Analysis.Complex.SqrtDeriv

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Set Metric
open scoped Real Topology

lemma rootSquare (z : ℂ) : (sqrt z)^2 = z := by
  by_cases h : z = 0
  · simp [h]
  rw [sqrt_eq_exp h,sq,← exp_add,add_halves,exp_log h]

theorem exercise_2_2_16_a :
    (∀ w : ℂ, w ≠ 0 → ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ∀ z : ℂ, z^2 = w ↔ z = a ∨ z = b) ∧
    ∀ z : ℂ, z ≠ 0 → deriv (fun w => w^2) z ≠ 0 := by
  constructor
  · intro w hw
    have n : sqrt w ≠ 0 := fun e => hw (by rw [← rootSquare w,e]; simp)
    refine ⟨sqrt w,-sqrt w,n,neg_ne_zero.mpr n,?_,fun z => ?_⟩
    · intro e; exact n (by linear_combination e/2)
    · rw [← sq_eq_sq_iff_eq_or_eq_neg,rootSquare]
  · intro z hz; rw [(p031_l61 z 1).deriv]; norm_num [hz]
abbrev NoncriticalDoubleCover := exercise_2_2_16_a

def right : Set ℂ := {z | 0 < z.re}

theorem exercise_2_2_16_b : Biholomorphism (fun z => z^2) right slitPlane := by
  apply bioOfRegular (isOpen_lt continuous_const continuous_re)
  · refine ⟨?_,?_,?_⟩
    · intro z hz
      have a : 0 < z.re := hz
      dsimp only; rw [mem_slitPlane_iff,sq,mul_re,mul_im]
      by_cases q : z.im = 0
      · left; rw [q]; nlinarith
      · right; rw [mul_comm z.im,← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero a.ne' q)
    · intro z hz w hw e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
      · exact h
      subst z; have : 0 < w.re := hw; simp [right] at hz; linarith
    · intro w hw
      have n : (sqrt w).re ≠ 0 := by
        intro e
        rw [← rootSquare w,mem_slitPlane_iff,sq,mul_re,mul_im,e] at hw
        simp at hw; nlinarith
      rcases lt_or_gt_of_ne n with a|a
      · exact ⟨-sqrt w,by simpa [right] using a,by dsimp only; rw [neg_sq,rootSquare]⟩
      · exact ⟨sqrt w,a,rootSquare _⟩
  · exact fun _ _ => differentiableAt_id.pow 2
  · exact fun z hz => exercise_2_2_16_a.2 z (fun e => by subst z; simp [right] at hz)
abbrev HalfPlaneSquare := exercise_2_2_16_b

theorem exercise_2_2_20_a (p : ℂ) (r : ℝ) (hr : 0 < r) (h : 0 ∉ ball p r) :
    ∃ f : ℂ → ℂ, Holomorphic f (ball p r) ∧ Holomorphic (-f) (ball p r) ∧
      ∀ z ∈ ball p r, f z ≠ -f z ∧ (f z)^2 = z ∧ (-f z)^2 = z := by
  have a : r ≤ ‖p‖ := by simpa [mem_ball] using h
  have n := norm_pos_iff.mp (hr.trans_le a)
  have k {z : ℂ} (hz : z ∈ ball p r) : z/p ∈ slitPlane := by
    apply ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,div_sub_one n,norm_div,div_lt_one (norm_pos_iff.mpr n)]
    exact lt_of_lt_of_le (by simpa [mem_ball,dist_eq_norm] using hz) a
  let f := fun z => sqrt p * sqrt (z/p)
  have d : Holomorphic f (ball p r) := fun z hz => (differentiableAt_const (sqrt p)).mul
    ((differentiableAt_sqrt (k hz)).fun_comp' (f := fun w : ℂ => w / p) z (differentiableAt_id.div_const p))
  refine ⟨f,d,fun z hz => (d z hz).neg,fun z hz => ?_⟩
  have e : f z ^ 2 = z := by unfold f; rw [mul_pow,rootSquare,rootSquare]; field_simp
  refine ⟨fun m => ?_,e,by rw [neg_sq,e]⟩
  have v : f z = 0 := by linear_combination m/2
  rw [v,zero_pow (by decide)] at e; exact h (e.symm ▸ hz)
abbrev TwoDiscBranches := exercise_2_2_20_a

theorem p037_l35 : ¬∃ f : ℂ → ℂ, ContinuousOn f {z | ‖z‖ = 1} ∧
    ∀ z : ℂ, ‖z‖ = 1 → (f z)^2 = z := by
  rintro ⟨f,h,e⟩
  let v (t : ℝ) := exp (t*I)
  let g (t : ℝ) := f (v t ^ 2) / v t
  have n (t : ℝ) : v t ≠ 0 := exp_ne_zero _
  have m (t : ℝ) : ‖v t ^ 2‖ = 1 := by simp [v,norm_pow,norm_exp]
  have d : Continuous g := by
    have cv : Continuous v := by unfold v; fun_prop
    exact (h.comp_continuous (cv.pow 2) m).div cv n
  have one (t) : g t = 1 ∨ g t = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    unfold g; rw [div_pow,e _ (m t),div_self (pow_ne_zero 2 (n t)),one_pow]
  have endp : g π = -g 0 := by simp [g,v,exp_pi_mul_I,div_neg]
  have cross : ∃ t, (g t).re = 0 := by
    rcases one 0 with h0|h0
    · exact intermediate_value_univ₂ (a := π) (b := 0) (continuous_re.comp d)
        (continuous_const (y := (0:ℝ))) (by simp [endp,h0]) (by simp [h0])
    · exact intermediate_value_univ₂ (a := 0) (b := π) (continuous_re.comp d)
        (continuous_const (y := (0:ℝ))) (by simp [h0]) (by simp [endp,h0])
  obtain ⟨t,ht⟩ := cross
  rcases one t with k|k <;> simp [k] at ht
abbrev UnitCircleSquareRootObstruction := p037_l35

theorem exercise_2_2_20_b : ¬∃ f : ℂ → ℂ, ContinuousOn f {0}ᶜ ∧
    ∀ z : ℂ, z ≠ 0 → (f z)^2 = z := by
  rintro ⟨f,h,e⟩
  have n {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by intro a; simp [a] at hz
  exact p037_l35 ⟨f,h.mono (fun _ hz => n hz),fun z hz => e z (n hz)⟩
abbrev CircleObstructsSquareRoot := exercise_2_2_20_b

def jouk (z : ℂ) := z + z⁻¹
def cut : Set ℂ := {w | w.im ≠ 0 ∨ 2 < |w.re|}
def outer : Set ℂ := {z | 1 < ‖z‖}
def punctured : Set ℂ := {z | ‖z‖ < 1 ∧ z ≠ 0}

private lemma joukCut (z : ℂ) (n : z ≠ 0) : jouk z ∈ cut ↔ ‖z‖ ≠ 1 := by
  constructor
  · intro h u
    have e : normSq z = 1 := by rw [normSq_eq_norm_sq,u,one_pow]
    simp [jouk,cut,inv_re,inv_im,e] at h
    have a := abs_re_le_norm z
    have b := abs_add_le z.re z.re
    linarith
  · intro hn
    by_contra k
    have r := normSq_pos.mpr n
    have ne : normSq z ≠ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    simp [jouk,cut,inv_re,inv_im] at k
    have imz : z.im = 0 := by
      apply (mul_eq_zero.mp (show z.im * (normSq z-1) = 0 by
        have t := k.1; field_simp at t; linarith)).resolve_right (sub_ne_zero.mpr ne)
    have e : normSq z = z.re^2 := by simp [normSq_apply,imz,sq]
    rw [e] at r ne
    have a : z.re ≠ 0 := by intro t; simp [t] at r
    have b := sq_le_sq.mpr (show |z.re + z.re / normSq z| ≤ |(2:ℝ)| by simpa using k.2)
    rw [e] at b
    field_simp at b
    rw [div_le_iff₀ (sq_pos_of_ne_zero a)] at b
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

private lemma both (w : ℂ) (hw : w ∈ cut) :
    ∃ z ∈ outer, z⁻¹ ∈ punctured ∧ jouk z = w ∧ jouk z⁻¹ = w := by
  let z := (w + sqrt (w^2-4))/2
  have q : z^2 - w*z + 1 = 0 := by
    unfold z; linear_combination (rootSquare (w^2-4))/4
  have n : z ≠ 0 := by intro t; simp [t] at q
  have e : jouk z = w := by unfold jouk; field_simp; linear_combination q
  have k : jouk z⁻¹ = w := by simpa [jouk,add_comm] using e
  rcases lt_or_gt_of_ne ((joukCut z n).mp (e.symm ▸ hw)) with l|l
  · exact ⟨z⁻¹,by simpa [outer,norm_inv,one_lt_inv₀ (norm_pos_iff.mpr n)] using l,
      by simpa [punctured] using And.intro l n,k,by simpa using e⟩
  · exact ⟨z,l,⟨by rw [norm_inv,inv_lt_one₀ (norm_pos_iff.mpr n)];exact l,
      inv_ne_zero n⟩,e,k⟩

private lemma sameSide {U : Set ℂ} (o : IsOpen U) (s : ∀ z ∈ U, z ≠ 0)
    (t : ∀ z ∈ U, ∀ w ∈ U, ‖z‖*‖w‖ ≠ 1) (a : SurjOn jouk U cut) :
    Biholomorphism jouk U cut := by
  have d (z) (hz : z ∈ U) : HasDerivAt jouk (1 + -1 / z^2) z :=
    (hasDerivAt_id' z).add ((hasDerivAt_id' z).inv (s z hz))
  have reg (z : ℂ) (hz : z ∈ U) : deriv jouk z ≠ 0 := by
    rw [(d z hz).deriv]; intro k
    have m : z*z = 1 := by field_simp [s z hz] at k; linear_combination k
    exact t z hz z hz (by rw [← norm_mul,m,norm_one])
  refine bioOfRegular o ?_ (fun z hz => (d z hz).differentiableAt) reg
  refine ⟨fun z hz => (joukCut z (s z hz)).mpr (fun e => t z hz z hz (by rw [e,mul_one])),?_,a⟩
  intro z hz w hw e
  unfold jouk at e; field_simp [s z hz,s w hw] at e
  have b : (z-w)*(z*w-1) = 0 := by linear_combination e
  rcases mul_eq_zero.mp b with m|m
  · exact sub_eq_zero.mp m
  · exact (t z hz w hw (by rw [← norm_mul,sub_eq_zero.mp m,norm_one])).elim

theorem exercise_2_2_17 : Biholomorphism jouk outer cut ∧ Biholomorphism jouk punctured cut := by
  constructor
  · apply sameSide (isOpen_lt continuous_const continuous_norm)
      (fun z hz => norm_pos_iff.mp (zero_lt_one.trans hz))
      (fun z hz w hw => (one_lt_mul_of_lt_of_le hz (le_of_lt hw)).ne')
    intro w hw
    obtain ⟨z,hz,_,e,_⟩ := both w hw
    exact ⟨z,hz,e⟩
  · apply sameSide ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne)
      (fun z hz => hz.2)
      (fun z hz w hw => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg z) hz.1 hw.1.le).ne)
    intro w hw
    obtain ⟨z,_,hz,_,e⟩ := both w hw
    exact ⟨z⁻¹,hz,e⟩
abbrev JoukowskiBranches := exercise_2_2_17

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
