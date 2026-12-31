import Kinsey.TopologyOfSurfaces.Chapter04.Diagrams
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Function Metric Complex Topology
noncomputable section

private abbrev S := Chapter01.Globe
private abbrev D := Chapter01.Disc

/-- Retain the horizontal coordinate and square a point of the upper
semicircle in the transverse section. Only the two ends coincide. -/
def transverse (x : D) : ℂ := (x.val.im : ℂ) + (shrink x : ℂ) * I
abbrev Oval := ↥{p : ℂ × ℝ | ‖p.1‖ + p.2^2 = 1}

def zipper (x : D) : Oval :=
  ⟨(transverse x ^ 2,x.val.re),by
    change ‖transverse x ^ 2‖ + x.val.re ^ 2 = 1
    rw [norm_pow,← normSq_eq_norm_sq,transverse,normSq_add_mul_I,
      sq (shrink x),shrink_sq,normSq_apply]
    ring⟩

def flatten (x : S) : Oval :=
  ⟨((‖x.val.1‖ : ℂ) * x.val.1,x.val.2),by
    change ‖(‖x.val.1‖ : ℂ) * x.val.1‖ + x.val.2 ^ 2 = 1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      ← sq,← normSq_eq_norm_sq]
    exact x.property⟩

lemma flatten_bijective : Bijective flatten := by
  constructor
  · intro p q h
    apply Subtype.ext
    refine Prod.ext ?_ (congrArg (fun x : Oval => x.val.2) h)
    have he : (‖p.val.1‖ : ℂ)*p.val.1 = (‖q.val.1‖ : ℂ)*q.val.1 :=
      congrArg (fun x : Oval => x.val.1) h
    have hnorm := congrArg norm he
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at hnorm
    have eq : ‖p.val.1‖ = ‖q.val.1‖ := by
      nlinarith [norm_nonneg p.val.1,norm_nonneg q.val.1]
    rw [eq] at he
    by_cases hz : ‖q.val.1‖ = 0
    · rw [norm_eq_zero.mp (eq.trans hz),norm_eq_zero.mp hz]
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr hz) he
  · rintro ⟨⟨z,t⟩,h⟩
    change ‖z‖ + t^2 = 1 at h
    let r := Real.sqrt ‖z‖
    let w := (r : ℂ) * Circle.exp z.arg
    have hnorm : ‖w‖ = r := by
      simp [w,norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_of_nonneg
        (show 0 ≤ r from Real.sqrt_nonneg _)]
    refine ⟨⟨(w,t),?_⟩,Subtype.ext (Prod.ext ?_ rfl)⟩
    · change normSq w + t^2 = 1
      rw [normSq_eq_norm_sq,hnorm,Real.sq_sqrt (norm_nonneg _)]
      exact h
    · change (‖w‖ : ℂ)*w = z
      rw [hnorm,show w = (r : ℂ) * Circle.exp z.arg from rfl,
        ← mul_assoc,← Complex.ofReal_mul,Real.mul_self_sqrt (norm_nonneg _)]
      exact norm_mul_exp_arg_mul_I z

lemma zipper_surj : Surjective zipper := by
  rintro ⟨⟨z,t⟩,h⟩
  change ‖z‖ + t^2 = 1 at h
  obtain ⟨u,hu⟩ := double_surj (Circle.exp z.arg)
  let a := ((Real.sqrt ‖z‖ : ℝ) : ℂ) * u
  have ha : a ^ 2 = z := by
    change u ^ 2 = Circle.exp z.arg at hu
    unfold a
    rw [mul_pow,← ofReal_pow,Real.sq_sqrt (norm_nonneg _),
      ← Circle.coe_pow,hu]
    exact norm_mul_exp_arg_mul_I _
  have ex : ∃ w : ℂ, 0 ≤ w.im ∧ w^2 = z := by
    rcases le_total 0 a.im with hp | hn
    · exact ⟨a,hp,ha⟩
    · exact ⟨-a,neg_nonneg.mpr hn,(neg_sq _).trans ha⟩
  obtain ⟨w,hw,hz⟩ := ex
  rw [← hz,norm_pow,← normSq_eq_norm_sq,normSq_apply] at h
  let x : D := ⟨⟨t,w.re⟩,by
    rw [mem_closedBall,dist_zero_right,← not_lt,← one_lt_normSq_iff,normSq_mk]
    nlinarith [sq_nonneg w.im]⟩
  have e : shrink x = w.im := by
    change Real.sqrt (1 - normSq ⟨t,w.re⟩) = w.im
    rw [normSq_mk,show 1 - (t*t+w.re*w.re) = w.im^2 by nlinarith,Real.sqrt_sq hw]
  refine ⟨x,Subtype.ext (Prod.ext ?_ rfl)⟩
  change transverse x ^ 2 = z
  rw [transverse,e]
  change ((w.re : ℂ) + w.im * I)^2 = z
  rw [re_add_im,hz]

def zipRelation (x y : D) :=
  x = y ∨ (normSq x.val = 1 ∧ normSq y.val = 1 ∧ x.val.re = y.val.re)

lemma zip_fiber (x y : D) : zipper x = zipper y ↔ zipRelation x y := by
  have hr (p : D) : (transverse p).re = p.val.im := by simp [transverse]
  have hi (p : D) : (transverse p).im = shrink p := by simp [transverse]
  constructor
  · intro h
    have e : x.val.re = y.val.re := congrArg (fun p : Oval => p.val.2) h
    have sqz : transverse x ^ 2 = transverse y ^ 2 := congrArg (fun p : Oval => p.val.1) h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqz with he | he
    · exact Or.inl (Subtype.ext (Complex.ext e (by rw [← hr,he,hr])))
    have neg := congrArg Complex.im he
    rw [hi,neg_im,hi] at neg
    have hp (p : D) : 0 ≤ shrink p := Real.sqrt_nonneg _
    have hx : shrink x = 0 := by linarith [hp x,hp y]
    have hy : shrink y = 0 := by linarith
    have h₁ := shrink_sq x
    have h₂ := shrink_sq y
    rw [hx] at h₁
    rw [hy] at h₂
    exact Or.inr ⟨by linarith,by linarith,e⟩
  · rintro (rfl | ⟨hx,hy,e⟩)
    · rfl
    have he : x.val.im ^ 2 = y.val.im ^ 2 := by
      rw [normSq_apply,e] at hx
      rw [normSq_apply] at hy
      nlinarith
    refine Subtype.ext (Prod.ext ?_ e)
    change transverse x ^ 2 = transverse y ^ 2
    simp [transverse,shrink,hx,hy,← ofReal_pow,he]

lemma zipper_cont : Continuous zipper := by
  have hc : Continuous shrink := (continuous_const.sub
    (continuous_normSq.comp continuous_subtype_val)).sqrt
  unfold zipper transverse
  fun_prop

theorem figure_4_14 :
    (∀ x y, zipper x = zipper y ↔ zipRelation x y) ∧
    Nonempty (Quotient (Setoid.ker zipper) ≃ₜ S) := by
  haveI : CompactSpace S := collapse_surj.compactSpace collapse_cont
  have hf : Continuous flatten := by unfold flatten; fun_prop
  exact ⟨zip_fiber,⟨(compactModel zipper_cont zipper_surj).trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective flatten flatten_bijective) hf).symm⟩⟩
abbrev DiscWithFoldedRim := figure_4_14

/-- The six consecutive upper arcs occur in reverse order below. Their
shared endpoints are deliberately included in both closed arcs. -/
def arcMatch (i : Fin 6) (x y : D) :=
  normSq x.val = 1 ∧ normSq y.val = 1 ∧ x.val.re = y.val.re ∧
    (i.val : ℝ) ≤ 3 * (x.val.re + 1) ∧ 3 * (x.val.re + 1) ≤ i.val + 1

theorem exercise_4_17_3 :
    (∀ x y, zipper x = zipper y ↔ x = y ∨ ∃ i, arcMatch i x y) ∧
    Nonempty (Quotient (Setoid.ker zipper) ≃ₜ S) := by
  refine ⟨fun x y => ?_,figure_4_14.2⟩
  rw [zip_fiber,zipRelation]
  refine or_congr Iff.rfl ⟨?_,fun ⟨_,h,k,e,_⟩ => ⟨h,k,e⟩⟩
  rintro ⟨h,k,e⟩
  have bound := h
  rw [normSq_apply] at bound
  have lo : 0 ≤ 3 * (x.val.re + 1) := by nlinarith [sq_nonneg x.val.im]
  have hi : 3 * (x.val.re + 1) ≤ 6 := by nlinarith [sq_nonneg x.val.im]
  by_cases h₁ : 3 * (x.val.re + 1) ≤ 1
  · exact ⟨0,h,k,e,by norm_num; linarith,by norm_num; linarith⟩
  by_cases h₂ : 3 * (x.val.re + 1) ≤ 2
  · exact ⟨1,h,k,e,by norm_num; linarith,by norm_num; linarith⟩
  by_cases h₃ : 3 * (x.val.re + 1) ≤ 3
  · exact ⟨2,h,k,e,by norm_num; linarith,by norm_num; linarith⟩
  by_cases h₄ : 3 * (x.val.re + 1) ≤ 4
  · exact ⟨3,h,k,e,by norm_num; linarith,by norm_num; linarith⟩
  by_cases h₅ : 3 * (x.val.re + 1) ≤ 5
  · exact ⟨4,h,k,e,by norm_num; linarith,by norm_num; linarith⟩
  exact ⟨5,h,k,e,by norm_num; linarith,by norm_num; linarith⟩
abbrev SixNestedFoldsGiveSphere := exercise_4_17_3

end
end Kinsey.TopologyOfSurfaces.Chapter04
