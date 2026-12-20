import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Martinelli
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Metric Filter
open scoped ComplexConjugate Topology
variable {n : ℕ} [NeZero n]

private abbrev S (n : ℕ) := ↥(sphere (0 : E n) 1)
private abbrev σ (n : ℕ) := (volume : Measure (E n)).toSphere

private lemma sphere_int {Y : Type*} [NormedAddCommGroup Y] {g : S n → Y}
    (h : Continuous g) : Integrable g (σ n) := by
  simpa using h.continuousOn.integrableOn_compact (μ := σ n) isCompact_univ

-- On the sphere the outward normal is x. Differentiate on a smaller
-- closed ball: the full derivative has a common bound on the product.
private lemma under_sphere (F : E n × E n → ℂ)
    (d : ∀ z ∈ closedBall (0 : E n) (1/2), ∀ x : S n, ContDiffAt ℝ 1 F (z,x.val))
    (i : Fin n) :
    db i (fun z => ∫ x : S n, F (z,x.val) ∂σ n) 0 =
      ∫ x : S n, db i (fun z => F (z,x.val)) 0 ∂σ n := by
  let D (z : E n) (x : S n) :=
    (fderiv ℝ F (z,x.val)).comp (ContinuousLinearMap.inl ℝ (E n) (E n))
  let B := closedBall (0 : E n) (1/2)
  have m : B ∈ 𝓝 (0 : E n) := closedBall_mem_nhds _ (by norm_num)
  have a (z) (hz : z ∈ B) (x : S n) :
      HasFDerivAt (fun y => F (y,x.val)) (D z x) z :=
    (d z hz x).differentiableAt_one.hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z x.val)
  have c : ContinuousOn (Function.uncurry D) (B ×ˢ (univ : Set (S n))) := by
    intro y hy
    exact (((d y.1 hy.1 y.2).continuousAt_fderiv one_ne_zero).comp (x := y) (f := fun a : E n × S n => (a.1,a.2.val))
      (continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd))
      |>.clm_comp continuousAt_const).continuousWithinAt
  obtain ⟨M,b⟩ := ((isCompact_closedBall _ _).prod isCompact_univ).exists_bound_of_continuousOn c
  have z0 := mem_of_mem_nhds m
  have e : Continuous (D 0) := c.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨z0,mem_univ x⟩)
  have u (z) (hz : z ∈ B) : Continuous (fun x : S n => F (z,x.val)) :=
    continuous_iff_continuousAt.mpr fun x => (d z hz x).continuousAt.comp (x := x) (f := fun a : S n => (z,a.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  have deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z (x : S n) => F (z,x.val)) (F' := D) (bound := fun _ => M) m
    ((eventually_mem_set.mpr m).mono fun z hz => (u z hz).aestronglyMeasurable) (sphere_int (u 0 z0))
    (sphere_int e).aestronglyMeasurable
    (Eventually.of_forall fun x z hz => b (z,x) ⟨hz,mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun x z hz => a z hz x)
  have j (v : E n) := sphere_int (e.clm_apply (show Continuous (fun _ : S n => v) from
    continuous_const))
  simp only [db,Chapter04.barred,deriv.fderiv,fun x => (a 0 z0 x).fderiv,
    ContinuousLinearMap.integral_apply (sphere_int e),integral_div,
    integral_add (j _) ((j _).const_mul I),integral_const_mul]

private def num (x z : E n) := ∑ j, conj (z j - x j) * x j
private def test (i : Fin n) (p : E n × E n) :=
  -(scale n : ℂ) / 2 * conj (p.2 i) * num p.2 p.1 / squareDist p.2 p.1 ^ n

private lemma unit_dist (x : S n) : squareDist x.val 0 = 1 := by
  have h : ‖x.val‖ = 1 := by simpa [mem_sphere] using x.property
  simp [sq_dist,h]

private lemma test_diff (i : Fin n) (z : E n) (hz : z ∈ closedBall 0 (1/2)) (x : S n) :
    ContDiffAt ℝ 1 (test i) (z,x.val) := by
  have ne : z ≠ x.val := by
    have h : ‖x.val‖ = 1 := by simpa [mem_sphere] using x.property
    intro e
    have t := mem_closedBall_zero_iff.mp hz
    rw [e,h] at t
    norm_num at t
  unfold test
  simp only [div_eq_mul_inv]
  apply ContDiffAt.mul
  · unfold num; simp only [← conjCLE_apply]; fun_prop
  apply ContDiffAt.inv
  · unfold squareDist; simp only [← conjCLE_apply]; fun_prop
  simp [sq_dist,sub_ne_zero.mpr ne]

set_option maxHeartbeats 600000 in
private lemma test_db (i : Fin n) (x : S n) :
    db i (fun z => test i (z,x.val)) 0 =
      (scale n : ℂ) / 2 * (n-1 : ℂ) * (‖x.val i‖^2 : ℝ) := by
  let A := -(scale n : ℂ) / 2 * conj (x.val i)
  let D (z : E n) := squareDist x.val z ^ n
  let G (z : E n) := test i (z,x.val)
  have e : num x.val 0 = -1 := by
    rw [← unit_dist x]
    simp [num,squareDist,Finset.sum_neg_distrib,mul_comm]
  have b : db i (num x.val) 0 = x.val i := by
    let L (j : Fin n) (z : E n) := conj (z j - x.val j) * x.val j
    have d (j) : DifferentiableAt ℝ (L j) 0 := by unfold L; fun_prop
    have t : db i (num x.val) 0 = ∑ j, db i (L j) 0 := by
      unfold db Chapter04.barred num
      rw [fderiv_fun_sum (fun j _ => d j)]
      simp [ContinuousLinearMap.sum_apply,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_div]
    have u (j) : db i (L j) 0 = (if j = i then 1 else 0) * x.val j := by
      unfold L
      rw [db_mul (show DifferentiableAt ℝ (fun z : E n => conj (z j - x.val j)) 0 by fun_prop) (differentiableAt_const (x.val j)),db_conj,
        db_holo (differentiableAt_const _),mul_zero,add_zero]
    simp [t,u]
  have d : DifferentiableAt ℝ (squareDist x.val) 0 := by unfold squareDist; fun_prop
  have g : DifferentiableAt ℝ G 0 := by
    have dt := (test_diff i 0 (mem_closedBall_self (by norm_num)) x).differentiableAt_one
    have dp := (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0:E n) x.val).differentiableAt
    exact dt.comp (0:E n) dp
  have eq : (fun z => G z * D z) =ᶠ[𝓝 0] fun z => A * num x.val z := by
    filter_upwards [(show DifferentiableAt ℝ D 0 from d.pow n).continuousAt.eventually_ne (by simp [D,unit_dist] : D 0 ≠ 0)] with z hz
    exact div_mul_cancel₀ _ hz
  have h : db i (fun z => G z * D z) 0 = db i (fun z => A * num x.val z) 0 := by
    simp only [db,Chapter04.barred,eq.fderiv_eq]
  have h0 : G 0 = -A := by simp [G,test,A,e,unit_dist]
  rw [db_mul g (show DifferentiableAt ℝ D 0 from d.pow n),db_mul (differentiableAt_const A) (show DifferentiableAt ℝ (num x.val) 0 by unfold num; fun_prop),
    db_holo (differentiableAt_const _),b,h0,show D 0 = 1 by simp [D,unit_dist],
    show db i D 0 = n * squareDist x.val 0 ^ (n-1) * db i (squareDist x.val) 0 from db_pow d i n,db_dist,unit_dist,one_pow,PiLp.zero_apply] at h
  rw [← (Chapter00.p006_l28 _).1]
  unfold A at h
  linear_combination h

def sphereTransform (f : E n → ℂ) (z : E n) :=
  (scale n : ℂ) * ∫ x : S n, ∑ j, f x.val * raw 0 z j x.val * x.val j / 2 ∂σ n

theorem p159_l153 (hn : 2 ≤ n) (i : Fin n) :
    ¬ DifferentiableAt ℂ (sphereTransform (fun x : E n => conj (x i))) 0 := by
  have eq : sphereTransform (fun x : E n => conj (x i)) =
      fun z => ∫ x : S n, test i (z,x.val) ∂σ n := by
    funext z
    rw [sphereTransform,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [test,num,sq_dist,← pow_mul,norm_sub_rev z x.val,raw,ofReal_zero,add_zero,
      Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_sub (z j) (x.val j),map_neg]
    ring
  intro h
  rw [eq] at h
  have z := db_holo h i
  rw [under_sphere _ (test_diff i) i] at z
  simp_rw [test_db,integral_const_mul,integral_complex_ofReal] at z
  have c : Continuous (fun x : S n => ‖x.val i‖^2) := by fun_prop
  have d : (∫ x : S n, ‖x.val i‖^2 ∂σ n) ≠ 0 := by
    intro a
    have zero := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) (sphere_int c)).mp a
    have t := Measure.eq_of_ae_eq zero c continuous_const
    let y : S n := ⟨EuclideanSpace.single i 1,by simp [mem_sphere]⟩
    simpa [y] using congrFun t y
  have u : (n:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have a : (scale n : ℂ) / 2 ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr (by unfold scale; positivity)) two_ne_zero
  exact (mul_ne_zero (mul_ne_zero a u) (ofReal_ne_zero.mpr d)) z
abbrev NonholomorphicSphereTransform := @p159_l153

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
