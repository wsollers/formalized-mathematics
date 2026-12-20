import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Confinement
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Extension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Metric Chapter01 Polynomial Complex Real Function
open scoped Topology
variable {k n : ℕ} {r : ℝ}

def low (c : Space k) := ∑ i : Fin k, monomial i.val (c i)

lemma low_coeff (c : Space k) (i : Fin k) : (low c).coeff i.val = c i := by
  simp [low,finsetSum_coeff,coeff_monomial,Fin.val_inj]

lemma low_degree (c : Space k) : (low c).degree < k := by
  refine (degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
  rw [low,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_monomial,if_neg (i.isLt.trans_le hj).ne]

lemma low_zero : low (0 : Space k) = 0 := by simp [low]

lemma low_injective : Injective (@low k) := by
  intro c b e
  funext i
  rw [← low_coeff c i,e,low_coeff]

def universal (c : Space k) : ℂ[X] := X^k + low c

lemma universal_coeff (c : Space k) (i : Fin k) : (universal c).coeff i.val = c i := by
  rw [universal,coeff_add,low_coeff,coeff_X_pow]
  simp [i.isLt.ne,i.isLt.ne']

lemma universal_distinguished (k : ℕ) : definition_6_2_2 univ k (@universal k) := by
  refine ⟨isOpen_univ,trivial,fun c _ => ?_,by simp [universal,low_zero],?_⟩
  · have e : (universal c).natDegree = k := by
      rw [universal,natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_degree c),
        natDegree_X_pow]
    refine ⟨?_,e⟩
    rw [Monic,leadingCoeff,e,universal,coeff_add,coeff_X_pow_self,
      (degree_lt_iff_coeff_zero _ _).mp (low_degree c) k le_rfl,add_zero]
  · intro i hi
    exact (show DifferentiableOn ℂ (fun x : Space k => x ⟨i,hi⟩) univ by fun_prop).congr
      fun x _ => universal_coeff x ⟨i,hi⟩

lemma universal_of_monic (P : ℂ[X]) (m : P.Monic) (d : P.natDegree = k) :
    universal (fun i : Fin k => P.coeff i.val) = P := by
  ext i
  rcases lt_trichotomy i k with h|h|h
  · exact universal_coeff _ ⟨i,h⟩
  · subst i
    rw [universal,coeff_add,coeff_X_pow_self,(degree_lt_iff_coeff_zero _ _).mp
      (low_degree _) k le_rfl,add_zero,← d,coeff_natDegree,m.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by
      rw [((universal_distinguished k).2.2.1 _ trivial).2]; exact h),
      coeff_eq_zero_of_natDegree_lt (d.trans_lt h)]

def contour (r : ℝ) (f : ℂ → ℂ) := (2*π*I : ℂ)⁻¹ * ∮ t in C(0,r), f t

-- Reserve one extra coordinate for the integration variable, independently
-- of the choice of coordinates on the parameter space.
lemma contour_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {x : E} {G : E × ℂ → ℂ} (hr : 0 < r)
    (h : ∀ t ∈ sphere (0 : ℂ) r, ∀ᶠ y in 𝓝 (x,t), DifferentiableAt ℂ G y) :
    DifferentiableAt ℂ (fun y => contour r (fun t => G (y,t))) x := by
  let d := Module.finrank ℂ E
  let L : E ≃L[ℂ] Space d := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let A (z : Space (d+1)) := (L.symm (fun i => z i.succ),z 0)
  let B (y : E) : Space (d+1) := Fin.cons 0 (L y)
  let v : Space (d+1) := Pi.single 0 1
  have da : Differentiable ℂ A := by unfold A; fun_prop
  have db : Differentiable ℂ B := by
    refine differentiable_pi.mpr fun i => ?_
    cases i using Fin.cases <;> simp [B] <;> fun_prop
  have e (y : E) (t : ℂ) : A (line (B y) v t) = (y,t) := by
    have a : (fun i : Fin d => line (B y) v t i.succ) = L y := by
      funext i; simp [line,B,v,Pi.single_apply]
    simp only [A,a,ContinuousLinearEquiv.symm_apply_apply]
    simp [line,B,v]
  let S := interior {z | DifferentiableAt ℂ G z}
  have m : MapsTo (line (B x) v) (sphere 0 r) (A ⁻¹' S) := by
    intro t ht
    rw [mem_preimage,e]
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  have o : IsOpen (A ⁻¹' S) := isOpen_interior.preimage da.continuous
  have b : DifferentiableOn ℂ (fun z => z 0 * G (A z)) (A ⁻¹' S) := fun z hz =>
    ((show DifferentiableAt ℂ (fun z : Space (d+1) => z 0) z by fun_prop).mul
      ((show DifferentiableAt ℂ G (A z) from interior_subset (s := {z | DifferentiableAt ℂ G z}) hz).comp z (da z))).differentiableWithinAt
  refine ((p041_l34 o (of_joint o b) hr m).comp x (db x)).congr_of_eventuallyEq ?_
  filter_upwards with y
  rw [comp_apply,p041_l22,circleAverage_eq_circleIntegral hr.ne',smul_eq_mul,contour]
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro t ht
  have ne : t ≠ 0 := fun i => hr.ne' (by simpa [mem_sphere,i,eq_comm] using ht)
  have u : line (B y) v t 0 = t := by simp [line,B,v]
  simp only [comp_apply,e,u,sub_zero,smul_eq_mul,inv_mul_cancel_left₀ ne]

def dividedCoeff (k : ℕ) (P : ℂ[X]) (j : Fin k) (t : ℂ) :=
  ∑ i ∈ Finset.range (k+1), if j.val < i then P.coeff i * t^(i-1-j.val) else 0

theorem p175_l43 (P : ℂ[X]) (d : P.natDegree = k) (w t : ℂ) :
    (∑ j : Fin k, w ^ j.val * dividedCoeff k P j t) * (t-w) = P.eval t - P.eval w := by
  simp only [dividedCoeff,Finset.mul_sum]
  rw [Finset.sum_comm,eval_eq_sum_range,eval_eq_sum_range,d,← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have a : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have b : (∑ j : Fin k, w ^ j.val * (if j.val < i then P.coeff i * t^(i-1-j.val) else 0)) =
      P.coeff i * ∑ j ∈ Finset.range i, w^j * t^(i-1-j) := by
    rw [Finset.mul_sum,← Finset.sum_range (n := k) (fun j => w^j *
      (if j < i then P.coeff i * t^(i-1-j) else 0))]
    rw [← Finset.sum_subset (Finset.range_mono a) (f := fun j => w^j *
      (if j < i then P.coeff i * t^(i-1-j) else 0)) (fun j _ h => by
        simp [show ¬ j < i from mt Finset.mem_range.mpr h])]
    exact Finset.sum_congr rfl fun j h => by rw [if_pos (Finset.mem_range.mp h)]; ring
  rw [b,mul_assoc,← neg_sub w t,mul_neg,geom_sum₂_mul]
  ring
abbrev PolynomialDifferenceKernel := @p175_l43

theorem p175_l33 {f : ℂ → ℂ} (hr : 0 < r) (h : DiffContOnCl ℂ f (ball 0 r))
    (P : ℂ[X]) (d : P.natDegree = k) (a : ∀ t ∈ sphere (0:ℂ) r, P.eval t ≠ 0)
    {w : ℂ} (m : w ∈ ball 0 r) :
    f w = contour r (fun t => f t / P.eval t / (t-w)) * P.eval w +
      (low (fun j => contour r (fun t => f t / P.eval t * dividedCoeff k P j t))).eval w := by
  have ne (t) (ht : t ∈ sphere (0:ℂ) r) : t-w ≠ 0 :=
    sub_ne_zero.mpr fun e => (mem_ball.mp m).ne (e ▸ mem_sphere.mp ht)
  have c : ContinuousOn (fun t => f t / P.eval t) (sphere 0 r) :=
    (h.2.mono (by rw [closure_ball _ hr.ne']; exact sphere_subset_closedBall)).div
      P.differentiable.continuous.continuousOn a
  let B (j : Fin k) (t : ℂ) := w^j.val * (f t / P.eval t * dividedCoeff k P j t)
  have b (j) : ContinuousOn (B j) (sphere 0 r) := by
    refine continuousOn_const.mul (c.mul ?_)
    unfold dividedCoeff
    apply continuousOn_finsetSum
    intro i _
    by_cases a : j.val < i <;> simp only [a,↓reduceIte] <;> fun_prop
  have l : CircleIntegrable (fun t => P.eval w * (f t / P.eval t / (t-w))) 0 r :=
    (continuousOn_const.mul (c.div (continuousOn_id.sub continuousOn_const) ne)).circleIntegrable hr.le
  have s : CircleIntegrable (fun t => ∑ j, B j t) 0 r :=
    (continuousOn_finsetSum _ fun j _ => b j).circleIntegrable hr.le
  have e : (∮ t in C(0,r), f t / (t-w)) =
      ∮ t in C(0,r), P.eval w * (f t / P.eval t / (t-w)) + ∑ j, B j t := by
    apply circleIntegral.integral_congr hr.le
    intro t ht
    have q := p175_l43 P d w t
    have y : (∑ j, B j t) = f t / P.eval t * ∑ j : Fin k, w^j.val * dividedCoeff k P j t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by unfold B; ring
    dsimp only
    rw [y]
    field_simp [a t ht,ne t ht]
    linear_combination -f t * q
  rw [Chapter00.p011_l04 h m,e,circleIntegral.integral_add l s,
    circleIntegral.integral_const_mul,circleIntegral.integral_fun_sum
      (f := B) (fun j _ => (b j).circleIntegrable hr.le),low,eval_finsetSum,mul_add]
  congr 1
  · unfold contour; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    rw [eval_monomial,contour,circleIntegral.integral_const_mul]
    ring
abbrev CauchyDivisionIdentity := @p175_l33

theorem p176_l05 {z w : ℂ} (a : z ∈ ball (0:ℂ) 1) (b : w ∈ ball (0:ℂ) 1) :
    contour 1 (fun t => (Complex.exp z + z^4 * Complex.exp t + z*t^2 * Complex.exp t + z*t) /
      (t^2+z^3) / (t-w)) = z * Complex.exp w := by
  let f (t : ℂ) := Complex.exp z + z^4 * Complex.exp t + z*t^2 * Complex.exp t + z*t
  let P := universal (![z^3,0] : Space 2)
  let S := low (![Complex.exp z,z] : Space 2)
  let Q (v : ℂ) := contour 1 (fun t => f t / P.eval t / (t-v))
  let R := low (fun j => contour 1 (fun t => f t / P.eval t * dividedCoeff 2 P j t))
  obtain ⟨mon,deg⟩ := (universal_distinguished 2).2.2.1 (![z^3,0] : Space 2) trivial
  have val (t : ℂ) : P.eval t = t^2+z^3 := by
    simp [P,universal,low,Fin.sum_univ_two]
  have roots (t) (l : t ∈ P.roots) : t ∈ ball (0:ℂ) 1 := by
    have h : t^2 = -(z^3) := eq_neg_iff_add_eq_zero.mpr ((val t).symm.trans (isRoot_of_mem_roots l))
    have q : ‖t‖^2 < 1 := by
      rw [← norm_pow,h,norm_neg,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by simpa [mem_ball] using a) (by decide)
    simpa [mem_ball] using (show ‖t‖ < 1 by nlinarith)
  have ne (t) (l : t ∈ sphere (0:ℂ) 1) : P.eval t ≠ 0 := fun e =>
    (mem_ball.mp (roots _ ((mem_roots mon.ne_zero).mpr e))).ne (mem_sphere.mp l)
  have df : Differentiable ℂ f := by unfold f; fun_prop
  have dq : DifferentiableOn ℂ Q (ball 0 1) := by
    intro v hv
    refine DifferentiableAt.differentiableWithinAt (contour_diff
      (G := fun y : ℂ × ℂ => f y.2 / P.eval y.2 / (y.2-y.1)) one_pos ?_)
    intro t ht
    have p := P.differentiable.comp (differentiable_snd (𝕜 := ℂ) (E := ℂ))
    have u : Continuous (fun y : ℂ × ℂ => y.2-y.1) := by fun_prop
    have e : t-v ≠ 0 := sub_ne_zero.mpr fun q => (mem_ball.mp hv).ne (q ▸ mem_sphere.mp ht)
    filter_upwards [(p.continuous.continuousAt (x := (v,t))).eventually_ne (ne _ ht),
      (u.continuousAt (x := (v,t))).eventually_ne e] with y i j
    simp only [div_eq_mul_inv]
    exact (((df _).comp y (f := Prod.snd) differentiableAt_snd).mul ((p y).inv i)).mul
      ((differentiableAt_snd.sub differentiableAt_fst).inv j)
  have eq (v) (l : v ∈ ball (0:ℂ) 1) :
      Q v * P.eval v + R.eval v = z * Complex.exp v * P.eval v + S.eval v := by
    rw [show Q v * P.eval v + R.eval v = f v from
      (p175_l33 (f := f) one_pos ⟨df.differentiableOn,df.continuous.continuousOn⟩ P deg ne l).symm,
      val,show S.eval v = z*v+Complex.exp z by simp [S,low,Fin.sum_univ_two,add_comm]]
    exact (p176_l03 z v).1
  have k : P.degree = ((2 : ℕ) : WithBot ℕ) := (degree_eq_iff_natDegree_eq mon.ne_zero).mpr deg
  have res := (remainder_unique (P := P) (R := R) (S := S) (v := fun v => z * Complex.exp v)
    isOpen_ball mon roots (by rw [k]; exact low_degree _) (by rw [k]; exact low_degree _)
    dq (by fun_prop) eq).2 b
  simpa only [Q,f,val] using res
abbrev UnitCircleDivisionExample := @p176_l05

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
