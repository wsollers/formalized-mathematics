import Trench.IntroductionToRealAnalysis.Chapter05.Remainders
import Trench.IntroductionToRealAnalysis.Chapter05.Interchange
import Trench.IntroductionToRealAnalysis.Chapter03.Fundamental
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Real Asymptotics
open scoped Topology RealInnerProductSpace
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial p040_l11 Mixed)
variable {m n : ℕ} {f : E n → ℝ} {g : E m → E n} {u : E m}

abbrev definition_5_4_1 := @differentiableAt_piLp

theorem expand {x : E n} (d : DifferentiableAt ℝ f x) (v : E n) :
    fderiv ℝ f x v = ∑ i, part f x i*v i :=
  (d.hasFDerivAt.hasLineDerivAt v).unique (exercise_5_3_19_a d v)

theorem component (d : DifferentiableAt ℝ g u) (i : Fin n) (v : E m) :
    fderiv ℝ (fun z => g z i) u v = fderiv ℝ g u v i := by
  exact congrArg (fun A : E m →L[ℝ] ℝ => A v) (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (g u) i).comp u d.hasFDerivAt).fderiv)

def jacSize (g : E m → E n) (u : E m) :=
  √(∑ i, ∑ j, part (fun z => g z i) u j ^ 2)

theorem lemma_5_4_2 (d : DifferentiableAt ℝ g u) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ y in 𝓝[≠] u, ‖g y-g u‖ / ‖y-u‖ < jacSize g u + ε := by
  have b (v : E m) : ‖fderiv ℝ g u v‖ ≤ jacSize g u * ‖v‖ := by
    apply le_of_sq_le_sq _ (by unfold jacSize; positivity)
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,jacSize,Real.sq_sqrt (by positivity),
      Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    let w : E m := WithLp.toLp 2 (part (fun z => g z i) u)
    have a := abs_real_inner_le_norm w v
    rw [← component d,expand ((differentiableAt_piLp 2).mp d i)]
    have q := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs,mul_pow,EuclideanSpace.real_norm_sq_eq] at q
    simpa [w,PiLp.inner_apply,Real.inner_apply,mul_comm] using q
  have o := (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp d.hasFDerivAt)) (half_pos e)
  filter_upwards [o.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y p hy
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (show y ≠ u from hy))
  rw [div_lt_iff₀ h]
  have a := norm_add_le (g y-g u-fderiv ℝ g u (y-u)) (fderiv ℝ g u (y-u))
  rw [sub_add_cancel] at a
  nlinarith [b (y-u),mul_pos e h]

theorem theorem_5_4_3 (d : DifferentiableAt ℝ g u) (h : DifferentiableAt ℝ f (g u)) :
    jet (f ∘ g) u (fun v => ∑ i, part f (g u) i*fderiv ℝ (fun z => g z i) u v) := by
  refine ⟨h.comp u d,fun v => ?_⟩
  rw [fderiv_comp u h d,ContinuousLinearMap.comp_apply,expand h]
  simp_rw [component d]

theorem corollary_5_4_4 (d : DifferentiableAt ℝ g u) (h : DifferentiableAt ℝ f (g u))
    (i : Fin m) : HasPartial (f ∘ g) (∑ j, part f (g u) j*part (fun z => g z j) u i) u i := by
  have a (j) : fderiv ℝ (fun z => g z j) u (axis i) = part (fun z => g z j) u i :=
    (((differentiableAt_piLp 2).mp d j).hasFDerivAt.hasLineDerivAt (axis i)).lineDeriv.symm
  simpa only [a] using (theorem_5_4_3 d h).rate (axis i)

theorem p353_l77 (d : DifferentiableAt ℝ g u) (h : DifferentiableAt ℝ f (g u)) (v : E m) :
    fderiv ℝ (f ∘ g) u v =
      ∑ j, part f (g u) j * (∑ i, part (fun z => g z j) u i * v i) ∧
    fderiv ℝ (f ∘ g) u v =
      ∑ i, (∑ j, part f (g u) j * part (fun z => g z j) u i) * v i := by
  constructor
  · rw [(theorem_5_4_3 d h).2 v]
    exact Finset.sum_congr rfl fun j _ => congrArg (part f (g u) j * ·)
      (expand ((differentiableAt_piLp 2).mp d j) v)
  · rw [expand (h.comp u d)]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * v i) (corollary_5_4_4 d h i).lineDeriv

theorem p355_l03 (i k : Fin m)
    (d : ∀ᶠ z in 𝓝 u, DifferentiableAt ℝ g z)
    (h : ∀ᶠ z in 𝓝 u, DifferentiableAt ℝ f (g z))
    (p : ∀ j, DifferentiableAt ℝ (fun y => part f y j) (g u))
    (q : ∀ j, HasPartial (fun z => part (fun w => g w j) z i)
        (Mixed (fun w => g w j) k i u) u k) :
    HasPartial (fun z => part (f ∘ g) z i)
      (∑ j, ((∑ l, Mixed f l j (g u)*part (fun w => g w l) u k) *
        part (fun w => g w j) u i + part f (g u) j * Mixed (fun w => g w j) k i u)) u k := by
  have a : (fun z => part (f ∘ g) z i) =ᶠ[𝓝 u]
      (fun z => ∑ j, part f (g z) j * part (fun w => g w j) z i) :=
    (d.and h).mono fun _ hz => (corollary_5_4_4 hz.1 hz.2 i).lineDeriv
  apply HasLineDerivAt.congr_of_eventuallyEq _ a
  have t (j) := HasDerivAt.mul (corollary_5_4_4 d.self_of_nhds (p j) k) (q j)
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt at *
  simpa only [Function.comp_apply,zero_smul,add_zero,Pi.mul_apply] using!
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => t j)

theorem p356_l103 {c : ℝ → E n} {t : ℝ} {v : E n}
    (d : HasDerivAt c v t) (h : DifferentiableAt ℝ f (c t)) :
    HasDerivAt (fun s => f (c s)) (∑ i, part f (c t) i*v i) t := by
  rw [← expand h]
  exact h.hasFDerivAt.comp_hasDerivAt t d

def path (x v : E n) (t : ℝ) := x+t • v

theorem pathDeriv (x v : E n) (t : ℝ) : HasDerivAt (path x v) v t := by
  unfold path; simpa using! ((hasDerivAt_id' t).smul_const v).const_add x

theorem theorem_5_4_5_corrected {x y : E n} (ne : x ≠ y)
    (a : ContinuousWithinAt f (segment ℝ x y) x) (b : ContinuousWithinAt f (segment ℝ x y) y)
    (d : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f (path x (y-x) t)) :
    ∃ z ∈ openSegment ℝ x y, z ≠ x ∧ z ≠ y ∧ f y-f x = fderiv ℝ f z (y-x) ∧
      f y-f x = ∑ i, part f z i*(y i-x i) := by
  let c := path x (y-x)
  have c0 : c 0 = x := by simp [c,path]
  have c1 : c 1 = y := by simp [c,path]
  have stay : MapsTo c (Icc 0 1) (segment ℝ x y) := by
    rw [p298_l22]
    exact fun t ht => ⟨t,ht,rfl⟩
  have l : ContinuousOn (f ∘ c) (Icc 0 1) := by
    intro t ht
    have e : ContinuousWithinAt f (segment ℝ x y) (c t) := by
      rcases ht.1.eq_or_lt with rfl|s
      · rwa [c0]
      rcases ht.2.eq_or_lt with rfl|r
      · rwa [c1]
      exact (d _ ⟨s,r⟩).continuousAt.continuousWithinAt
    exact e.comp (pathDeriv _ _ _).continuousAt.continuousWithinAt stay
  obtain ⟨t,h,e⟩ := exists_hasDerivAt_eq_slope (f ∘ c)
    (fun t => fderiv ℝ f (c t) (y-x)) zero_lt_one l
    (fun t ht => (d t ht).hasFDerivAt.comp_hasDerivAt t (pathDeriv _ _ _))
  simp [c0,c1, -map_sub] at e
  refine ⟨c t,⟨1-t,t,sub_pos.mpr h.2,h.1,by ring,by unfold c path; module⟩,?_,?_,e.symm,?_⟩
  · intro p
    exact (smul_ne_zero h.1.ne' (sub_ne_zero.mpr ne.symm)) (add_eq_left.mp p)
  · intro p
    apply smul_ne_zero (sub_pos.mpr h.2).ne' (sub_ne_zero.mpr ne.symm)
    change x+t • (y-x) = y at p
    rw [sub_smul,one_smul]
    exact sub_eq_zero.mpr (eq_sub_iff_add_eq'.mpr p).symm
  · exact e.symm.trans (expand (d t h) (y-x))

theorem theorem_5_4_5_counterexample (x : E 2) :
    Differentiable ℝ (fun _ : E 2 => (0:ℝ)) ∧ ¬∃ z ∈ segment ℝ x x, z ≠ x := by
  exact ⟨differentiable_const _,by simp [p298_l22,definition_5_1_10]⟩

theorem corollary_5_4_6 {S : Set (E n)} (o : IsOpen S) (c : IsPreconnected S)
    (h : ∀ x ∈ S, p345_l09 f x) {x y : E n} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  have d (x) (hx : x ∈ S) : HasFDerivAt (𝕜 := ℝ) f 0 x := by
    have v : ∀ᶠ z in 𝓝 x, ∀ i, part f z i = 0 :=
      (eventually_mem_set.mpr (o.mem_nhds hx)).mono fun z hz i => (h z hz i).lineDeriv
    have l := theorem_5_3_10 (x := x) (f := f)
      ((eventually_mem_set.mpr (o.mem_nhds hx)).mono fun z hz i => by rw [show part f z i = 0 from (h z hz i).lineDeriv]; exact h z hz i)
      (fun i => continuousAt_const.congr (v.mono fun z hz => (hz i).symm))
    simpa [v.self_of_nhds,p335_l10] using l
  exact o.is_const_of_fderiv_eq_zero c (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
    (fun {z} hz => (d z hz).fderiv) hx hy

theorem exercise_5_4_1 {A : Set (E m)} {B : Set (E n)} (a : u ∈ interior A)
    (b : g u ∈ interior B) (d : DifferentiableAt ℝ g u) : u ∈ interior (A ∩ g ⁻¹' B) :=
  mem_interior_iff_mem_nhds.mpr (inter_mem (mem_interior_iff_mem_nhds.mp a)
    (d.continuousAt (mem_interior_iff_mem_nhds.mp b)))

open Lebl.BasicAnalysis1.Chapter05 (area lemma_5_2_7)

theorem exercise_5_4_7 {a b F : ℝ → ℝ} {x s t : ℝ}
    (c : Continuous F) (p : HasDerivAt a s x) (q : HasDerivAt b t x) :
    HasDerivAt (fun z => area F (a z) (b z)) (F (b x)*t-F (a x)*s) x := by
  have h (z : ℝ) : HasDerivAt (area F 0) (F z) z := by
    let r := |z|+1
    have u : 0 < r := by unfold r; positivity
    have v : z ∈ Ioo (-r) r := by
      unfold r; constructor <;> linarith [le_abs_self z,neg_le_abs z]
    have i := lemma_5_2_7 (neg_le_self u.le) c.continuousOn
    exact (Chapter03.theorem_3_3_11 i ⟨neg_nonpos.mpr u.le,u.le⟩
      (Ioo_subset_Icc_self v) c.continuousAt.continuousWithinAt).hasDerivAt
        (Icc_mem_nhds v.1 v.2)
  apply (((h _).comp x q).sub ((h _).comp x p)).congr_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  let r := |a z|+|b z|
  have u : 0 ≤ r := by unfold r; positivity
  have i := lemma_5_2_7 (neg_le_self u) c.continuousOn
  have e := Chapter03.exercise_3_3_9 i (show (0:ℝ) ∈ Icc (-r) r from ⟨neg_nonpos.mpr u,u⟩)
    (show a z ∈ Icc (-r) r by unfold r; constructor <;> linarith [le_abs_self (a z),neg_le_abs (a z),abs_nonneg (b z)])
    (show b z ∈ Icc (-r) r by unfold r; constructor <;> linarith [le_abs_self (b z),neg_le_abs (b z),abs_nonneg (a z)])
  change area F (a z) (b z) = area F 0 (b z)-area F 0 (a z)
  linarith

def p367_l61 (S : Set (E n)) (f : E n → ℝ) (r : ℝ) := IsOpen S ∧
  ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S → f (t • x) = t^r*f x

theorem exercise_5_4_8 {S : Set (E n)} {x : E n} {r : ℝ}
    (h : p367_l61 S f r) (hx : x ∈ S) (d : DifferentiableAt ℝ f x) :
    ∑ i, x i*part f x i = r*f x := by
  have a := (hasDerivAt_id' (1:ℝ)).smul_const x
  have p := p356_l103 (f := f) a (by simpa using d)
  have q := ((hasDerivAt_id' (1:ℝ)).rpow_const (p := r) (Or.inl one_ne_zero)).mul_const (f x)
  have s : (fun t : ℝ => f (t • x)) =ᶠ[𝓝 1] (fun t => t^r*f x) := by
    filter_upwards [lt_mem_nhds zero_lt_one,
      a.continuousAt.preimage_mem_nhds (h.1.mem_nhds (by simpa using hx))] with t ht k
    exact h.2 x hx t ht k
  simpa [mul_comm] using p.unique (q.congr_of_eventuallyEq s)

abbrev VectorDifferentiabilityByComponents := @definition_5_4_1 -- 349:17-19
abbrev FrobeniusLocalIncrementBound := @lemma_5_4_2 -- 349:21-350:50
abbrev ChainRuleOnDifferentials := @theorem_5_4_3 -- 350:52-351:34
abbrev ChainRuleEntry := @corollary_5_4_4 -- 352:23-353:47
abbrev ColumnCollectionInTheChainRule := @p353_l77 -- 353:77-354:10
abbrev SecondCompositeEntry := @p355_l03 -- 355:3-122
abbrev VelocityContraction := @p356_l103 -- 356:103-114
abbrev MeanValueAlongAChord := @theorem_5_4_5_corrected -- 357:3-31
abbrev NoInteriorWitnessOnACollapsedChord := @theorem_5_4_5_counterexample -- 357:3-12
abbrev ZeroPartialsOnAnOpenRegion := @corollary_5_4_6 -- 357:32-358:6
abbrev InteriorOfCompositeDomain := @exercise_5_4_1 -- 366:40-42
abbrev TwoMovingIntegralEndpoints := @exercise_5_4_7 -- 367:52-59
abbrev PositiveScaleHomogeneityOnDomain := @p367_l61 -- 367:61-368:3
abbrev EulerContraction := @exercise_5_4_8 -- 367:60-368:9

end Trench.IntroductionToRealAnalysis.Chapter05
