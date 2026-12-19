import Trench.IntroductionToRealAnalysis.Chapter05.Hessian
import Trench.IntroductionToRealAnalysis.Chapter05.AxisPatches
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Filter Set Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial IteratedPartial Mixed)
variable {n k : ℕ} {f : E n → ℝ} {S : Set (E n)} {r : ℝ}

theorem scaledEntry (h : p367_l61 S f r) (d : ∀ x ∈ S, ∀ i, HasPartial f (part f x i) x i)
    (i : Fin n) : p367_l61 S (slice f i) (r-1) := by
  refine ⟨h.1,fun x hx t ht tx => ?_⟩
  have a (z) (hz : z ∈ S) : HasPartial f (slice f i z) z i := d z hz i
  have p : HasDerivAt (fun s : ℝ => f (t • x+s • (t • axis i))) (t*slice f i (t • x)) 0 :=
    (a _ tx).smul t
  have q : HasDerivAt (fun s : ℝ => f (t • x+s • (t • axis i))) (t^r*slice f i x) 0 := by
    apply (HasDerivAt.const_mul (t^r) (show HasDerivAt (fun s : ℝ => f (x+s • axis i))
      (slice f i x) 0 from a x hx)).congr_of_eventuallyEq
    have c : Tendsto (fun s : ℝ => x+s • axis i) (𝓝 0) (𝓝 x) := by
      simpa [path] using (pathDeriv x (axis i) 0).continuousAt.tendsto
    filter_upwards [c.eventually (h.1.mem_nhds hx),
      (c.const_smul t).eventually (h.1.mem_nhds tx)] with s hs hts
    rw [smul_comm s t,← smul_add]; exact h.2 _ hs t ht hts
  rw [Real.rpow_sub_one ht.ne']
  apply mul_left_cancel₀ ht.ne'
  rw [p.unique q]; field_simp

theorem scaledList (h : p367_l61 S f r) (l : List (Fin n))
    (d : ∀ x ∈ S, through l.length f x) :
    p367_l61 S (IteratedPartial f l) (r-l.length) ∧
    ∀ x ∈ S, DifferentiableAt ℝ (IteratedPartial f l) x := by
  induction l generalizing r f with
  | nil => simpa using (show p367_l61 S f r ∧ ∀ x ∈ S, DifferentiableAt ℝ f x from ⟨h,d⟩)
  | cons i l ih =>
    have u (x) (hx : x ∈ S) (j) : HasPartial f (part f x j) x j := by
      have w := (d x hx).1.hasFDerivAt.hasLineDerivAt (axis j)
      rw [show part f x j = _ from w.lineDeriv]
      exact w
    have a := ih (scaledEntry h u i) (fun x hx => (d x hx).2 i)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,show r-(l.length+1:ℝ) = r-1-l.length by ring]
    exact a

theorem p363_l04 (h : p362_l55 k f) :
    (∀ x (t : ℝ), f (t • x) = t^k*f x) ∧ ∀ j x, through j f x := by
  obtain ⟨_,a,_,e⟩ := h
  constructor
  · intro x t
    rw [e,e x,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [PiLp.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,(Finset.mem_piAntidiag.mp hu).1]
    ring
  · intro j
    apply smoothThrough
    rw [show f = _ from funext e]
    fun_prop

theorem p363_l12 (h : p362_l55 k f) (o : Odd k) : ¬p363_l06 f := by
  classical
  apply (p363_l05 h.1 (p363_l04 h).1 _).2.2 o
  obtain ⟨_,a,⟨r,hr,ar⟩,e⟩ := h
  let d := fun u : Fin n → ℕ => Finsupp.ofSupportFinite u (Set.toFinite _)
  have inj : Function.Injective d := by
    intro u v he
    exact funext fun i => congrArg (fun q : Fin n →₀ ℕ => q i) he
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ u ∈ Finset.univ.piAntidiag k, MvPolynomial.monomial (d u) (a u)
  have c : MvPolynomial.coeff (d r) P = a r := by
    simp [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,inj.eq_iff,hr]
  by_contra! z
  have zero : P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero,← z (WithLp.toLp 2 x),e]
    unfold P
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    rfl
  exact ar (by rw [← c,zero]; simp)

theorem exercise_5_4_22 (h : p362_l55 k f) (l : List (Fin n)) :
    p367_l61 univ (IteratedPartial f l) ((k:ℝ)-l.length) ∧
    (k < l.length → IteratedPartial f l = 0) := by
  have a := p363_l04 h
  have u : p367_l61 univ f k := ⟨isOpen_univ,fun x _ t _ _ => by
    rw [Real.rpow_natCast,a.1]⟩
  obtain ⟨p,b⟩ := scaledList u l (fun x _ => a.2 _ x)
  refine ⟨p,fun hk => ?_⟩
  funext x
  let q := IteratedPartial f l
  have c : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => t • x) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have z := ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).pow
    (l.length-k)).mul ((b 0 trivial).continuousAt.tendsto.comp c)
  rw [zero_pow (by omega),zero_mul] at z
  have w : Tendsto (fun _ : ℝ => q x) (𝓝[>] 0) (𝓝 0) := by
    apply z.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have e : 0 < t := ht
    change t^(l.length-k) * q (t • x) = q x
    rw [show q (t • x) = _ from p.2 x trivial t e trivial,
      ← Real.rpow_natCast,Nat.cast_sub hk.le,← mul_assoc,← Real.rpow_add e]
    ring_nf; simp
  exact tendsto_nhds_unique tendsto_const_nhds w

theorem exercise_5_4_23 (h : p367_l61 S f r) (d : allPartials S f)
    {x : E n} (hx : x ∈ S) :
    definition_5_4_7 k f x x = (∏ j ∈ Finset.range k, (r-j))*f x := by
  induction k generalizing f r with
  | zero => simp [definition_5_4_7]
  | succ k ih =>
    have p := eulerByAxes h d hx
    rw [definition_5_4_7,Finset.prod_range_succ']
    simp_rw [show ∀ i, definition_5_4_7 k (slice f i) x x =
        (∏ j ∈ Finset.range k, (r-1-j))*slice f i x from
      fun i => ih (scaledEntry h (d []) i) (d.next i)]
    simp only [mul_assoc,← Finset.mul_sum,Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,
      show ∀ j : ℝ, r-(j+1) = r-1-j from fun j => by ring]
    rw [show (∑ i, slice f i x*x i) = r*f x by simpa [slice,mul_comm] using p]
    ring

theorem p369_l39 (h : p367_l61 S f r) (d : allPartials S f)
    {x : E n} (hx : x ∈ S) :
    (∑ i, ∑ j, x i*x j*Mixed f j i x) = r*(r-1)*f x ∧
    (∑ i, ∑ j, ∑ l, x i*x j*x l*IteratedPartial f [i,j,l] x) = r*(r-1)*(r-2)*f x := by
  have a := exercise_5_4_23 (k := 2) h d hx
  have b := exercise_5_4_23 (k := 3) h d hx
  constructor
  · convert a using 1
    · simp only [definition_5_4_7,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      change _ = Mixed f j i x*x j*x i; ring
    · norm_num [Finset.prod_range_succ]
  · convert b using 1
    · simp only [definition_5_4_7,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro l _
      change _ = IteratedPartial f [i,j,l] x*x l*x j*x i; ring
    · norm_num [Finset.prod_range_succ]

abbrev PolynomialScalingAndRegularity := @p363_l04 -- 362:55-363:6
abbrev NonzeroOddPolynomialHasBothSigns := @p363_l12 -- 363:10-12
abbrev DegreeDropAndEventualAnnihilation := @exercise_5_4_22 -- 369:23-35
abbrev EulerFallingFactorial := @exercise_5_4_23 -- 369:36-54
abbrev EulerQuadraticAndCubicContractions := @p369_l39 -- 369:39-53

end Trench.IntroductionToRealAnalysis.Chapter05
