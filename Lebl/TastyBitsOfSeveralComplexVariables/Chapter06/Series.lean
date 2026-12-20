import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Germs
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Kernels
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Cartan
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology
variable {n : ℕ} {p : Space n} {f g : Space n → ℂ} {c b : MultiIndex n → ℂ}

def Expands (p : Space n) (c : MultiIndex n → ℂ) (f : Space n → ℂ) :=
  ∀ᶠ z in 𝓝 p, p019_l57 c p z (f z)

lemma expands_taylor (d : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) :
    Expands p (p022_l31 f p) f := by
  obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp d
  let R : Radius n := ⟨fun _ => r/2, fun _ => half_pos h⟩
  have a : closure (definition_1_1_1 p R) ⊆ {x | DifferentiableAt ℂ f x} := by
    rw [p013_l21 p (half_pos h)]
    exact closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self h)).trans s)
  have d' : DifferentiableOn ℂ f (closure (definition_1_1_1 p R)) :=
    fun _ hx => (show DifferentiableAt ℂ f _ from a hx).differentiableWithinAt
  exact (eventually_mem_set.mpr ((box_open p R).mem_nhds
    (show p ∈ definition_1_1_1 p R from fun i => mem_ball_self (R.property i)))).mono
    fun _ hx => (theorem_1_2_1 d'.continuousOn
      (of_joint (box_open p R) (d'.mono subset_closure))).1 _ hx

lemma unique_coeff (h : Expands p c f) : c = p022_l31 f p := by
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp h
  exact p022_l39 (r := ⟨fun _ => r,fun _ => rp⟩)
    (fun z hz => s (by rwa [← p013_l21 p rp]))

lemma expands_diff (h : Expands p c f) : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x := by
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp h
  let R : Radius n := ⟨fun _ => r,fun _ => rp⟩
  have a : ∀ z ∈ definition_1_1_1 p R, p019_l57 c p z (f z) :=
    fun z hz => s (by rwa [← p013_l21 p rp])
  have o := box_open p R
  have d := joint o (theorem_1_2_1_converse o (fun _ => uniform_series (ordinary p R) a))
  filter_upwards [o.mem_nhds (show p ∈ definition_1_1_1 p R from
    fun i => mem_ball_self (R.property i))] with x hx using d.differentiableAt (o.mem_nhds hx)

def Convergent (p : Space n) := {c : MultiIndex n → ℂ // ∃ f, Expands p c f}

def sumGerm (p : Space n) (C : Convergent p) : O p :=
  germ p C.property.choose (expands_diff C.property.choose_spec)

lemma sumGerm_eq (C : Convergent p) (h : Expands p C.val f) :
    (sumGerm p C).val = (f : Germ (𝓝 p) ℂ) := by
  change (C.property.choose : Germ (𝓝 p) ℂ) = _
  exact Germ.coe_eq.mpr ((C.property.choose_spec.and h).mono fun _ t => t.1.unique t.2)

lemma sums_iff (C : Convergent p) (d : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) :
    sumGerm p C = germ p f d ↔ Expands p C.val f := by
  refine ⟨fun e => ?_,fun h => Subtype.ext (sumGerm_eq C h)⟩
  have t : C.property.choose =ᶠ[𝓝 p] f := Germ.coe_eq.mp (congrArg Subtype.val e)
  filter_upwards [C.property.choose_spec,t] with x hx ex
  rwa [← ex]

def seriesEquiv (p : Space n) : Convergent p ≃ O p :=
  Equiv.ofBijective (sumGerm p) <| by
    constructor
    · intro A B h
      have e := (sums_iff A (expands_diff B.property.choose_spec)).mp h
      exact Subtype.ext ((unique_coeff e).trans (unique_coeff B.property.choose_spec).symm)
    · intro a
      obtain ⟨f,d,rfl⟩ := represent a
      exact ⟨⟨_,f,expands_taylor d⟩,(sums_iff _ d).mpr (expands_taylor d)⟩

instance (p : Space n) : CommRing (Convergent p) := (seriesEquiv p).commRing

def convolution (c b : MultiIndex n → ℂ) (α : MultiIndex n) :=
  ∑' ij : {ij : MultiIndex n × MultiIndex n | ij.1 + ij.2 = α}, c ij.val.1 * b ij.val.2

lemma expands_mul (h : Expands p c f) (k : Expands p b g) :
    Expands p (convolution c b) (f*g) := by
  filter_upwards [h,k] with z u v
  have a := u.summable.norm
  have d := v.summable.norm
  have t := (summable_mul_of_summable_norm a d).hasSum
  rw [← tsum_mul_tsum_of_summable_norm a d,u.tsum_eq,v.tsum_eq] at t
  have m := t.tsum_fiberwise (fun ij => ij.1 + ij.2)
  convert! m using 1
  funext α
  rw [p019_l30,convolution,← tsum_mul_right]
  apply tsum_congr
  intro ij
  have eq : ij.val.1 + ij.val.2 = α := ij.property
  simp only [p019_l30,p018_l35,← eq,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  ring

-- Transport the laws, then identify the transported operations on coefficients.
theorem exercise_6_1_6 (p : Space n) :
    ∃ e : Convergent p ≃+* O p, (∀ C, e C = sumGerm p C) ∧
      ∀ A B : Convergent p, (A+B).val = A.val+B.val ∧
        (A*B).val = convolution A.val B.val := by
  let e : Convergent p ≃+* O p := (seriesEquiv p).ringEquiv
  refine ⟨e,fun _ => rfl,fun A B => ?_⟩
  obtain ⟨f,h⟩ := A.property
  obtain ⟨g,k⟩ := B.property
  have a : Expands p (A.val+B.val) (f+g) := by
    filter_upwards [h,k] with z u v
    unfold p019_l57 at *
    unfold p019_l30 at *
    simpa [add_mul,Pi.add_def] using u.add v
  have b := expands_mul h k
  have s : (e A).val = (f : Germ (𝓝 p) ℂ) := sumGerm_eq A h
  have t : (e B).val = (g : Germ (𝓝 p) ℂ) := sumGerm_eq B k
  have ea : e (A+B) = germ p (f+g) (expands_diff a) := by
    rw [map_add]; exact Subtype.ext (congrArg₂ (· + ·) s t)
  have eb : e (A*B) = germ p (f*g) (expands_diff b) := by
    rw [map_mul]; exact Subtype.ext (congrArg₂ (· * ·) s t)
  exact ⟨(unique_coeff ((sums_iff (A+B) _).mp ea)).trans (unique_coeff a).symm,
    (unique_coeff ((sums_iff (A*B) _).mp eb)).trans (unique_coeff b).symm⟩
abbrev ConvergentSeriesIsomorphism := @exercise_6_1_6

theorem p169_l10 (d : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) :
    ∀ᶠ z in 𝓝 p, HasSum (fun k => p037_l34 k (p022_l31 f p) (z-p)) (f z) ∧
      ∀ k, ((p018_l79 (n := n)) ⁻¹' {k}).Finite ∧ p037_l23 k (p037_l34 k (p022_l31 f p)) :=
  (expands_taylor d).mono fun _ h => p037_l28 h
abbrev LocalHomogeneousExpansion := @p169_l10

def definition_6_2_1 (p : Space n) (f : Space n → ℂ) : ℕ∞ :=
  ⨅ α : MultiIndex n, ⨅ _ : p022_l31 f p α ≠ 0, (p018_l79 α : ℕ∞)
abbrev VanishingOrder := @definition_6_2_1

theorem p169_l27 {k : ℕ} : definition_6_2_1 p f = k ↔
    (∀ α, p018_l79 α < k → p018_l62 α f p = 0) ∧
    ∃ α, p018_l79 α = k ∧ p018_l62 α f p ≠ 0 := by
  have nz (α : MultiIndex n) : (p018_l82 α : ℂ) ≠ 0 := by
    unfold p018_l82; exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)
  have lower (j : ℕ) : (j:ℕ∞) ≤ definition_6_2_1 p f ↔
      ∀ α, p018_l79 α < j → p018_l62 α f p = 0 := by
    simp only [definition_6_2_1,le_iInf_iff,p022_l31,mul_eq_zero,inv_eq_zero,nz,false_or,
      Nat.cast_le]
    exact forall_congr' fun α => (not_imp_comm.trans (by simp [show p018_l82 α ≠ 0 by exact_mod_cast nz α]))
  constructor
  · intro e
    refine ⟨(lower k).mp e.ge,?_⟩
    by_contra! a
    have bad := (lower (k+1)).mpr (fun α h =>
      (Nat.lt_succ_iff.mp h).eq_or_lt.elim (a α) ((lower k).mp e.ge α))
    rw [e,Nat.cast_le] at bad
    omega
  · rintro ⟨l,α,d,a⟩
    refine le_antisymm ?_ ((lower k).mpr l)
    exact iInf_le_of_le α (iInf_le_of_le (by simp [p022_l31,nz,a]) (by rw [d]))
abbrev FirstNonzeroPartial := @p169_l27

theorem p169_l26 (d : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x) :
    definition_6_2_1 p f = ⊤ ↔ f =ᶠ[𝓝 p] 0 := by
  constructor
  · intro e
    have a (α) : p022_l31 f p α = 0 := by
      by_contra b
      have t : definition_6_2_1 p f ≤ (p018_l79 α : ℕ∞) :=
        iInf_le_of_le α (iInf_le _ b)
      simp [e] at t
    filter_upwards [expands_taylor d] with z h
    simpa [p019_l30,a] using h.tsum_eq.symm
  · intro e
    have zero : Expands p 0 f := by
      filter_upwards [e] with z hz
      unfold p019_l57 p019_l30
      simp [hz]
    simp [definition_6_2_1,← unique_coeff zero]
abbrev InfiniteOrderIffZeroGerm := @p169_l26

theorem p169_l30 {f : ℂ → ℂ} {k : ℕ} (d : AnalyticAt ℂ f 0)
    (h : analyticOrderAt f 0 = k) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ ∀ᶠ z in 𝓝 0, u z ≠ 0 ∧ f z = z^k * u z := by
  obtain ⟨u,a,b,e⟩ := d.analyticOrderAt_eq_natCast.mp h
  exact ⟨u,a,by simpa [smul_eq_mul] using (a.continuousAt.eventually_ne b).and e⟩
abbrev PlaneUnitFactorization := @p169_l30

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
