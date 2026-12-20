import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.UniformEquations
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.BigOperators

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Chapter01
open scoped Topology
variable {n k : ℕ} {X : Set (Space n)}

theorem exercise_6_5_4_terms (cone : ∀ x ∈ X, ∀ t : ℂ, t • x ∈ X)
    {f : Space n → ℂ} (df : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x)
    (v : germ 0 f df ∈ VanishingIdeal 0 X) (z : Space n) (m : z ∈ X) (k : ℕ) :
    p037_l34 k (p022_l31 f 0) z = 0 := by
  let c (j : ℕ) := p037_l34 j (p022_l31 f 0) z
  have h : HasFPowerSeriesAt 0 (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have lim : Tendsto (fun t : ℂ => t • z) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℂ => t • z) by fun_prop).tendsto 0
    filter_upwards [lim.eventually (p169_l10 df),lim.eventually (mem_van.mp v)] with t a e
    have u := a.1
    rw [sub_zero,e (cone z m t)] at u
    have l (j) := (a.2 j).2 t z
    simpa only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,Pi.zero_apply,c,l] using u
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp h.eq_zero) k
abbrev ConeTaylorTermsVanish := @exercise_6_5_4_terms

def HomogeneousGerm (k : ℕ) (a : BaseRing n) :=
  ∃ P : MvPolynomial (Fin n) ℂ, p037_l23 k (fun x => MvPolynomial.eval x P) ∧
    a.val = p167_l09 0 (fun x => MvPolynomial.eval x P)

private lemma jet_step {a : Fin n → BaseRing n} (h : ∀ i, HomogeneousGerm k (a i)) :
    HomogeneousGerm (k+1) (∑ i, a i * coord 0 i) := by
  choose P d e using h
  let f (i : Fin n) (x : Space n) := MvPolynomial.eval x (P i)
  refine ⟨∑ i, P i * MvPolynomial.X i,?_,?_⟩
  · intro t x
    simp only [map_sum,map_mul,MvPolynomial.eval_X,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show MvPolynomial.eval (t • x) (P i) = t ^ k * MvPolynomial.eval x (P i) from d i t x,
      pow_succ]
    ring
  · have l : (fun x : Space n => MvPolynomial.eval x (∑ i, P i * MvPolynomial.X i)) =
        ∑ i, fun x => f i x * (x i - (0:Space n) i) := by
      funext x; simp [f,Finset.sum_apply]
    change (definition_6_1_2 _).subtype (∑ i, a i * coord 0 i) = _
    rw [l,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    change (a i).val * (coord 0 i).val = _
    rw [e i]; rfl

private lemma jet (a : BaseRing n) (k : ℕ) :
    ∃ b : Fin k → BaseRing n, (∀ i, HomogeneousGerm i.val (b i)) ∧
      a - ∑ i, b i ∈ maximal 0 ^ k := by
  induction k generalizing a with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [Ideal.one_eq_top]⟩
  | succ k ih =>
    let c := atPoint 0 a
    let C : BaseRing n := germ 0 (fun _ => c) (Eventually.of_forall fun _ => differentiableAt_const _)
    have m := exercise_6_4_1_b (a-C) (by rw [map_sub]; exact sub_self c)
    obtain ⟨u,e⟩ := Ideal.mem_span_range_iff_exists_fun.mp m
    choose B h t using fun i => ih (u i)
    let b : Fin (k+1) → BaseRing n := Fin.cons C (fun j : Fin k => ∑ i, B i j * coord 0 i)
    refine ⟨b,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨MvPolynomial.C c,?_,?_⟩
        · intro s x; simp
        · simp only [MvPolynomial.eval_C]; rfl
      | succ j =>
        simpa only [b,Fin.cons_succ,Fin.val_succ] using jet_step (fun i => h i j)
    · have s : ∑ i, (u i - ∑ j, B i j) * coord 0 i ∈ maximal 0 ^ k * maximal 0 :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (t i) (Ideal.subset_span (mem_range_self i))
      simp only [sub_mul,Finset.sum_mul,Finset.sum_sub_distrib,e] at s
      rw [pow_succ,Fin.sum_univ_succ]
      simp only [b,Fin.cons_succ,Fin.cons_zero,← sub_sub]
      rw [Finset.sum_comm]
      exact s

private lemma ray_jet {a : BaseRing n} {b : Fin k → BaseRing n}
    (h : ∀ i, HomogeneousGerm i.val (b i)) (r : a - ∑ i, b i ∈ maximal 0 ^ k)
    (m : a ∈ VanishingIdeal 0 X) (cone : ∀ x ∈ X, ∀ t : ℂ, t • x ∈ X) :
    ∀ i, b i ∈ VanishingIdeal 0 X := by
  choose P d e using h
  let Q (i : Fin k) (x : Space n) := MvPolynomial.eval x (P i)
  let T := germ (0:ℂ) id (Eventually.of_forall fun _ => differentiableAt_id)
  have onRay (z) (l : z ∈ X) : (fun i => Q i z) = 0 := by
    let L (t : ℂ) := t • z
    have dl : Differentiable ℂ L := by unfold L; fun_prop
    have lim : Tendsto L (𝓝 0) (𝓝 0) := by simpa [L] using dl.continuous.tendsto 0
    let φ := pull L lim (Eventually.of_forall dl)
    have az : φ a = 0 := by
      obtain ⟨f,df,rfl⟩ := represent a
      exact Subtype.ext (show f ∘ L =ᶠ[𝓝 0] 0 from
        (lim.eventually (mem_van.mp m)).mono fun t u => u (cone z l t)).germ_eq
    have mp : Ideal.map φ (maximal (0:Space n)) ≤ Ideal.span {T} := by
      rw [Ideal.map_le_iff_le_comap,maximal,Ideal.span_le]
      rintro _ ⟨i,rfl⟩
      refine Ideal.mem_comap.mpr (Ideal.mem_span_singleton.mpr
        ⟨germ 0 (fun _ => z i) (Eventually.of_forall fun _ => differentiableAt_const _),?_⟩)
      exact Subtype.ext (show (fun x : Space n => x i - (0:Space n) i) ∘ L =ᶠ[𝓝 0]
        fun t => t * z i from Eventually.of_forall fun _ => by simp [L]).germ_eq
    have y := Ideal.mem_map_of_mem φ r
    rw [Ideal.map_pow,map_sub,az,zero_sub,neg_mem_iff] at y
    have s := Ideal.pow_right_mono mp k y
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at s
    obtain ⟨u,t⟩ := s
    obtain ⟨g,dg,rfl⟩ := represent u
    let R := low (fun i => Q i z)
    have j : (φ (∑ i, b i)).val = p167_l09 0 (fun w => R.eval w) := by
      have c : (fun w => R.eval w) = ∑ i, fun w => Q i (L w) := by
        funext w
        simp only [R,low,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (mul_comm _ _).trans (d i w z).symm
      change (definition_6_1_2 _).subtype (φ _) = _
      rw [map_sum,map_sum,c,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (φ (b i)).val = _
      change Germ.map' (lc := 𝓝 (0 : ℂ)) (fun f => f ∘ L)
        (fun _ _ h => lim.eventually h) (b i).val = _
      rw [e i]
      rfl
    have w : (fun w => R.eval w) =ᶠ[𝓝 (0:ℂ)] id ^ k * g := by
      apply Germ.coe_eq.mp
      rw [t] at j
      change (definition_6_1_2 _).subtype (T^k * germ 0 g dg) = _ at j
      rw [map_mul,map_pow] at j
      change p167_l09 0 _ = p167_l09 0 (id^k*g)
      rw [map_mul,map_pow]
      exact j.symm
    apply low_injective
    rw [low_zero]
    by_contra ne
    have lb : (k : ℕ∞) ≤ analyticOrderAt (fun w => R.eval w) 0 := by
      rw [analyticOrderAt_congr w,analyticOrderAt_mul (analyticAt_id.pow k)
        (Complex.analyticAt_iff_eventually_differentiableAt.mpr dg),
        analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_eq_mul,mul_one]
      exact le_self_add
    rw [p171_l30 R ne] at lb
    have bad : k ≤ R.natDegree := by
      rw [(IsAlgClosed.splits R).natDegree_eq_card_roots]
      exact (Nat.cast_le.mp lb).trans (by rw [← Polynomial.count_roots]; exact Multiset.count_le_card _ _)
    exact (low_degree (fun i => Q i z)).not_ge
      (by rw [Polynomial.degree_eq_natDegree ne]; exact_mod_cast bad)
  intro i
  change ((fun x => x ∈ X) : Germ (𝓝 (0:Space n)) Prop) ≤ p168_l35 (b i).val
  rw [e i]
  exact (show ∀ᶠ z in 𝓝 (0:Space n), z ∈ X → Q i z = 0 from
    Eventually.of_forall fun z l => congrFun (onRay z l) i)

theorem exercise_6_5_4 (cone : ∀ x ∈ X, ∀ t : ℂ, t • x ∈ X) :
    ∃ S : Finset (BaseRing n), VanishingIdeal 0 X = Ideal.span (S : Set (BaseRing n)) ∧
      ∀ a ∈ S, ∃ k, HomogeneousGerm k a := by
  classical
  letI := zero_noetherian n
  let D := {a : BaseRing n | a ∈ VanishingIdeal 0 X ∧ ∃ k, HomogeneousGerm k a}
  let J := Ideal.span D
  have eq : VanishingIdeal 0 X = J := by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ m => m.1)
    intro a m
    let π := Ideal.Quotient.mk J
    have all : π a ∈ (⨅ k : ℕ, maximal (0:Space n) ^ k • ⊤ :
        Submodule (BaseRing n) (BaseRing n ⧸ J)) := by
      rw [Submodule.mem_iInf]
      intro k
      obtain ⟨b,h,r⟩ := jet a k
      have t : ∑ i, b i ∈ J := Ideal.sum_mem _ fun i _ =>
        Ideal.subset_span ⟨ray_jet h r m cone i,_,h i⟩
      have v : (a - ∑ i, b i) • (1 : BaseRing n ⧸ J) = π a := by
        change π (a - ∑ i, b i) * 1 = _
        rw [mul_one,map_sub,show π (∑ i, b i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr t,sub_zero]
      rw [← v]
      exact Submodule.smul_mem_smul r Submodule.mem_top
    obtain ⟨u,l⟩ := ((maximal (0:Space n)).mem_iInf_smul_pow_eq_bot_iff (π a)).mp all
    have unit : IsUnit (1 - u.val) := (exercise_6_1_4 _).mpr (by
      rw [map_sub,map_one,RingHom.mem_ker.mp (coord_kernel _ u.property),sub_zero]
      exact one_ne_zero)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π a = 0
    apply unit.smul_left_cancel.mp
    simp [sub_smul,l]
  obtain ⟨S,s,t⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := BaseRing n) D).mp
    (IsNoetherian.noetherian _)
  exact ⟨S,eq.trans t,fun _ m => (s m).2⟩
abbrev HomogeneousConeGenerators := @exercise_6_5_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
