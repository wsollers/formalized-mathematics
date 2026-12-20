import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.OpenSets

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Complex Chapter01 Chapter02 Chapter04 Chapter05
open scoped Topology
variable {U : Set ℂ} {μ ν : ℂ → ℕ} {f g : ℂ → ℂ}

def filled (f : ℂ → ℂ) (p : ℂ) : ℂ := limUnder (𝓝[≠] p) f

lemma filledGerm {p : ℂ} (d : AnalyticAt ℂ g p) (h : f =ᶠ[𝓝[≠] p] g) :
    filled f =ᶠ[𝓝 p] g := by
  filter_upwards [d.eventually_analyticAt,eventually_eventually_nhds.mpr
    (eventually_nhdsWithin_iff.mp h)] with z dz t
  have q : f =ᶠ[𝓝[≠] z] g := by
    by_cases b : z = p
    · rwa [b]
    filter_upwards [t.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ x in 𝓝 z, x ≠ p from isOpen_ne.mem_nhds b).filter_mono nhdsWithin_le_nhds] with x hx l
    exact hx l
  exact (dz.continuousAt.continuousWithinAt.tendsto.congr' q.symm).limUnder_eq

lemma cancelDivisor (o : IsOpen U) (a : realizes U μ f) (b : realizes U ν g)
    (t : ∀ z ∈ U, ν z ≤ μ z) :
    ∃ q, realizes U (fun z => μ z - ν z) q ∧ ∀ z ∈ U, f z = g z * q z := by
  let q := filled (f / g)
  have w (z) (hz : z ∈ U) :
      DifferentiableAt ℂ q z ∧ analyticOrderAt q z = ↑(μ z - ν z) ∧ f z = g z * q z := by
    obtain ⟨F,D,n,e⟩ := (analytic o a.1 z hz).analyticOrderAt_eq_natCast.mp (a.2 z hz)
    obtain ⟨G,H,m,j⟩ := (analytic o b.1 z hz).analyticOrderAt_eq_natCast.mp (b.2 z hz)
    let R := fun x => (x-z)^(μ z - ν z) * (F x / G x)
    have A : AnalyticAt ℂ R z := ((analyticAt_id.sub analyticAt_const).pow _).mul (D.div H m)
    have r : q =ᶠ[𝓝 z] R := by
      apply filledGerm A
      filter_upwards [e.filter_mono nhdsWithin_le_nhds,j.filter_mono nhdsWithin_le_nhds,
        (H.continuousAt.eventually (isOpen_ne.mem_nhds m)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x hx jx mx xz
      have v := sub_ne_zero.mpr (show x ≠ z from xz)
      rw [Pi.div_apply,hx,jx,smul_eq_mul,smul_eq_mul]
      unfold R
      rw [pow_sub₀ _ v (t z hz)]
      field_simp
    refine ⟨A.differentiableAt.congr_of_eventuallyEq r,?_,?_⟩
    · rw [analyticOrderAt_congr r]
      exact A.analyticOrderAt_eq_natCast.mpr ⟨F/G,D.div H m,div_ne_zero n m,
        Eventually.of_forall fun _ => rfl⟩
    rw [r.eq_of_nhds,mem_of_mem_nhds e,mem_of_mem_nhds j,smul_eq_mul,smul_eq_mul]
    unfold R
    conv_lhs => rw [← Nat.add_sub_of_le (t z hz),pow_add]
    field_simp <;> ring
  exact ⟨q,⟨fun z hz => (w z hz).1,fun z hz => (w z hz).2.1⟩,fun z hz => (w z hz).2.2⟩

theorem p202_l29 (a : realizes univ μ f) (b : realizes univ μ g) :
    ∃ q, Differentiable ℂ q ∧ (∀ z, q z ≠ 0) ∧ ∀ z, f z = g z * q z := by
  obtain ⟨q,d,v⟩ := cancelDivisor isOpen_univ a b (fun _ _ => le_rfl)
  exact ⟨q,fun z => d.1 z trivial,fun z => by
    rw [Ne,d.zero isOpen_univ (mem_univ z)]; simp,fun z => v z trivial⟩
abbrev EntireUnitQuotient := @p202_l29

theorem corollary_8_2_5 {a : ℕ → ℂ} (h : realizes univ μ f) (j : lists a μ)
    {ℓ} (t : AdmissibleDegrees a ℓ) :
    normalProduct (elementarySeq a ℓ) univ ∧
    ∃ g, Differentiable ℂ g ∧ ∀ z, f z = z^(μ 0) * exp (g z) * prodValue (elementarySeq a ℓ) z := by
  obtain ⟨v,b⟩ := theorem_8_2_4 j t
  obtain ⟨q,d,n,e⟩ := p202_l29 h b
  obtain ⟨G,D,E⟩ := corollary_4_3_4 p099_l31.1 q (fun z _ => d z) (fun z _ => n z)
  refine ⟨v,G,fun z => D z trivial,fun z => ?_⟩
  have w : exp (G z) = q z := E (mem_univ z)
  rw [w,e,canonical]; ring
abbrev WeierstrassFactorization := @corollary_8_2_5

theorem p202_l03 (d : Differentiable ℂ f) (v : f ≠ 0) :
    ∃ μ a ℓ g, realizes univ μ f ∧ lists a μ ∧ AdmissibleDegrees a ℓ ∧
      normalProduct (elementarySeq a ℓ) univ ∧ Differentiable ℂ g ∧
      ∀ z, f z = z^(μ 0) * exp (g z) * prodValue (elementarySeq a ℓ) z := by
  obtain ⟨μ,j,r⟩ := ordersOfHolo isOpen_univ isPreconnected_univ
    (f := f) (fun z _ => d z) (fun h => v (funext fun z => h (mem_univ z)))
  obtain ⟨a,L,t,_⟩ := p201_l03 j
  obtain ⟨H,G,D,E⟩ := corollary_8_2_5 r L t
  exact ⟨μ,a,id,G,r,L,t,H,D,E⟩
abbrev EntireFactorizationExists := @p202_l03

theorem exercise_8_2_10 (o : IsOpen U) (c : IsPreconnected U)
    (d : Holomorphic f U) (e : Holomorphic g U) (v : ¬ EqOn f 0 U) (w : ¬ EqOn g 0 U) :
    ∃ h F G, Holomorphic h U ∧ Holomorphic F U ∧ Holomorphic G U ∧
      ∀ z ∈ U, (F z ≠ 0 ∨ G z ≠ 0) ∧ f z = h z * F z ∧ g z = h z * G z := by
  obtain ⟨μ,t,a⟩ := ordersOfHolo o c d v
  obtain ⟨ν,_,b⟩ := ordersOfHolo o c e w
  let m := fun z => min (μ z) (ν z)
  have j : divisorData U m := by
    intro p hp
    filter_upwards [t p hp] with z hz
    have : μ z = 0 := not_ne_iff.mp hz
    simp [m,this]
  obtain ⟨h,r⟩ := theorem_8_2_7 o j
  obtain ⟨F,u,l⟩ := cancelDivisor o a r (fun _ _ => min_le_left _ _)
  obtain ⟨G,y,k⟩ := cancelDivisor o b r (fun _ _ => min_le_right _ _)
  refine ⟨h,F,G,r.1,u.1,y.1,fun z hz => ⟨?_,l z hz,k z hz⟩⟩
  simp only [Ne,u.zero o hz,y.zero o hz,m]; omega
abbrev RemoveCommonZeros := @exercise_8_2_10

theorem exercise_8_2_14 (s : Simply U) (d : Holomorphic f U) (v : ¬ EqOn f 0 U) :
    (∃ g, Holomorphic g U ∧ ∀ z ∈ U, g z ^ 2 = f z) ↔
      ∀ z ∈ U, ∀ k, ZeroOfOrder f z k → Even k := by
  have o := s.1.1
  obtain ⟨μ,t,a⟩ := ordersOfHolo o s.1.2.isPreconnected d v
  constructor
  · rintro ⟨g,b,e⟩ z hz k y
    have E : f =ᶠ[𝓝 z] g^2 := (o.eventually_mem hz).mono fun x hx => (e x hx).symm
    have q := y.2.2
    rw [analyticOrderAt_congr E,analyticOrderAt_pow (analytic o b z hz),two_nsmul] at q
    have w : analyticOrderAt g z ≠ ⊤ := fun u => by simp [u] at q
    rw [← ENat.coe_toNat w,← Nat.cast_add] at q
    exact ⟨_,by exact_mod_cast q.symm⟩
  intro l
  let ν := fun z => μ z / 2
  have J : divisorData U ν := by
    intro p hp
    filter_upwards [t p hp] with z hz
    simp [ν,show μ z = 0 from not_ne_iff.mp hz]
  obtain ⟨h,b⟩ := theorem_8_2_7 o J
  have A : realizes U μ (h^2) := by
    refine ⟨fun z hz => (b.1 z hz).pow _,fun z hz => ?_⟩
    have w : Even (μ z) := by
      by_cases j : μ z = 0
      · simp [j]
      exact l z hz _ ⟨Nat.pos_of_ne_zero j,analytic o d z hz,a.2 z hz⟩
    obtain ⟨i,hi⟩ := w
    rw [analyticOrderAt_pow (analytic o b.1 z hz),two_nsmul,b.2 z hz,← Nat.cast_add]
    congr 1; unfold ν; omega
  obtain ⟨q,D,E⟩ := cancelDivisor o a A (fun _ _ => le_rfl)
  obtain ⟨r,u,j⟩ := corollary_4_3_5 s D.1
    (fun z hz => by rw [Ne,D.zero o hz]; simp) 2 (by decide)
  exact ⟨h*r,fun z hz => (b.1 z hz).mul (u z hz),fun z hz => by
    rw [Pi.mul_apply,mul_pow,j z hz,E z hz,Pi.pow_apply]⟩
abbrev EvenDivisorSquareRoot := @exercise_8_2_14

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
