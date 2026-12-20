import Lebl.BasicAnalysis2.Chapter11.Ascoli
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.UrysohnsLemma

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Filter Metric Bornology
open scoped Topology

variable {X E ι : Type*} [NormedAddCommGroup E]

theorem p148_l10 {s : ℕ → ℂ} (h : IsBounded (range s)) :
    ∃ a : ℂ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (s ∘ σ) atTop (𝓝 a) := by
  obtain ⟨a,_,σ,k,t⟩ := h.isCompact_closure.tendsto_subseq (x := s)
    fun n => subset_closure (mem_range_self n)
  exact ⟨a,σ,k,t⟩
abbrev ComplexBolzanoWeierstrass := @p148_l10

abbrev definition_6_1_1 (F : ι → X → E) := BasicAnalysis2.Chapter11.BoundedAtEachPoint F
abbrev PointBound := @definition_6_1_1
abbrev p148_l21 (F : ι → X → E) := BasicAnalysis2.Chapter11.CommonBound F
abbrev JointBound := @p148_l21

theorem p148_l24 {F : ℕ → X → E} {f : X → E}
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) : PointBound F := by
  intro x
  obtain ⟨M,b⟩ := (isBounded_range_of_tendsto _ (h x)).exists_norm_le
  exact ⟨M,fun n => b _ (mem_range_self n)⟩
abbrev ConvergentOrbitsBounded := @p148_l24

theorem p149_l06 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {U : Set V} (o : IsOpen U) (n : U.Nonempty) : ¬U.Countable := by
  intro c
  exact n.ne_empty (o.interior_eq.symm.trans (interior_eq_empty_iff_dense_compl.mpr
    (c.dense_compl ℝ)))
abbrev OpenDomainUncountable := @p149_l06

theorem p149_l07 :
    (∀ n : ℕ, ∀ x ∈ Icc (0:ℝ) 1, |x^(n+1)| ≤ 1) ∧
    (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n : ℕ => x^(n+1)) atTop
      (𝓝 (if x = 1 then (1:ℝ) else 0))) ∧
    ¬ ContinuousWithinAt (fun x : ℝ => if x = 1 then (1:ℝ) else 0) (Icc 0 1) 1 := by
  refine ⟨fun n x hx => by rw [abs_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2,?_,?_⟩
  · intro x hx
    split_ifs with h
    · simp [h]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 (lt_of_le_of_ne hx.2 h)).comp
      (tendsto_add_atTop_nat 1)
  · intro h
    have t := h.mono (show Ico (0:ℝ) 1 ⊆ Icc 0 1 from fun _ h => ⟨h.1,h.2.le⟩)
    have u : Tendsto (fun x : ℝ => if x = 1 then (1:ℝ) else 0) (𝓝[<] 1) (𝓝 1) := by
      simpa [ContinuousWithinAt,nhdsWithin_Ico_eq_nhdsLT zero_lt_one] using t
    have v : Tendsto (fun x : ℝ => if x = 1 then (1:ℝ) else 0) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hx =>
        (if_neg (ne_of_lt hx)).symm)
    exact one_ne_zero (tendsto_nhds_unique u v)
abbrev EndpointJumpOfPowers := p149_l07

abbrev proposition_6_1_2 := @BasicAnalysis2.Chapter11.proposition_11_6_5
abbrev CountableSelection := @proposition_6_1_2

theorem p149_l05 {F : ℕ → X → ℂ} (b : PointBound F) {A : Set X} (h : A.Countable) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ x ∈ A, ∃ z, Tendsto (fun n => F (σ n) x) atTop (𝓝 z) := by
  letI := h.to_subtype
  obtain ⟨g,s,k,t⟩ := proposition_6_1_2 (F := fun n (x : A) => F n x) (fun x => b x.val)
  exact ⟨s,k,fun x hx => ⟨_,t ⟨x,hx⟩⟩⟩
abbrev SelectionOnPrescribedPoints := @p149_l05

def spike (n : ℕ) (x : ℝ) := ((n:ℝ)+1)^2*x/(1+((n:ℝ)+1)^2*x^2)

theorem p148_l25 (n : ℕ) : ∀ x, ‖spike n x‖ ≤ (n:ℝ)+1 := by
  intro x
  let a := (n:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  change ‖a^2*x/(1+a^2*x^2)‖ ≤ a
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 1+a^2*x^2),
    abs_mul,abs_of_nonneg (sq_nonneg a),div_le_iff₀ (by positivity)]
  have b : a*|x| ≤ 1+a^2*x^2 := by
    nlinarith [sq_nonneg (a*|x|-1),show (a*|x|)^2 = a^2*x^2 by rw [mul_pow,sq_abs]]
  nlinarith [mul_le_mul_of_nonneg_left b ha.le]
abbrev IndividualSpikeBound := p148_l25

theorem exercise_6_1_1 : ¬ JointBound spike ∧ PointBound spike ∧
    ∀ x, Tendsto (fun n => spike n x) atTop (𝓝 x⁻¹) := by
  have l (x : ℝ) : Tendsto (fun n => spike n x) atTop (𝓝 x⁻¹) := by
    by_cases h : x = 0
    · simp [h,spike]
    have t : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have v : Tendsto (fun n : ℕ => x / ((((n:ℝ)+1)⁻¹)^2 + x^2)) atTop (𝓝 (x/x^2)) := by
      apply tendsto_const_nhds.div _ (pow_ne_zero _ h)
      simpa using (t.pow 2).add_const (x^2)
    rw [show x⁻¹ = x/x^2 by field_simp]
    apply v.congr'
    filter_upwards with n
    unfold spike
    rw [inv_pow]
    field_simp [show (n:ℝ)+1 ≠ 0 by positivity]
    <;> ring
  refine ⟨?_,p148_l24 l,l⟩
  rintro ⟨M,b⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M)
  have a : 0 < (n:ℝ)+1 := by positivity
  specialize b n ((n:ℝ)+1)⁻¹
  rw [show spike n ((n:ℝ)+1)⁻¹ = ((n:ℝ)+1)/2 by
    unfold spike; rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ a.ne')]; field_simp; ring,
    Real.norm_eq_abs,abs_of_pos (by positivity)] at b
  linarith
abbrev PointwiseButNotJointlyBounded := exercise_6_1_1

theorem exercise_6_1_2 {F : ℕ → X → E} {g : X → E}
    (b : ∀ i, ∃ M, ∀ x, ‖F i x‖ ≤ M) (h : TendstoUniformly F g atTop) : JointBound F := by
  choose M k using b
  obtain ⟨N,t⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp h 1 one_pos)
  obtain ⟨L,r⟩ := ((finite_Iic N).image M).bddAbove
  refine ⟨L+2,fun n x => ?_⟩
  rcases le_total n N with hn|hn
  · have v : M n ≤ L := r (mem_image_of_mem _ hn)
    linarith [k n x]
  have v : M N ≤ L := r (mem_image_of_mem _ (mem_Iic.mpr le_rfl))
  have w : ‖F n x-F N x‖ < 2 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_left (F n x) (F N x) (g x),t n hn x,t N le_rfl x]
  linarith [norm_sub_norm_le (F n x) (F N x),k N x]
abbrev BoundedTermsUniformLimit := @exercise_6_1_2

theorem exercise_6_1_3 :
    ∃ F : ℕ → C(ℝ,ℝ), (∀ n x, F n x ∈ Icc (0:ℝ) 1) ∧
      Dense {x | Tendsto (fun n => F n x) atTop (𝓝 1)} ∧
      Dense {x | Tendsto (fun n => F n x) atTop (𝓝 0)} := by
  classical
  obtain ⟨A,c,d⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨B,s,k,e⟩ := (c.dense_compl ℝ).exists_countable_dense_subset
  letI : Countable A := c.to_subtype
  letI : Countable B := k.to_subtype
  letI : Encodable A := Encodable.ofCountable _
  letI : Encodable B := Encodable.ofCountable _
  let P (n : ℕ) := Subtype.val '' {x : A | Encodable.encode x ≤ n}
  let Q (n : ℕ) := Subtype.val '' {x : B | Encodable.encode x ≤ n}
  have fin {Y : Type} [Encodable Y] (n : ℕ) :
      {y : Y | Encodable.encode y ≤ n}.Finite :=
    (finite_Iic n).preimage Encodable.encode_injective.injOn
  have dis (n : ℕ) : Disjoint (P n) (Q n) := by
    rw [disjoint_left]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,h⟩
    exact s y.property (h.symm ▸ x.property)
  choose F h₀ h₁ u using fun n => exists_continuous_zero_one_of_isClosed
    ((fin (Y := A) n).image Subtype.val).isClosed ((fin (Y := B) n).image Subtype.val).isClosed
    (dis n)
  refine ⟨F,u,e.mono ?_,d.mono ?_⟩
  · intro x hx
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (Encodable.encode (⟨x,hx⟩ : B))).mono
      fun n hn => (h₁ n (show x ∈ Q n from ⟨⟨x,hx⟩,hn,rfl⟩)).symm)
  intro x hx
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop (Encodable.encode (⟨x,hx⟩ : A))).mono
    fun n hn => (h₀ n (show x ∈ P n from ⟨⟨x,hx⟩,hn,rfl⟩)).symm)
abbrev InterpolatingDenseSamples := exercise_6_1_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
