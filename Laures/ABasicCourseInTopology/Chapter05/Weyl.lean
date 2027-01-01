import Laures.ABasicCourseInTopology.Chapter05.FixedPoints

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology MulAction Subgroup

variable {G : Type*} [Group G] (H : Subgroup G)

abbrev p102_l23 := normalizer (H : Set G)
abbrev NormalizingSubgroup := @p102_l23

theorem p102_l25 (K : Subgroup G) (h : H ≤ K) :
    (H.subgroupOf K).Normal ↔ K ≤ NormalizingSubgroup H := normal_subgroupOf_iff_le_normalizer h
abbrev MaximalNormalizingSubgroup := @p102_l25

abbrev p102_l26 := NormalizingSubgroup H ⧸ H.subgroupOf (NormalizingSubgroup H)
abbrev Weyl := @p102_l26

abbrev wclass (n : NormalizingSubgroup H) : Weyl H := QuotientGroup.mk n

private def point (w : p102_l26 H) : fixedPoints H (G ⧸ H) := by
  let f : Weyl H → G ⧸ H := Quotient.lift (fun n : NormalizingSubgroup H => coset H n.val)
    fun n m e => by
      have related := QuotientGroup.leftRel_apply.mp e
      exact (QuotientGroup.eq (s := H) (a := n.val) (b := m.val)).mpr related
  refine ⟨f w, fun h => ?_⟩
  obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective w
  change coset H (h.val*n.val) = coset H n.val
  symm
  rw [QuotientGroup.eq, ← mul_assoc]
  exact (mem_normalizer_iff''.mp n.property h.val).mp h.property

variable [TopologicalSpace G] [IsTopologicalGroup G]

def translate (q : G ⧸ H) (w : p102_l26 H) := (followOrbit H (point H w)).val q

theorem p103_l04 : definition_5_1_4_right (translate H) ∧
    ∀ g n, translate H (coset H g) (wclass H n) = coset H (g*n.val) := by
  refine ⟨⟨?_,?_,?_⟩, fun _ _ => rfl⟩
  · have h : IsOpenQuotientMap (Prod.map (coset H) (wclass H)) :=
      QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
    exact h.continuous_comp_iff.mp (QuotientGroup.continuous_mk.comp
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
  · intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (coset H) (mul_one g)
  · intro q u v
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨m,rfl⟩ := QuotientGroup.mk_surjective v
    exact congrArg (coset H) (mul_assoc g n.val m.val)
abbrev WeylRightAction := @p103_l04

theorem p103_l06 (w : p102_l26 H) : Continuous (fun q => translate H q w) ∧
    ∀ (g : G) q, translate H (g • q) w = g • translate H q w :=
  ⟨(followOrbit H (point H w)).val.continuous, (followOrbit H (point H w)).property⟩
abbrev EquivariantWeylTranslations := @p103_l06

theorem p103_l07 (f : G ⧸ H → G ⧸ H) (hf : ∀ (g : G) q, f (g • q) = g • f q) :
    ∃ n : G, (∀ g, f (coset H g) = coset H (g*n)) ∧
      (∀ h ∈ H, n⁻¹*h*n ∈ H) ∧ (Function.Injective f → n ∈ NormalizingSubgroup H) := by
  obtain ⟨n,hn⟩ := QuotientGroup.mk_surjective (f (coset H 1))
  have F (g : G) : f (coset H g) = coset H (g*n) := by
    have e := hf g (coset H 1)
    rw [← hn] at e
    simpa only [mul_one] using (show f (coset H (g*1)) = coset H (g*n) from e)
  have e (h : G) : n⁻¹*h*n ∈ H ↔ f (coset H 1) = f (coset H h) := by
    rw [F,F,one_mul,QuotientGroup.eq,mul_assoc]
  have b (h : G) : h ∈ H ↔ coset H 1 = coset H h := by
    rw [QuotientGroup.eq, inv_one, one_mul]
  have incl (h : G) (hh : h ∈ H) := (e h).mpr (congrArg f ((b h).mp hh))
  exact ⟨n,F,incl,fun hi => mem_normalizer_iff''.mpr fun h =>
    ⟨incl h, fun h' => (b h).mpr (hi ((e h).mp h'))⟩⟩
abbrev CosetEndomorphismCriterion := @p103_l07

theorem p103_l11 (f : G ⧸ H → G ⧸ H) :
    (IsHomeomorph f ∧ ∀ (g : G) q, f (g • q) = g • f q) ↔
      ∃! w : p102_l26 H, ∀ q, f q = translate H q w := by
  have one := (p103_l04 H).1.2.1
  have mul := (p103_l04 H).1.2.2
  constructor
  · rintro ⟨hh,hf⟩
    obtain ⟨n,en,_,hn⟩ := p103_l07 H f hf
    let m : NormalizingSubgroup H := ⟨n,hn hh.isEmbedding.injective⟩
    refine ⟨wclass H m, fun q => ?_, fun v hv => ?_⟩
    · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
      exact en g
    · obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective v
      have e : coset H (1*k.val) = coset H (1*n) := (hv (coset H 1)).symm.trans (en 1)
      rw [one_mul, one_mul, QuotientGroup.eq] at e
      apply QuotientGroup.eq.mpr
      exact e
  · rintro ⟨w,hw,_⟩
    rw [funext hw]
    refine ⟨isHomeomorph_iff_exists_inverse.mpr
      ⟨(p103_l06 H w).1, (fun q => translate H q w⁻¹), ?_, ?_, (p103_l06 H w⁻¹).1⟩,
      (p103_l06 H w).2⟩
    · intro q
      simp [mul,one]
    · intro q
      simp [mul,one]
abbrev WeylParametersForAutomorphisms := @p103_l11

abbrev p103_l12 (n : ℕ) := Equiv.Perm (Fin n)
abbrev SymmetricGroup := p103_l12

def permute {n : ℕ} {X : Type*} (x : Fin n → X) (σ : p103_l12 n) := x ∘ σ

theorem p103_l13 (n : ℕ) (X : Type*) [TopologicalSpace X] :
    letI : TopologicalSpace (p103_l12 n) := ⊥
    definition_5_1_4_right (permute (n := n) (X := X)) := by
  letI : TopologicalSpace (p103_l12 n) := ⊥
  letI : DiscreteTopology (p103_l12 n) := ⟨rfl⟩
  exact ⟨continuous_prod_of_discrete_right.mpr fun σ =>
    continuous_pi fun i => continuous_apply (σ i), fun _ => rfl, fun _ _ _ => rfl⟩
abbrev PermutationAction := p103_l13

def symRel (n : ℕ) (X : Type*) : Setoid (Fin n → X) where
  r x y := ∃ σ : p103_l12 n, permute x σ = y
  iseqv := ⟨fun _ => ⟨1,rfl⟩, by
    rintro x y ⟨σ,rfl⟩
    exact ⟨σ⁻¹,by ext; simp [permute]⟩, by
    rintro x y z ⟨σ,rfl⟩ ⟨τ,rfl⟩
    exact ⟨σ*τ,rfl⟩⟩

def p103_l16 (n : ℕ) (X : Type*) := Quotient (symRel n X)
abbrev SymmetricPower := p103_l16

instance (n : ℕ) (X : Type*) [TopologicalSpace X] : TopologicalSpace (p103_l16 n X) :=
  inferInstanceAs (TopologicalSpace (Quotient (symRel n X)))

theorem p103_l18_counterexample : ¬ ∃ a b : ℂ, ∀ x y : ℂ, x*x = a*x+b*y := by
  rintro ⟨a,b,h⟩
  have e : 1 = a := by simpa using h 1 0
  have h' := h 2 0
  rw [← e] at h'
  norm_num at h'
abbrev ExtraFactorAtDegreeOne := p103_l18_counterexample

-- There are `n` factors, not `n + 1`, because of Errata Laures-014.
theorem p103_l18_corrected (n : ℕ) (a b : Fin n → ℂ) : ∃! c : Fin (n+1) → ℂ,
    ∀ x y : ℂ, ∏ i, (a i*x+b i*y) = ∑ i, c i*x^(n-i.val)*y^i.val := by
  have exist : ∀ (n : ℕ) (a b : Fin n → ℂ), ∃ c : Fin (n+1) → ℂ,
      ∀ x y : ℂ, ∏ i, (a i*x+b i*y) = ∑ i, c i*x^(n-i.val)*y^i.val := by
    intro n
    induction n with
    | zero => exact fun _ _ => ⟨fun _ => 1,by simp⟩
    | succ n ih =>
      intro a b
      obtain ⟨c,expand⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
      refine ⟨fun i => Fin.snoc (α := fun _ => ℂ) (fun i => a 0*c i) 0 i+
        Fin.cons (α := fun _ => ℂ) 0 (fun i => b 0*c i) i,fun x y => ?_⟩
      rw [Fin.prod_univ_succ,expand]
      simp_rw [add_mul,Finset.sum_add_distrib]
      congr 1
      · refine Eq.trans ?_ (Fin.sum_univ_castSucc _).symm
        simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_mul,add_zero,Fin.val_castSucc]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.succ_sub (Nat.le_of_lt_succ i.isLt),pow_succ]
        ring
      · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
        simp only [Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,Fin.val_succ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_add_right,pow_succ]
        ring
  obtain ⟨c,expand⟩ := exist n a b
  refine ⟨c,expand,fun d other => ?_⟩
  have same : (∑ i : Fin (n+1), Polynomial.C (d i)*Polynomial.X^i.val) =
      ∑ i : Fin (n+1), Polynomial.C (c i)*Polynomial.X^i.val := by
    refine Polynomial.funext fun y => ?_
    have value := (other 1 y).symm.trans (expand 1 y)
    simpa [Polynomial.eval_finsetSum] using value
  funext i
  have coefficient := congrArg (fun p => Polynomial.coeff p i.val) same
  simpa [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,Fin.val_inj] using coefficient
abbrev ProductOfLinearFormsHasCoefficients := p103_l18_corrected

def p103_l25_counterexample (X : Type*) [TopologicalSpace X] : SymmetricPower 1 X ≃ₜ X where
  toFun := Quotient.lift (fun x : Fin 1 → X => x 0) (by
    rintro x y ⟨σ,rfl⟩
    exact congrArg x (Subsingleton.elim 0 (σ 0)))
  invFun x := Quotient.mk (symRel 1 X) (fun _ => x)
  left_inv q := Quotient.inductionOn q (fun x =>
    Quotient.sound ⟨1,funext fun i => congrArg x (Subsingleton.elim 0 i)⟩)
  right_inv _ := rfl
  continuous_toFun := (isQuotientMap_quotient_mk' (s := symRel 1 X)).continuous_iff.mpr
    (continuous_apply 0)
  continuous_invFun := (isQuotientMap_quotient_mk' (s := symRel 1 X)).continuous.comp
    (continuous_pi fun _ => continuous_id)
abbrev FirstSymmetricPower := p103_l25_counterexample

end Laures.ABasicCourseInTopology.Chapter05
