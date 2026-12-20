import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Fibers

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Filter Set Function
open scoped Topology
variable {n m k : ℕ} {U : Set (Space n)} {D : Set ℂ} {F : Space n × ℂ → ℂ}

open MvPolynomial in
private def weighted (k m : ℕ) : MvPolynomial (Fin k) ℂ :=
  ∑ f : Fin m → Fin k, ∏ i, ∏ j ∈ Finset.univ.erase i, (X (f i) - X (f j))

private lemma symmetric_weighted (k m : ℕ) : (weighted k m).IsSymmetric := by
  intro σ
  unfold weighted
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin m)) σ) _ _ fun f => ?_
  simp only [map_prod,map_sub,MvPolynomial.rename_X] <;> rfl

private lemma eval_diff (P : MvPolynomial (Fin k) ℂ) {v : Space n → Space k}
    (h : ∀ i, DifferentiableOn ℂ (fun x => v x i) U) :
    DifferentiableOn ℂ (fun x => MvPolynomial.aeval (v x) P) U := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact differentiableOn_const _
  | add p q d e => simpa using! d.add e
  | mul_X p i d => simpa using! d.mul (h i)

private lemma enumerate_roots {P : Polynomial ℂ} (c : P.roots.card = k) :
    ∃ a : Fin k → ℂ, Finset.univ.val.map a = P.roots := by
  have h : P.roots.toList.length = k := by simpa using c
  clear c
  subst k
  exact ⟨P.roots.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

-- Sum over ordered choices of m positions among all roots with repetitions.
-- At maximum geometric count, every nonzero term is the SAME product.
-- At a collision, no choice of m positions can have pairwise distinct values.
private lemma weighted_family {P : Space n → Polynomial ℂ}
    (d : ∀ i, DifferentiableOn ℂ (fun y => (P y).coeff i) U)
    (a : ∀ x ∈ U, FiberPolynomial F D x (P x) ∧ (P x).roots.card = k) (m : ℕ) :
    ∃ G : Space n → ℂ, DifferentiableOn ℂ G U ∧ ∀ x ∈ U,
      ∃ b : Fin k → ℂ, range b = zerosAt F D x ∧
        G x = ∑ f : Fin m → Fin k, p179_l25 (b ∘ f) := by
  obtain ⟨q,r⟩ := exercise_6_2_2_alternative (symmetric_weighted k m)
  let v (x : Space n) : Space k := fun i =>
    (-1 : ℂ)^(i.val+1) * (P x).coeff (k-(i.val+1))
  refine ⟨fun x => MvPolynomial.aeval (v x) q,eval_diff q (v := v) (fun i =>
    (d _).const_mul _),?_⟩
  intro x u
  obtain ⟨p,c⟩ := a x u
  obtain ⟨b,t⟩ := enumerate_roots c
  refine ⟨b,?_,?_⟩
  · ext z
    change (∃ i, b i = z) ↔ z ∈ D ∧ F (x,z) = 0
    rw [← p.roots,← t,Multiset.mem_map]
    simp
  have e : v x = fun i : Fin k => MvPolynomial.aeval b
      (MvPolynomial.esymm (Fin k) ℂ (i.val+1)) := by
    funext i
    have l : (P x).natDegree = k := (IsAlgClosed.splits _).natDegree_eq_card_roots.trans c
    have m := p171_l40 p.monic (i := k-(i.val+1)) (by omega)
    rw [l,Nat.sub_sub_self (show i.val + 1 ≤ k from i.isLt)] at m
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,t]
    change (-1:ℂ)^(i.val+1) * (P x).coeff (k-(i.val+1)) = _
    rw [m,← mul_assoc,← mul_pow]
    simp
  have z := congrArg (MvPolynomial.aeval b) r
  rw [MvPolynomial.comp_aeval_apply,← e] at z
  dsimp only
  rw [z]
  simp only [weighted,map_sum,map_prod,map_sub,MvPolynomial.aeval_X,p179_l25,comp_apply]

private lemma equal_products {a b : Fin m → ℂ}
    (p : Injective a) (q : Injective b) (e : range a = range b) : p179_l25 a = p179_l25 b := by
  have choice (i) : ∃ j, b j = a i := e.subset (mem_range_self i)
  choose σ t using choice
  have bij : Bijective σ := by
    constructor
    · intro i j l
      exact p (by rw [← t i,← t j,l])
    intro j
    obtain ⟨i,h⟩ := e.symm.subset (mem_range_self j)
    exact ⟨i,q ((t i).trans h)⟩
  have l : a = b ∘ Equiv.ofBijective σ bij := funext fun i => (t i).symm
  rw [l,p179_l32]

def geometricProduct (m : ℕ) (Z : Set ℂ) : ℂ := by
  classical
  exact if h : ∃ b : Fin m → ℂ, Injective b ∧ range b = Z
    then p179_l25 h.choose else 0

private lemma product_of_labels {b : Fin m → ℂ} (h : Injective b) :
    geometricProduct m (range b) = p179_l25 b := by
  classical
  have a : ∃ c : Fin m → ℂ, Injective c ∧ range c = range b := ⟨b,h,rfl⟩
  rw [geometricProduct,dif_pos a]
  exact equal_products a.choose_spec.1 h a.choose_spec.2

private lemma product_nonzero {Z : Set ℂ} (s : Z.Finite) :
    geometricProduct m Z ≠ 0 ↔ Z.ncard = m := by
  classical
  constructor
  · intro h
    unfold geometricProduct at h
    split at h
    · rename_i e
      obtain ⟨b,i,rfl⟩ := e
      rw [ncard_range_of_injective i,Nat.card_eq_fintype_card,Fintype.card_fin]
    exact (h rfl).elim
  intro a
  letI := s.fintype
  let e : Fin m ≃ Z := (Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard Z).trans a)).symm
  let b (i : Fin m) := (e i).val
  have inj : Injective b := fun _ _ l => e.injective (Subtype.ext l)
  have eq : range b = Z := by
    refine subset_antisymm (range_subset_iff.mpr fun i => (e i).property) fun z w => ?_
    exact ⟨e.symm ⟨z,w⟩,by simp [b]⟩
  rw [← eq,product_of_labels inj]
  exact p180_l09.mpr inj

private lemma weighting (m : ℕ) (b : Fin k → ℂ) (l : (range b).ncard ≤ m) :
    ∃ S : Finset (Fin m → Fin k), (∑ f : Fin m → Fin k, p179_l25 (b ∘ f)) =
      (S.card : ℂ) * geometricProduct m (range b) ∧
      ((range b).ncard = m → 0 < S.card) := by
  classical
  let S := Finset.univ.filter (fun f : Fin m → Fin k => p179_l25 (b ∘ f) ≠ 0)
  refine ⟨S,?_,?_⟩
  · rw [← Finset.sum_filter_ne_zero]
    have v : ∀ f ∈ S, p179_l25 (b ∘ f) = geometricProduct m (range b) := by
      intro f hf
      have inj := p180_l09.mp (Finset.mem_filter.mp hf).2
      have eq : range (b ∘ f) = range b := by
        refine eq_of_subset_of_ncard_le (range_subset_iff.mpr fun i => mem_range_self (f i)) ?_
        rw [ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
        exact l
      exact (product_of_labels inj).symm.trans (congrArg (geometricProduct m) eq)
    rw [Finset.sum_congr (s₁ := S) rfl v,Finset.sum_const,nsmul_eq_mul]
  intro h
  letI := (finite_range b).fintype
  let e : Fin m ≃ range b :=
    (Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard (range b)).trans h)).symm
  have pick (i : Fin m) : ∃ j, b j = (e i).val := (e i).property
  choose f a using pick
  exact Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p180_l09.mpr
    fun i j l => e.injective (Subtype.ext ((a i).symm.trans (l.trans (a j))))⟩⟩

theorem p180_l03 (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F))
    (max : ∀ x ∈ U, (zerosAt F D x).ncard ≤ m)
    (hit : ∃ x ∈ U, (zerosAt F D x).ncard = m) :
    DifferentiableOn ℂ (fun x => geometricProduct m (zerosAt F D x)) U := by
  classical
  let Δ (x) := geometricProduct m (zerosAt F D x)
  obtain ⟨P,k,dp,a⟩ := p178_l36 o d b h e
  obtain ⟨G,g,q⟩ := weighted_family dp a m
  let C (s : Finset (Fin m → Fin k)) : ℂ := s.card
  have formula (x) (u : x ∈ U) : ∃ s, G x = C s * Δ x ∧
      ((zerosAt F D x).ncard = m → C s ≠ 0) := by
    obtain ⟨w,r,y⟩ := q x u
    obtain ⟨s,l,t⟩ := weighting m w (by rw [r]; exact max _ u)
    rw [r] at l t
    exact ⟨s,y.trans l,fun v => Nat.cast_ne_zero.mpr (t v).ne'⟩
  have fin (x) (u : x ∈ U) : (zerosAt F D x).Finite := p178_l14 b d h e u
  have char (x) (u : x ∈ U) : G x ≠ 0 ↔ (zerosAt F D x).ncard = m := by
    obtain ⟨s,l,t⟩ := formula x u
    rw [l,mul_ne_zero_iff,show Δ x ≠ 0 ↔ _ from product_nonzero (fin _ u)]
    exact ⟨And.right,fun v => ⟨t v,v⟩⟩
  obtain ⟨p,u,v⟩ := hit
  have nz := (char p u).mpr v
  let A := regularSet U G
  have openA : Chapter00.Domain A := (p178_l08 o g (fun t => nz (t u))).1
  have dx (x) (u : x ∈ A) : Δ x ≠ 0 := (product_nonzero (fin _ u.1)).mpr
    ((char x u.1).mp u.2)
  have dd : ContinuousOn Δ A := by
    intro x ux
    obtain ⟨V,T,α,_,_,v,r,s,w,y,t⟩ := exercise_6_3_2 openA.1 d.1
      (h.mono (Set.prod_mono (show A ⊆ U from inter_subset_left) Subset.rfl)) ux
      (m := m) (fun z l => ⟨fin _ l.1,(char z l.1).mp l.2⟩)
    have j := p179_l34 (a := α) fun i => (t i).2.2.2.1
    apply ContinuousAt.continuousWithinAt
    refine (j.continuousOn.continuousAt (v.1.mem_nhds r)).congr ?_
    filter_upwards [v.1.mem_nhds r] with z l
    change _ = geometricProduct m (p176_l46 D (fun w => F (z,w)))
    rw [y z l]
    symm
    refine product_of_labels fun i j r => ?_
    by_contra ne
    have eq : α i z = α j z := r
    exact disjoint_left.mp (w ne) ((t i).2.2.1 l) (eq.symm ▸ (t j).2.2.1 l)
  have maps : MapsTo (G / Δ) A (range C) := by
    intro x i
    obtain ⟨s,l,_⟩ := formula x i.1
    exact ⟨s,by rw [Pi.div_apply,l,mul_div_cancel_right₀ _ (dx _ i)]⟩
  have cont := (g.continuousOn.mono (show A ⊆ U from inter_subset_left)).div dd dx
  let c := (G / Δ) p
  have cp : c ≠ 0 := div_ne_zero nz (dx _ ⟨u,nz⟩)
  have gd : DifferentiableOn ℂ (fun x => G x / c) U := by
    simp only [div_eq_mul_inv]; exact g.mul (differentiableOn_const _)
  refine gd.congr ?_
  intro x i
  change Δ x = G x / c
  by_cases t : G x = 0
  · rw [t,zero_div]
    exact not_ne_iff.mp fun l => ((char x i).mpr ((product_nonzero (fin _ i)).mp l)) t
  have z : G x / Δ x = c := openA.2.isPreconnected.constant_of_mapsTo
    (finite_range C).isDiscrete cont maps (show x ∈ A from ⟨i,t⟩) ⟨u,nz⟩
  exact (eq_div_iff cp).mpr (by rw [mul_comm]; exact ((div_eq_iff (dx _ ⟨i,t⟩)).mp z).symm)
abbrev ExtendGeometricDiscriminant := @p180_l03

theorem p179_l36 (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F))
    (max : ∀ x ∈ U, (zerosAt F D x).ncard ≤ m)
    (hit : ∃ x ∈ U, (zerosAt F D x).ncard = m)
    {p} (u : p ∈ U) (drop : (zerosAt F D p).ncard < m) :
    Tendsto (fun x => geometricProduct m (zerosAt F D x)) (𝓝 p) (𝓝 0) := by
  have v : geometricProduct m (zerosAt F D p) = 0 := not_ne_iff.mp fun l =>
    drop.ne ((product_nonzero (p178_l14 b d h e u)).mp l)
  simpa only [v] using ((p180_l03 o d b h e max hit).continuousOn.continuousAt
    (o.1.mem_nhds u)).tendsto
abbrev VanishingAtSheetCollisions := @p179_l36

theorem theorem_6_3_3_corrected (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F)) :
    ∃ m : ℕ, (0 < m ↔ (fiberZeros U D F).Nonempty) ∧
      p178_l09 U D F m (fun x => geometricProduct m (zerosAt F D x)) := by
  obtain ⟨m,l,⟨p,u,r⟩,_⟩ := p179_l03 o d b h e
  refine ⟨m,?_,p180_l03 o d b h e l ⟨p,u,r⟩,?_,?_⟩
  · constructor
    · intro pos
      obtain ⟨z,t,v⟩ := (ncard_pos (p178_l14 b d h e u)).mp (r.symm ▸ pos)
      exact ⟨(p,z),⟨u,t⟩,v⟩
    rintro ⟨⟨x,z⟩,⟨i,j⟩,t⟩
    exact lt_of_lt_of_le ((ncard_pos (p178_l14 b d h e i)).mpr ⟨z,j,t⟩) (l x i)
  · exact fun t => ((product_nonzero (p178_l14 b d h e u)).mpr r) (t u)
  intro x i
  have f := p178_l14 b d h e i
  exact ⟨f,(product_nonzero f).mp,fun z => (l x i).lt_of_ne fun q =>
    ((product_nonzero f).mpr q) z⟩
abbrev GeometricDiscriminant := @theorem_6_3_3_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
