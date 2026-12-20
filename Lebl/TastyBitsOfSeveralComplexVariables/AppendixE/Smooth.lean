import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Ring

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open Set Filter Function
open scoped ContDiff Topology

theorem p234_l43 :
    ContDiff ℝ ∞ expNegInvGlue ∧ (∀ x ≤ 0, expNegInvGlue x = 0) ∧
    ∀ x > 0, expNegInvGlue x = Real.exp (-1 / x) ∧ expNegInvGlue x ∈ Ioo 0 1 := by
  refine ⟨expNegInvGlue.contDiff, fun _ h => expNegInvGlue.zero_of_nonpos h, fun x hx =>
    ⟨by simp [expNegInvGlue,hx.not_ge,div_eq_mul_inv],expNegInvGlue.pos_of_pos hx,?_⟩⟩
  rw [expNegInvGlue,if_neg hx.not_ge,Real.exp_lt_one_iff]
  exact neg_neg_of_pos (inv_pos.mpr hx)
abbrev FlatExponentialCutoff := p234_l43

theorem p234_l45 :
    let g := fun x => expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1-x))
    ContDiff ℝ ∞ g ∧ (∀ x ≤ 0, g x = 0) ∧ (∀ x ≥ 1, g x = 1) ∧
      ∀ x, g x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.contDiff, fun _ h => Real.smoothTransition.zero_of_nonpos h,
    fun _ h => Real.smoothTransition.one_of_one_le h, fun x =>
      ⟨Real.smoothTransition.nonneg x,Real.smoothTransition.le_one x⟩⟩
abbrev NormalizedSmoothStep := p234_l45

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U A B K : Set E}

theorem p235_l03 (f : E → ℝ) : tsupport f = closure {x | f x ≠ 0} := rfl
abbrev ClosedSupport := @p235_l03

def p235_l04 (U : Set E) (f : E → ℝ) := HasCompactSupport f ∧ tsupport f ⊆ U
abbrev CompactlySupportedIn := @p235_l04

theorem theorem_E_3_2 (o : IsOpen U) (a : A ⊆ U) (b : B ⊆ U)
    (ca : IsClosed ((↑) ⁻¹' A : Set U)) (cb : IsClosed ((↑) ⁻¹' B : Set U))
    (d : Disjoint A B) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f U ∧ (∀ x ∈ U, f x ∈ Icc 0 1) ∧
      (∀ x ∈ A, f x = 0) ∧ ∀ x ∈ B, f x = 1 := by
  have op {T : Set E} (h : IsClosed ((↑) ⁻¹' T : Set U)) : IsOpen (U \ T) := by
    have eq : U \ T = Subtype.val '' (((↑) ⁻¹' T : Set U)ᶜ) :=
      Set.ext fun x => ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by
        rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩
    rw [eq]
    exact o.isOpenMap_subtype_val _ h.isOpen_compl
  obtain ⟨u,su,du,ru⟩ := (op ca).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨v,sv,dv,rv⟩ := (op cb).exists_contDiff_support_eq (n := ⊤)
  have pos (x) (hx : x ∈ U) : 0 < u x + v x := by
    have hu := (ru (mem_range_self x)).1
    have hv := (rv (mem_range_self x)).1
    by_cases ha : x ∈ A
    · have ne : x ∈ support v := sv.symm ▸ (show x ∈ U \ B from ⟨hx,disjoint_left.mp d ha⟩)
      exact add_pos_of_nonneg_of_pos hu (lt_of_le_of_ne hv (Ne.symm ne))
    have ne : x ∈ support u := su.symm ▸ (show x ∈ U \ A from ⟨hx,ha⟩)
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hu (Ne.symm ne)) hv
  refine ⟨u / (u + v), du.contDiffOn.div (du.add dv).contDiffOn (fun x hx => (pos x hx).ne'),
    fun x hx => ⟨div_nonneg (ru (mem_range_self x)).1 (pos x hx).le,
      (div_le_one (pos x hx)).mpr (le_add_of_nonneg_right (rv (mem_range_self x)).1)⟩,?_,?_⟩
  · intro x hx
    have hz : u x = 0 := by
      by_contra h
      exact (show x ∈ U \ A from su ▸ (show x ∈ support u from h)).2 hx
    simp [hz]
  · intro x hx
    have hz : v x = 0 := by
      by_contra h
      exact (show x ∈ U \ B from sv ▸ (show x ∈ support v from h)).2 hx
    have h := pos x (b hx)
    rw [hz,add_zero] at h
    simp [hz,h.ne']
abbrev SmoothRelativeUrysohn := @theorem_E_3_2

theorem theorem_E_3_1 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc 0 1) ∧ CompactlySupportedIn U f ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨M,m,km,mu⟩ := exists_compact_between k o s
  obtain ⟨L,l,ml,lu⟩ := exists_compact_between m o mu
  obtain ⟨f,df,r,z,e⟩ := theorem_E_3_2 isOpen_univ (subset_univ (interior L)ᶜ) (subset_univ M)
    (isOpen_interior.isClosed_compl.preimage continuous_subtype_val)
    (m.isClosed.preimage continuous_subtype_val) (disjoint_left.mpr fun _ h y => h (ml y))
  have sub : tsupport f ⊆ L := by
    refine closure_minimal (fun x hx => interior_subset ?_) l.isClosed
    by_contra u
    exact hx (z x u)
  exact ⟨f,contDiffOn_univ.mp df,fun x => r x (mem_univ _),
    ⟨l.of_isClosed_subset isClosed_closure sub, sub.trans lu⟩,fun x hx =>
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ M from mem_interior_iff_mem_nhds.mp (km hx)) (fun y hy => e y hy)⟩
abbrev SmoothCompactBump := @theorem_E_3_1

theorem p235_l10 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U)
    {g : E → ℝ} (dg : ContDiffOn ℝ ∞ g U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ CompactlySupportedIn U f ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  obtain ⟨b,db,_,⟨c,h⟩,e⟩ := theorem_E_3_1 o k s
  refine ⟨b * g,contDiff_iff_contDiffAt.mpr ?_,⟨c.mul_right,tsupport_mul_subset_left.trans h⟩,
    fun x hx => (e x hx).mono fun y hy => by simp [hy]⟩
  intro x
  by_cases hx : x ∈ U
  · exact db.contDiffAt.mul (dg.contDiffAt (o.mem_nhds hx))
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (tsupport b)ᶜ from
    fun u => hx (h u))] with y hy
  have z : b y = 0 := by
    by_contra ne
    exact hy (subset_tsupport b ne)
  simp [z]
abbrev SmoothLocalizationAndExtension := @p235_l10

variable {ι : Type*}

def p235_l12 (U : Set E) (V : ι → Set E) := (∀ i, IsOpen (V i)) ∧ U = ⋃ i, V i
abbrev OpenCover := @p235_l12

private def weight (g : ℕ → E → ℝ) (n : ℕ) (x : E) :=
  g n x * ∏ j ∈ Finset.range n, (1 - g j x)

private lemma partialWeight (g : ℕ → E → ℝ) (x : E) (n : ℕ) :
    ∑ j ∈ Finset.range n, weight g j x = 1 - ∏ j ∈ Finset.range n, (1 - g j x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.prod_range_succ,weight]
    ring

theorem theorem_E_3_3 (o : IsOpen U) {V : ι → Set E} (cover : OpenCover U V) :
    ∃ (κ : Type) (f : κ → E → ℝ),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ (∀ x, f j x ∈ Icc 0 1) ∧
        ∃ i, CompactlySupportedIn (V i) (f j)) ∧
      (∀ x ∈ U, ∃ J : Finset κ, ∀ᶠ y in 𝓝 x, ∀ j ∉ J, f j y = 0) ∧
      ∀ x ∈ U, HasSum (fun j => f j x) 1 := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hu
  · exact ⟨Empty,fun _ _ => 0,Empty.elim, fun _ h => False.elim h, fun _ h => False.elim h⟩
  letI : Nonempty U := hu.to_subtype
  have localBump (x : U) : ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ (∀ y, b y ∈ Icc 0 1) ∧
      (∃ i, CompactlySupportedIn (V i) b) ∧ x.val ∈ interior {y | b y = 1} := by
    obtain ⟨i,hx⟩ := mem_iUnion.mp (cover.2 ▸ x.property : x.val ∈ ⋃ i, V i)
    obtain ⟨b,db,r,c,e⟩ := theorem_E_3_1 (cover.1 i) isCompact_singleton
      (singleton_subset_iff.mpr hx)
    exact ⟨b,db,r,⟨i,c⟩,mem_interior_iff_mem_nhds.mpr (e _ rfl)⟩
  choose b db r c e using localBump
  obtain ⟨i,hi⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    (fun z => interior {y | b z y = 1}) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,e _⟩)
  let g := b ∘ i
  have hit (x) (hx : x ∈ U) : ∃ n, ∀ᶠ y in 𝓝 x, g n y = 1 := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hi hx)
    exact ⟨n,mem_interior_iff_mem_nhds.mp hn⟩
  have stop {n k : ℕ} {x : E} (h : g n x = 1) (hk : n < k) :
      (∏ j ∈ Finset.range k, (1 - g j x)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by rw [h,sub_self])
  refine ⟨ℕ,weight g,fun j => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨m,cm,sm⟩ := c (i j)
    refine ⟨(db (i j)).mul (contDiff_prod (f := fun k x => 1 - g k x)
      (fun k _ => contDiff_const.sub (db (i k)))),fun x => ?_,m,
      HasCompactSupport.mul_right cm,tsupport_mul_subset_left.trans sm⟩
    have nn (k) (_ : k ∈ Finset.range j) : 0 ≤ 1 - g k x := sub_nonneg.mpr (r (i k) x).2
    exact ⟨mul_nonneg (r (i j) x).1 (Finset.prod_nonneg nn),
      mul_le_one₀ (r (i j) x).2 (Finset.prod_nonneg nn)
        (Finset.prod_le_one nn fun k _ => sub_le_self _ (r (i k) x).1)⟩
  · obtain ⟨n,hn⟩ := hit x hx
    refine ⟨Finset.range (n+1),hn.mono fun y hy j hj => ?_⟩
    rw [weight,stop hy (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)),mul_zero]
  · obtain ⟨n,hn⟩ := hit x hx
    have h := hn.self_of_nhds
    rw [← sub_zero (1 : ℝ),← stop h (Nat.lt_succ_self n),← partialWeight]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [weight,stop h (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)),mul_zero]
abbrev SmoothSubordinatePartition := @theorem_E_3_3

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
