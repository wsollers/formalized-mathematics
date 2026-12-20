import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Elementary
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Set.Card

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Chapter02 Chapter05
open scoped Topology
variable {U S : Set ℂ} {f g : ℂ → ℂ} {μ : ℂ → ℕ} {a : ℕ → ℂ}

def sparse (U S : Set ℂ) := ∀ p ∈ U, ∀ᶠ z in 𝓝[≠] p, z ∉ S
def divisorData (U : Set ℂ) (μ : ℂ → ℕ) := sparse U {z | μ z ≠ 0}
def realizes (U : Set ℂ) (μ : ℂ → ℕ) (f : ℂ → ℂ) :=
  Holomorphic f U ∧ ∀ z ∈ U, analyticOrderAt f z = μ z
def copies (a : ℕ → ℂ) (z : ℂ) := {i | a i = z}

lemma realizes.zero (h : realizes U μ f) (o : IsOpen U) {z} (hz : z ∈ U) :
    f z = 0 ↔ μ z ≠ 0 := by
  rw [← (analytic o h.1 z hz).analyticOrderAt_ne_zero,h.2 z hz,Nat.cast_ne_zero]

lemma finiteCompact (h : sparse U S) {K} (s : K ⊆ U) (k : IsCompact K) :
    (K ∩ S).Finite := by
  by_contra w
  obtain ⟨p,hp,t⟩ := Set.Infinite.exists_accPt_of_subset_isCompact w k inter_subset_left
  exact t.ne (inf_principal_eq_bot.mpr ((h p (s hp)).mono fun _ hz e => hz e.2))

lemma sparseOfCompact (o : IsOpen U)
    (h : ∀ K ⊆ U, IsCompact K → (K ∩ S).Finite) : sparse U S := by
  intro p hp
  obtain ⟨r,v,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  have a := h _ s (isCompact_closedBall p r)
  have b : ∀ᶠ z in 𝓝[≠] p, z ∉ closedBall p r ∩ S :=
    nhdsNE_le_cofinite p (show (closedBall p r ∩ S)ᶜ ∈ cofinite by simpa using a)
  filter_upwards [b,(eventually_mem_set.mpr (closedBall_mem_nhds p v)).filter_mono
    nhdsWithin_le_nhds] with z hz q
  exact fun l => hz ⟨q,l⟩

lemma enumCopies (h : divisorData U μ) (p : ℂ) :
    ∃ a : ℕ → ℂ, (∀ i, a i = p ∨ a i ∈ U) ∧
      (∀ z ∈ U, z ≠ p → (copies a z).Finite ∧ (copies a z).ncard = μ z) ∧
      ∀ K ⊆ U, IsCompact K → {i | a i ∈ K ∧ a i ≠ p}.Finite := by
  classical
  let S := {z ∈ U | z ≠ p ∧ μ z ≠ 0}
  have c : S.Countable := by
    apply IsLindelof.of_coe.countable_of_isDiscrete
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    rw [inf_principal_eq_bot]
    exact (h z hz.1).mono fun _ b t => b t.2.2
  letI : Countable S := c.to_subtype
  let J := Σ z : S, Fin (μ z.val)
  obtain ⟨e,w⟩ := Countable.exists_injective_nat J
  let a := Function.extend e (fun j : J => j.1.val) (fun _ => p)
  have v (j : J) : a (e j) = j.1.val := w.extend_apply _ _ _
  have b i (u : a i ≠ p) : ∃ j, e j = i := by
    by_contra l
    exact u (Function.extend_apply' _ _ _ l)
  have r i (u : a i ≠ p) : a i ∈ S := by
    obtain ⟨j,rfl⟩ := b i u
    rw [v]; exact j.1.property
  have t z (hz : z ∈ U) (u : z ≠ p) : (copies a z).Finite ∧ (copies a z).ncard = μ z := by
    by_cases m : μ z = 0
    · have E : copies a z = ∅ := Set.eq_empty_of_forall_notMem fun i (hi : a i = z) =>
        (r i (by rw [hi]; exact u)).2.2 (by rw [hi,m])
      simp [E,m]
    let x : S := ⟨z,hz,u,m⟩
    let f : Fin (μ z) → ℕ := fun j => e ⟨x,j⟩
    have inj : Function.Injective f := fun _ _ q => by exact eq_of_heq (Sigma.mk.inj (w q)).2
    have E : copies a z = range f := by
      ext i
      constructor
      · intro hi
        change a i = z at hi
        obtain ⟨⟨y,j⟩,rfl⟩ := b i (by rw [hi]; exact u)
        rw [v] at hi
        have : y = x := Subtype.ext hi
        subst y; exact ⟨j,rfl⟩
      · rintro ⟨j,rfl⟩
        exact v ⟨x,j⟩
    rw [E,ncard_range_of_injective inj]
    exact ⟨finite_range _,by simp⟩
  refine ⟨a,fun i => or_iff_not_imp_left.mpr fun u => (r i u).1,t,fun K s k => ?_⟩
  apply Set.Finite.of_finite_fibers a
  · exact (finiteCompact h s k).subset fun z ⟨i,hi,e⟩ => e ▸ ⟨hi.1,(r i hi.2).2.2⟩
  rintro _ ⟨i,hi,rfl⟩
  exact (t _ (s hi.1) hi.2).1.subset fun _ hj => hj.2

lemma ordersFinite {F : ℕ → ℂ → ℂ} {z : ℂ} (o : IsOpen U)
    (d : ∀ i, Holomorphic (F i) U) (hz : z ∈ U) (s : Finset ℕ)
    (h : ∀ i ∈ s, SimpleZero (F i) z) :
    analyticOrderAt (∏ i ∈ s, F i) z = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | @insert i s hi ih =>
    have D : Holomorphic (∏ j ∈ s, F j) U := fun w hw =>
      DifferentiableAt.finsetProd fun j _ => d j w hw
    rw [Finset.prod_insert hi,analyticOrderAt_mul (analytic o (d i) z hz)
      (analytic o D z hz),(h i (Finset.mem_insert_self _ _)).2.2,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),Finset.card_insert_of_notMem hi]
    simp [add_comm]

lemma countProduct {F : ℕ → ℂ → ℂ} (o : IsOpen U)
    (d : ∀ i, Holomorphic (F i) U) (h : normalProduct F U)
    {z} (hz : z ∈ U) {J : Set ℕ} (k : J.Finite)
    (b : ∀ i, F i z = 0 ↔ i ∈ J) (q : ∀ i ∈ J, SimpleZero (F i) z) :
    analyticOrderAt (prodValue F) z = J.ncard := by
  let s := k.toFinset
  have e i : i ∈ s ↔ i ∈ J := k.mem_toFinset
  have m := corollary_8_1_9 o (maskHolo d s) (maskNormal o d h s)
  have v : prodValue (mask F s) z ≠ 0 := by
    rw [Ne,m.2 _ hz]
    rintro ⟨i,y⟩
    by_cases w : i ∈ s
    · simp [mask,w] at y
    exact w ((e i).mpr ((b i).mp (by simpa [mask,w] using y)))
  have D : Holomorphic (∏ i ∈ s, F i) U := fun w hw =>
    DifferentiableAt.finsetProd fun i _ => d i w hw
  have E : prodValue F =ᶠ[𝓝 z] (∏ i ∈ s, F i) * prodValue (mask F s) := by
    filter_upwards [o.eventually_mem hz] with w hw
    simpa [Finset.prod_apply] using maskSplit o d h s hw
  rw [analyticOrderAt_congr E,analyticOrderAt_mul (analytic o D z hz) (analytic o m.1 z hz),
    (analytic o m.1 z hz).analyticOrderAt_eq_zero.mpr v,add_zero,
    ordersFinite o d hz s (fun i hi => q i ((e i).mp hi)),Set.ncard_eq_toFinset_card J k]

lemma ordersOfHolo (o : IsOpen U) (c : IsPreconnected U) (d : Holomorphic f U)
    (v : ¬ EqOn f 0 U) : ∃ μ, divisorData U μ ∧ realizes U μ f := by
  let μ := fun z => (analyticOrderAt f z).toNat
  have t := (p122_l05 o c d).resolve_left v
  have a : realizes U μ f := by
    refine ⟨d,fun z hz => (ENat.coe_toNat ?_).symm⟩
    by_cases b : f z = 0
    · obtain ⟨k,j⟩ := t z hz b
      simp [j.2.2]
    simp [(analytic o d z hz).analyticOrderAt_eq_zero.mpr b]
  refine ⟨μ,fun p hp => ?_,a⟩
  have w : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 := by
    by_cases b : f p = 0
    · obtain ⟨k,j⟩ := t p hp b
      exact zeroGerm j
    exact ((d p hp).continuousAt.eventually (isOpen_ne.mem_nhds b)).filter_mono nhdsWithin_le_nhds
  filter_upwards [w,(o.eventually_mem hp).filter_mono nhdsWithin_le_nhds] with z n hz
  exact fun j => n ((a.zero o hz).mpr j)

theorem p200_l115 (o : IsOpen U) (c : IsPreconnected U) (d : Holomorphic f U)
    (v : ¬ EqOn f 0 U) : sparse U {z | f z = 0} := by
  obtain ⟨μ,t,a⟩ := ordersOfHolo o c d v
  intro p hp
  filter_upwards [t p hp,(o.eventually_mem hp).filter_mono nhdsWithin_le_nhds] with z n hz
  exact fun j => n ((a.zero o hz).mp j)
abbrev NecessarySparsity := @p200_l115

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
