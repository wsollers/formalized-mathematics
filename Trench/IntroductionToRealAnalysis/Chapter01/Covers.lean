import Trench.IntroductionToRealAnalysis.Chapter01.LimitExamples
import Mathlib.Topology.Order.Bornology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! §1.3. Indexed open covers, compactness, and concrete finite selections. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set Filter Topology

def p034_l04 {ι : Type*} (S : Set ℝ) (U : ι → Set ℝ) :=
  (∀ i, IsOpen (U i)) ∧ S ⊆ ⋃ i, U i

abbrev OpenCover := @p034_l04

theorem p035_l38 (S : Set ℝ) :
    IsCompact S ↔ IsClosed S ∧ BddBelow S ∧ BddAbove S := by
  rw [Metric.isCompact_iff_isClosed_bounded,isBounded_iff_bddBelow_bddAbove]
abbrev ClosedBoundedCriterion := p035_l38

theorem theorem_1_3_7 {ι : Type*} (S : Set ℝ) (c : IsClosed S) (l : BddBelow S)
    (h : BddAbove S) (U : ι → Set ℝ) (u : p034_l04 S U) :
    ∃ t : Finset ι, S ⊆ ⋃ i ∈ t, U i :=
  ((p035_l38 S).mpr ⟨c,l,h⟩).elim_finite_subcover U u.1 u.2
abbrev HeineBorel := @theorem_1_3_7

theorem exercise_1_3_21 (S : Set ℝ) (h : ∀ {ι : Type} (U : ι → Set ℝ),
    p034_l04 S U → ∃ t : Finset ι, S ⊆ ⋃ i ∈ t, U i) :
    IsClosed S ∧ BddBelow S ∧ BddAbove S :=
  (p035_l38 S).mp (isCompact_iff_finite_subcover.mpr fun {_} U ho hu => h U ⟨ho,hu⟩)
abbrev CoversForceCompactness := exercise_1_3_21

theorem p035_l42 (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed S ∧ Bornology.IsBounded S ↔ ∀ {ι : Type} (U : ι → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsOpen (U i)) → (S ⊆ ⋃ i, U i) → ∃ t : Finset ι, S ⊆ ⋃ i ∈ t, U i := by
  rw [← Metric.isCompact_iff_isClosed_bounded]
  constructor
  · intro h ι U; exact h.elim_finite_subcover U
  · intro h
    exact isCompact_iff_finite_subcover.mpr (fun {_} U ho hu => h U ho hu)
abbrev EuclideanCoverCriterion := p035_l42

theorem p035_l43 {X : Type} [TopologicalSpace X] (S : Set X) :
    IsCompact S ↔ ∀ {ι : Type} (U : ι → Set X), (∀ i, IsOpen (U i)) →
      (S ⊆ ⋃ i, U i) → ∃ t : Finset ι, S ⊆ ⋃ i ∈ t, U i :=
  isCompact_iff_finite_subcover
abbrev MetricFreeCompactness := @p035_l43

theorem theorem_1_3_8 (S : Set ℝ) (l : BddBelow S) (u : BddAbove S) (h : S.Infinite) :
    (derivedSet S).Nonempty := by
  obtain ⟨a,ha⟩ := l
  obtain ⟨b,hb⟩ := u
  obtain ⟨x,_,hx⟩ := h.exists_accPt_of_subset_isCompact
    (isCompact_Icc : IsCompact (Icc a b)) (fun _ hy => ⟨ha hy,hb hy⟩)
  exact ⟨x,hx⟩
abbrev BolzanoWeierstrass := theorem_1_3_8

theorem p036_l06 (S : Set ℝ) (l : BddBelow S) (u : BddAbove S) :
    derivedSet S = ∅ ↔ S.Finite := by
  refine ⟨fun h => ?_,fun f => ((p033_l66 S).2 f).2⟩
  by_contra hi
  exact (theorem_1_3_8 S l u hi).ne_empty h
abbrev BoundedWithoutLimits := p036_l06

abbrev centers := Ioo (0 : ℝ) 1
def window (N : ℕ) (x : ℝ) := Ioo (x - 1/(N : ℝ)) (x + 1/(N : ℝ))
def grid (N k : ℕ) : ℝ := ((k : ℝ)+1/2)/(2*(N : ℝ))

theorem example_1_3_11_counterexample (N : ℕ) (hn : 0 < N) :
    (0 : ℕ) < 2*N ∧ (0 : ℝ)/(2*(N : ℝ)) ∉ centers := by
  simp [centers,hn]
abbrev ForbiddenFirstCenter := example_1_3_11_counterexample

private theorem shiftedWindows (N : ℕ) (hn : 0 < N) (d : ℝ) (hd : d ∈ Icc (0 : ℝ) 1) :
    Icc 0 1 ⊆ ⋃ k ∈ Iio (2*N : ℕ), window N (((k : ℝ)+d)/(2*(N : ℝ))) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  have h2 : 0 < 2*(N : ℝ) := by positivity
  intro x hx
  have bounds : ∃ k : ℕ, k < 2*N ∧ (k : ℝ) ≤ 2*(N : ℝ)*x ∧ 2*(N : ℝ)*x ≤ (k : ℝ)+1 := by
    rcases hx.2.eq_or_lt with e|e
    · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*N ≠ 0 by omega)
      have eq : (2 : ℝ)*N = m+1 := by exact_mod_cast hm
      refine ⟨m,by omega,?_,?_⟩ <;> rw [e,mul_one] <;> linarith
    · have l := Nat.floor_le (mul_nonneg h2.le hx.1)
      have u := Nat.lt_floor_add_one ((2 : ℝ)*N*x)
      refine ⟨⌊(2 : ℝ)*N*x⌋₊,?_,l,u.le⟩
      have g := l.trans_lt (mul_lt_of_lt_one_right h2 e)
      exact_mod_cast g
  obtain ⟨k,hk,l,u⟩ := bounds
  refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,?_⟩⟩
  rw [window,mem_Ioo]
  constructor <;> field_simp <;> linarith [hd.1,hd.2]

theorem p035_l48 (N : ℕ) (hn : 0 < N) :
    Icc 0 1 ⊆ ⋃ k ∈ Iio (2*N : ℕ), window N ((k : ℝ)/(2*(N : ℝ))) := by
  simpa only [add_zero] using shiftedWindows N hn 0 ⟨le_rfl,zero_le_one⟩
abbrev GridCoversDespiteForbiddenCenter := p035_l48

theorem example_1_3_11_corrected (N : ℕ) (hn : 0 < N) :
    (∀ k < 2*N, grid N k ∈ centers) ∧
    Icc 0 1 ⊆ ⋃ k ∈ Iio (2*N : ℕ), window N (grid N k) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  have h2 : 0 < 2*(N : ℝ) := by positivity
  refine ⟨?_,shiftedWindows N hn (1/2) (by norm_num)⟩
  intro k hk
  have lt : (k : ℝ)+1 ≤ 2*(N : ℝ) := by exact_mod_cast (show k+1 ≤ 2*N by omega)
  exact ⟨by unfold grid; positivity, (div_lt_iff₀ h2).mpr (by linarith)⟩
abbrev MidpointSubcover := example_1_3_11_corrected

def positiveInteger (n : ℕ) : ℝ := (n : ℝ)+1
def quarter (n : ℕ) := Ioo (positiveInteger n - 1/4) (positiveInteger n + 1/4)
def initial (r : centers) := Ioo 0 r.val

theorem example_1_3_10 (N : ℕ) (hn : 0 < N) :
    p034_l04 (Icc 0 1) (fun x : centers => window N x.val) ∧
    p034_l04 (range positiveInteger) quarter ∧ p034_l04 reciprocals slot ∧
    p034_l04 centers initial := by
  refine ⟨⟨fun _ => isOpen_Ioo,?_⟩,⟨fun _ => isOpen_Ioo,?_⟩,
    ⟨fun _ => isOpen_Ioo,?_⟩,⟨fun _ => isOpen_Ioo,?_⟩⟩
  · intro x hx
    obtain ⟨a,b⟩ := example_1_3_11_corrected N hn
    obtain ⟨k,hk⟩ := mem_iUnion.mp (b hx)
    obtain ⟨l,t⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨⟨grid N k,a k l⟩,t⟩
  · rintro _ ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨n,by unfold quarter; exact ⟨by linarith,by linarith⟩⟩
  · rintro _ ⟨n,rfl⟩; exact mem_iUnion.mpr ⟨n,(inSlot ..).mpr rfl⟩
  · intro x hx
    obtain ⟨r,l,u⟩ := exists_between hx.2
    exact mem_iUnion.mpr ⟨⟨r,hx.1.trans l,u⟩,hx.1,l⟩
abbrev FourOpenCovers := example_1_3_10

theorem p035_l50 : ¬BddAbove (range positiveInteger) ∧ ¬IsClosed reciprocals ∧
    ¬IsClosed centers := by
  refine ⟨?_,reciprocalNotClosed,fun h => ?_⟩
  · rintro ⟨b,hb⟩
    obtain ⟨n,hn'⟩ := exists_nat_gt b
    have q : positiveInteger n ≤ b := hb ⟨n,rfl⟩
    unfold positiveInteger at q; linarith
  · have e : (0 : ℝ) ∈ closure centers := by
      unfold centers; rw [closure_Ioo zero_ne_one]; norm_num
    rw [h.closure_eq] at e
    exact lt_irrefl _ e.1
abbrev MissingCompactnessHypotheses := p035_l50

theorem example_1_3_11 (N : ℕ) (hn : 0 < N) :
    IsCompact (Icc (0 : ℝ) 1) ∧
    (∃ t : Finset centers, Icc 0 1 ⊆ ⋃ r ∈ t, window N r.val) ∧
    ¬IsCompact (range positiveInteger) ∧ ¬IsCompact reciprocals ∧ ¬IsCompact centers := by
  have u := (example_1_3_10 N hn).1
  obtain ⟨a,b,c⟩ := p035_l50
  exact ⟨isCompact_Icc,isCompact_Icc.elim_finite_subcover _ u.1 u.2,
    fun h => a ((p035_l38 _).mp h).2.2,fun h => b h.isClosed,fun h => c h.isClosed⟩
abbrev CompactnessOfFourExamples := example_1_3_11

theorem p035_l53 (m n : ℕ) : positiveInteger m ∈ quarter n ↔ m = n := by
  simp only [positiveInteger,quarter,mem_Ioo]
  constructor
  · rintro ⟨l,u⟩
    rcases lt_trichotomy m n with a|a|a
    · have : (m : ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
      linarith
    · exact a
    · have : (n : ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
      linarith
  · rintro rfl; constructor <;> linarith
abbrev UniqueQuarterWindow := p035_l53

theorem p035_l55 (t : Finset ℕ) :
    ∃ M, ∀ n : ℕ, M ≤ n → reciprocal n ∉ ⋃ k ∈ t, slot k ∧
      positiveInteger n ∉ ⋃ k ∈ t, quarter k := by
  refine ⟨t.sup id + 1,fun n hn => ?_⟩
  have h : n ∉ t := fun he => (not_lt_of_ge (Finset.le_sup (f := id) he)) hn
  constructor
  · intro e
    obtain ⟨k,hk⟩ := mem_iUnion.mp e
    obtain ⟨ht,eq⟩ := mem_iUnion.mp hk
    exact h (((inSlot n k).mp eq).symm ▸ ht)
  · intro e
    obtain ⟨k,hk⟩ := mem_iUnion.mp e
    obtain ⟨ht,eq⟩ := mem_iUnion.mp hk
    exact h (((p035_l53 n k).mp eq).symm ▸ ht)
abbrev BothDiscreteCoversMissTails := p035_l55

theorem p035_l63 (t : Finset centers) :
    (t.Nonempty → ∃ r ∈ t, (⋃ s ∈ t, initial s) = initial r) ∧
    ¬centers ⊆ ⋃ s ∈ t, initial s := by
  have f (h : t.Nonempty) : ∃ r ∈ t, (⋃ s ∈ t, initial s) = initial r := by
    obtain ⟨r,hr,m⟩ := t.exists_max_image Subtype.val h
    refine ⟨r,hr,Subset.antisymm ?_ (subset_iUnion₂_of_subset r hr Subset.rfl)⟩
    exact iUnion₂_subset fun s hs x hx => ⟨hx.1,hx.2.trans_le (m s hs)⟩
  refine ⟨f,fun h => ?_⟩
  obtain ⟨s,hs⟩ := mem_iUnion.mp (h (show (1/2 : ℝ) ∈ centers by norm_num [centers]))
  obtain ⟨k,_⟩ := mem_iUnion.mp hs
  obtain ⟨r,_,e⟩ := f ⟨s,k⟩
  rw [e] at h
  exact lt_irrefl _ (h r.property).2
abbrev MaximalInitialInterval := p035_l63

end

end Trench.IntroductionToRealAnalysis.Chapter01
