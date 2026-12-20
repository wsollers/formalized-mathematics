import Trench.IntroductionToRealAnalysis.Chapter01.LimitExamples

/-! §1.3. A countable union of closed bands with an extra accumulation point. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set Topology

def low (n : ℕ) := reciprocal (2*n+2)
def high (n : ℕ) := reciprocal (2*n+1)
def bands := ⋃ n : ℕ, Icc (low n) (high n)
def holes := Iio (0 : ℝ) ∪ Ioi (high 0) ∪ ⋃ n : ℕ, Ioo (high (n+1)) (low n)

private theorem reverseIndex : StrictAnti reciprocal := by
  intro m n h
  exact one_div_lt_one_div_of_lt (by positivity : 0 < (m : ℝ)+1)
    (by exact_mod_cast (show m+1 < n+1 by omega) : (m : ℝ)+1 < n+1)

private theorem width (n : ℕ) : low n < high n := reverseIndex (by omega)
private theorem gapWidth (n : ℕ) : high (n+1) < low n := reverseIndex (by omega)

private theorem smallHigh (x : ℝ) (h : 0 < x) : ∃ n, high n < x := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt h
  exact ⟨n,(reverseIndex (show n < 2*n+1 by omega)).trans hn⟩

private theorem bandsPos {x : ℝ} (hx : x ∈ bands) : 0 < x := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact (reciprocalPos _).trans_le hn.1

private theorem holesOutside : holes ⊆ (insert (0 : ℝ) bands)ᶜ := by
  intro x hx h
  rcases h with e|hb
  · subst x
    rcases hx with (l|u)|g
    · exact lt_irrefl (0 : ℝ) l
    · exact (reciprocalPos _).asymm u
    · obtain ⟨n,hn⟩ := mem_iUnion.mp g
      exact (reciprocalPos _).asymm hn.1
  · have p := bandsPos hb
    obtain ⟨n,⟨a,b⟩⟩ := mem_iUnion.mp hb
    rcases hx with (l|u)|g
    · exact p.asymm l
    · have le : high n ≤ high 0 := reverseIndex.antitone (by omega)
      exact (not_lt_of_ge (b.trans le)) u
    · obtain ⟨m,⟨l,u⟩⟩ := mem_iUnion.mp g
      rcases le_or_gt n m with k|k
      · have le : low m ≤ low n := reverseIndex.antitone (by omega)
        exact (not_lt_of_ge (le.trans a)) u
      · have le : high n ≤ high (m+1) := reverseIndex.antitone (by omega)
        exact (not_lt_of_ge (b.trans le)) l

private theorem outsideBands : (insert (0 : ℝ) bands)ᶜ = holes := by
  classical
  refine Subset.antisymm ?_ holesOutside
  intro x hx
  have ne : x ≠ 0 := fun e => hx (Or.inl e)
  rcases lt_or_gt_of_ne ne with l|l
  · exact Or.inl (Or.inl l)
  have ex := smallHigh x l
  have h := Nat.find_spec ex
  have k (m : ℕ) (hm : m < Nat.find ex) := Nat.find_min ex hm
  cases e : Nat.find ex with
  | zero => rw [e] at h; exact Or.inl (Or.inr h)
  | succ n =>
    rw [e] at h k
    have u := le_of_not_gt (k n (Nat.lt_succ_self n))
    refine Or.inr (mem_iUnion.mpr ⟨n,h,?_⟩)
    exact lt_of_not_ge fun a => hx (Or.inr (mem_iUnion.mpr ⟨n,a,u⟩))

private theorem bandLimits : derivedSet bands = insert (0 : ℝ) bands := by
  have c : IsClosed (insert (0 : ℝ) bands) := by
    rw [← isOpen_compl_iff,outsideBands]
    exact (isOpen_Iio.union isOpen_Ioi).union (isOpen_iUnion fun _ => isOpen_Ioo)
  refine Subset.antisymm ((derivedSet_subset_closure _).trans
    (closure_minimal (subset_insert 0 bands) c)) ?_
  intro x hx
  rcases hx with e|hb
  · subst x
    apply (definition_1_3_4_a ..).mpr
    intro U hu
    obtain ⟨a,b,⟨ha,hb⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
    obtain ⟨n,hn⟩ := smallHigh b hb
    have hp : 0 < high n := reciprocalPos _
    exact ⟨high n,⟨h ⟨ha.trans hp,hn⟩,mem_iUnion.mpr ⟨n,(width n).le,le_rfl⟩⟩,hp.ne'⟩
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hb
    have sub : Ioo (low n) (high n) ⊆ bands :=
      Ioo_subset_Icc_self.trans (subset_iUnion (fun i => Icc (low i) (high i)) n)
    apply derivedSet_mono _ _ sub
    rw [open_limits isOpen_Ioo,closure_Ioo (width n).ne]
    exact hn

private theorem bandBoundary :
    frontier bands = insert 0 (range low ∪ range high) := by
  have out : holes ⊆ bandsᶜ := fun _ h k => holesOutside h (Or.inr k)
  have c : closure bands = insert 0 bands := by
    rw [closure_eq_self_union_derivedSet,bandLimits,union_eq_self_of_subset_left (subset_insert 0 _)]
  rw [frontier_eq_closure_inter_closure,c]
  ext x
  constructor
  · rintro ⟨e|h,hc⟩
    · exact Or.inl e
    obtain ⟨n,⟨a,b⟩⟩ := mem_iUnion.mp h
    rcases a.eq_or_lt with e|l
    · exact Or.inr (Or.inl ⟨n,e⟩)
    rcases b.eq_or_lt with e|u
    · exact Or.inr (Or.inr ⟨n,e.symm⟩)
    obtain ⟨y,hy,k⟩ := mem_closure_iff_nhds.mp hc _ (Ioo_mem_nhds l u)
    exact (k (mem_iUnion.mpr ⟨n,hy.1.le,hy.2.le⟩)).elim
  · have g (n : ℕ) : Icc (high (n+1)) (low n) ⊆ closure bandsᶜ := by
      rw [← closure_Ioo (gapWidth n).ne]
      exact closure_mono (fun _ h => out (Or.inr (mem_iUnion.mpr ⟨n,h⟩)))
    rintro (e|⟨n,rfl⟩|⟨n,rfl⟩)
    · subst x; exact ⟨Or.inl rfl,subset_closure fun h => (lt_irrefl _) (bandsPos h)⟩
    · exact ⟨Or.inr (mem_iUnion.mpr ⟨n,le_rfl,(width n).le⟩),g n ⟨(gapWidth n).le,le_rfl⟩⟩
    · refine ⟨Or.inr (mem_iUnion.mpr ⟨n,(width n).le,le_rfl⟩),?_⟩
      cases n with
      | zero =>
        have sub : Ioi (high 0) ⊆ bandsᶜ := fun _ h => out (Or.inl (Or.inr h))
        apply closure_mono sub
        rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
      | succ m => exact g m ⟨le_rfl,(gapWidth m).le⟩

theorem example_1_3_8 :
    profile bands (insert 0 bands) (insert 0 (range low ∪ range high))
      (insert 0 bands) ∅ holes ∧
    range low ∪ range high = range (fun n : ℕ => 1 / ((n : ℝ)+2)) := by
  have c : closure bands = insert 0 bands := by
    rw [closure_eq_self_union_derivedSet,bandLimits,union_eq_self_of_subset_left (subset_insert 0 _)]
  refine ⟨⟨bandLimits,bandBoundary,c,?_,?_⟩,?_⟩
  · ext x; simp [isolated,bandLimits] <;> tauto
  · change interior bandsᶜ = _
    rw [interior_compl,c,outsideBands]
  · ext x
    constructor
    · rintro (⟨n,rfl⟩|⟨n,rfl⟩)
      · refine ⟨2*n+1,?_⟩; unfold low reciprocal; push_cast; ring
      · refine ⟨2*n,?_⟩; unfold high reciprocal; push_cast; ring
    · rintro ⟨n,rfl⟩
      by_cases h : n = 2*(n/2)
      · refine Or.inr ⟨n/2,?_⟩
        unfold high reciprocal; rw [← h]; push_cast; ring
      · have e : 2*(n/2)+2 = n+1 := by omega
        refine Or.inl ⟨n/2,?_⟩
        unfold low reciprocal; rw [e]; push_cast; ring
abbrev AccumulatingBandProfile := example_1_3_8

end

end Trench.IntroductionToRealAnalysis.Chapter01
