import Wilansky.TopologyForAnalysis.Chapter03.Subspaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X]

-- An ambient witness agrees away from the double point and covers either copy present.
def witnesses (x : X) (U : Set (Option X)) (V : Set X) :=
  IsOpen V ∧ (∀ y, some y ∈ U → y ∈ V) ∧ (none ∈ U → x ∈ V) ∧
    ∀ y ∈ V, y ≠ x → some y ∈ U

def problem_3_2_110_a (x : X) : TopologicalSpace (Option X) where
  IsOpen U := ∃ V, witnesses x U V
  isOpen_univ := ⟨univ,isOpen_univ,fun _ _ => trivial,fun _ => trivial,fun _ _ _ => trivial⟩
  isOpen_inter U W left right := by
    obtain ⟨V,opened,contains,copy,projects⟩ := left
    obtain ⟨Z,other,includes,extra,returns⟩ := right
    exact ⟨V ∩ Z,opened.inter other,fun y h => ⟨contains y h.1,includes y h.2⟩,
      fun h => ⟨copy h.1,extra h.2⟩,fun y h different =>
        ⟨projects y h.1 different,returns y h.2 different⟩⟩
  isOpen_sUnion family opened := by
    refine ⟨⋃₀ {V | ∃ U ∈ family, witnesses x U V},?_,?_,?_,?_⟩
    · apply isOpen_sUnion
      rintro V ⟨_,_,witness⟩
      exact witness.1
    · rintro y ⟨U,member,inside⟩
      obtain ⟨V,witness⟩ := opened U member
      exact ⟨V,⟨U,member,witness⟩,witness.2.1 y inside⟩
    · rintro ⟨U,member,inside⟩
      obtain ⟨V,witness⟩ := opened U member
      exact ⟨V,⟨U,member,witness⟩,witness.2.2.1 inside⟩
    · rintro y ⟨V,⟨U,member,witness⟩,inside⟩ different
      exact ⟨U,member,witness.2.2.2 y inside different⟩
abbrev DuplicatedPointTopology := @problem_3_2_110_a

theorem p055_l52 (x : X) (U : Set (Option X)) :
    IsOpen[DuplicatedPointTopology x] U ↔
      (none ∉ U ∧ IsOpen (some ⁻¹' U)) ∨ IsOpen (insert x (some ⁻¹' U)) := by
  constructor
  · rintro ⟨V,opened,contains,copy,projects⟩
    by_cases member : x ∈ V
    · right
      have equal : insert x (some ⁻¹' U) = V := by
        ext y
        exact ⟨fun h => h.elim (fun eq => eq.symm ▸ member) (contains y),
          fun h => or_iff_not_imp_left.2 (projects y h)⟩
      exact equal.symm ▸ opened
    · left
      have equal : some ⁻¹' U = V := Subset.antisymm (fun y => contains y)
        (fun y h => projects y h (fun eq => member (eq ▸ h)))
      exact ⟨mt copy member,equal.symm ▸ opened⟩
  · rintro (⟨absent,opened⟩ | opened)
    · exact ⟨_,opened,fun _ h => h,fun h => (absent h).elim,fun _ h _ => h⟩
    · exact ⟨_,opened,fun _ h => Or.inr h,fun _ => Or.inl rfl,
        fun _ h different => h.resolve_left different⟩
abbrev DuplicateOpenSetFormula := @p055_l52

theorem problem_3_2_110_b (x : X) (nonisolated : ¬ IsOpen ({x} : Set X))
    {U V : Set (Option X)} (left : IsOpen[DuplicatedPointTopology x] U)
    (right : IsOpen[DuplicatedPointTopology x] V) (original : some x ∈ U) (copy : none ∈ V) :
    (U ∩ V).Nonempty := by
  obtain ⟨A,opened,contains,_,projects⟩ := left
  obtain ⟨B,other,_,extra,returns⟩ := right
  by_contra disjoint
  apply nonisolated
  have equal : A ∩ B = {x} := Subset.antisymm
    (fun y h => Classical.byContradiction fun different =>
      disjoint ⟨some y,projects y h.1 different,returns y h.2 different⟩)
    (singleton_subset_iff.2 ⟨contains x original,extra copy⟩)
  rw [← equal]
  exact opened.inter other
abbrev DuplicatedPointsInseparable := @problem_3_2_110_b

theorem problem_3_2_111 (x : X) :
    @FirstCountableAt _ (DuplicatedPointTopology x) (some x) ↔
      @FirstCountableAt _ (DuplicatedPointTopology x) none := by
  classical
  letI := DuplicatedPointTopology x
  let swap := Equiv.swap (some x) (none : Option X)
  have continuous : Continuous swap := by
    apply continuous_def.2
    rintro U ⟨V,opened,contains,copy,projects⟩
    have fixed (y : X) (different : y ≠ x) : swap (some y) = some y :=
      Equiv.swap_apply_of_ne_of_ne (by simpa using different) (by simp)
    refine ⟨V,opened,?_,?_,?_⟩
    · intro y h
      change swap (some y) ∈ U at h
      by_cases equal : y = x
      · subst y; exact copy (by simpa [swap] using h)
      · rw [fixed y equal] at h; exact contains _ h
    · intro h
      exact contains x (by simpa [mem_preimage,swap] using h)
    · intro y h different
      exact show swap (some y) ∈ U by rw [fixed y different]; exact projects _ h different
  let exchange : Option X ≃ₜ Option X := ⟨swap,continuous,continuous⟩
  have transfer (z : Option X) (countable : FirstCountableAt z) : FirstCountableAt (exchange z) := by
    letI : (𝓝 z).IsCountablyGenerated := countable
    change (𝓝 (exchange z)).IsCountablyGenerated
    rw [← exchange.map_nhds_eq]
    infer_instance
  constructor
  · intro countable
    simpa [exchange,swap] using transfer (some x) countable
  · intro countable
    simpa [exchange,swap] using transfer none countable
abbrev DuplicateCountabilitySymmetry := @problem_3_2_111

end Wilansky.TopologyForAnalysis.Chapter03
