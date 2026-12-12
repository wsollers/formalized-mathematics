import Abbott.UnderstandingAnalysis.Chapter01.Cardinality

namespace Abbott.UnderstandingAnalysis.Chapter01

/-- Internal index zero is Abbott's layer A₁. -/
def BernsteinLayer {X Y : Type*} (f : X → Y) (g : Y → X) : ℕ → Set X
  | 0 => (Set.range g)ᶜ
  | n + 1 => g '' (f '' BernsteinLayer f g n)

theorem BernsteinLayersDisjoint {X Y : Type*} (f : X → Y) (g : Y → X)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Pairwise (fun m n => Disjoint (BernsteinLayer f g m) (BernsteinLayer f g n)) := by
  intro m
  induction m with
  | zero =>
    intro n hne
    cases n with
    | zero => exact (hne rfl).elim
    | succ n =>
      apply Set.disjoint_left.mpr
      rintro x hx ⟨y, _, rfl⟩
      exact hx (Set.mem_range_self y)
  | succ m ih =>
    intro n hne
    cases n with
    | zero =>
      apply Set.disjoint_left.mpr
      rintro x ⟨y, _, rfl⟩ hx
      exact hx (Set.mem_range_self y)
    | succ n =>
      apply Set.disjoint_left.mpr
      rintro x ⟨y, ⟨a, ha, rfl⟩, rfl⟩ ⟨z, ⟨b, hb, rfl⟩, he⟩
      have hab := hf (hg he)
      subst b
      exact Set.disjoint_left.mp (ih (fun h => hne (congrArg Nat.succ h))) ha hb

theorem exercise_1_5_11_a {X Y : Type*} (A : Set X) (B : Set Y)
    (f : X → Y) (g : Y → X) (hf : Set.BijOn f A B) (hg : Set.BijOn g Bᶜ Aᶜ) :
    Nonempty (X ≃ Y) := by
  classical
  exact ⟨(Equiv.Set.sumCompl A).symm.trans
    ((Equiv.sumCongr hf.equiv hg.equiv.symm).trans (Equiv.Set.sumCompl B))⟩
abbrev BijectionFromComplementaryPartialBijections := @exercise_1_5_11_a

theorem exercise_1_5_11_b {X Y : Type*} (f : X → Y) (g : Y → X)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Pairwise (fun m n : ℕ+ => Disjoint (BernsteinLayer f g m.natPred)
      (BernsteinLayer f g n.natPred)) ∧
    Pairwise (fun m n : ℕ+ => Disjoint (f '' BernsteinLayer f g m.natPred)
      (f '' BernsteinLayer f g n.natPred)) := by
  have hp : Pairwise (fun m n : ℕ+ => Disjoint (BernsteinLayer f g m.natPred)
      (BernsteinLayer f g n.natPred)) := by
    intro m n hmn
    apply BernsteinLayersDisjoint f g hf hg
    intro h
    exact hmn (Equiv.pnatEquivNat.injective h)
  refine ⟨hp, ?_⟩
  intro m n hmn
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
  have he' := hf he
  subst z
  exact Set.disjoint_left.mp (hp hmn) hx hz
abbrev BernsteinLayersAndImagesPairwiseDisjoint := @exercise_1_5_11_b

theorem theorem_P045L018 {X Y : Type*} (f : X → Y) (g : Y → X)
    (hg : Function.Injective g) (h : BernsteinLayer f g 0 = ∅) : Nonempty (X ≃ Y) := by
  have hs : Function.Surjective g := by
    intro x
    by_contra hn
    have hm : x ∈ BernsteinLayer f g 0 := hn
    rw [h] at hm
    exact hm
  exact ⟨(Equiv.ofBijective g ⟨hg, hs⟩).symm⟩
abbrev EmptyFirstBernsteinLayerGivesBijection := @theorem_P045L018

theorem exercise_1_5_11_c {X Y : Type*} (f : X → Y) (g : Y → X)
    (hf : Function.Injective f) :
    Set.BijOn f (⋃ n : ℕ+, BernsteinLayer f g n.natPred)
      (⋃ n : ℕ+, f '' BernsteinLayer f g n.natPred) := by
  rw [← Set.image_iUnion]
  exact ⟨Set.mapsTo_image _ _, hf.injOn, Set.surjOn_image _ _⟩
abbrev BernsteinMapOntoUnionOfImages := @exercise_1_5_11_c

theorem BernsteinUnionEquation {X Y : Type*} (f : X → Y) (g : Y → X) :
    (⋃ n, BernsteinLayer f g n) = (Set.range g)ᶜ ∪
      g '' (f '' (⋃ n, BernsteinLayer f g n)) := by
  rw [Set.image_iUnion, Set.image_iUnion]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n => exact Or.inr ⟨n, hn⟩
  · rintro (h | ⟨n, hn⟩)
    · exact ⟨0, h⟩
    · exact ⟨n+1, hn⟩

theorem BernsteinPositiveUnion {X Y : Type*} (f : X → Y) (g : Y → X) :
    (⋃ n : ℕ+, BernsteinLayer f g n.natPred) = ⋃ n : ℕ, BernsteinLayer f g n := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n.natPred, hn⟩
  · rintro ⟨n, hn⟩; exact ⟨n.succPNat, by simpa using hn⟩

theorem exercise_1_5_11_d {X Y : Type*} (f : X → Y) (g : Y → X)
    (hg : Function.Injective g) :
    Set.BijOn g (⋃ n : ℕ+, f '' BernsteinLayer f g n.natPred)ᶜ
      (⋃ n : ℕ+, BernsteinLayer f g n.natPred)ᶜ := by
  rw [← Set.image_iUnion, BernsteinPositiveUnion]
  let A := ⋃ n, BernsteinLayer f g n
  have he : A = (Set.range g)ᶜ ∪ g '' (f '' A) := BernsteinUnionEquation f g
  dsimp only [A] at he
  refine ⟨?_, hg.injOn, ?_⟩
  · intro y hy hgy
    rw [he] at hgy
    rcases hgy with h | ⟨z,hz,hz'⟩
    · exact h (Set.mem_range_self y)
    · exact hy ((hg hz') ▸ hz)
  · intro x hx
    have hr : x ∈ Set.range g := by
      by_contra hn
      apply hx
      rw [he]
      exact Or.inl hn
    obtain ⟨y,rfl⟩ := hr
    refine ⟨y, ?_, rfl⟩
    intro hy
    apply hx
    rw [he]
    exact Or.inr ⟨y, hy, rfl⟩
abbrev BernsteinComplementMapOntoComplement := @exercise_1_5_11_d

theorem theorem_P045L005 {X Y : Type*} (f : X → Y) (g : Y → X)
    (hf : Function.Injective f) (hg : Function.Injective g) : Nonempty (X ≃ Y) :=
  exercise_1_5_11_a _ _ f g (exercise_1_5_11_c f g hf) (exercise_1_5_11_d f g hg)
abbrev SchroederBernsteinFromLayerConstruction := @theorem_P045L005

end Abbott.UnderstandingAnalysis.Chapter01
