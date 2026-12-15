import Tao.Analysis1.Chapter08.Cantor

/-! §8.3. The ambient type X is C, so the injection lands inside A. -/
namespace Tao.Analysis1.Chapter08
open Chapter03 Set Function
variable {X Y Z : Type*} {A B : Set X} {f : X → X}

-- 215:10-12 Start with the missing strip and take successive images.
def exercise_8_3_2_layers (A B : Set X) (f : X → X) : ℕ → Set X
  | 0 => B \ A
  | n+1 => f '' exercise_8_3_2_layers A B f n
abbrev Layers := @exercise_8_3_2_layers

-- 215:12-14 Strip off common iterations; layer zero misses every positive layer.
theorem exercise_8_3_2_disjoint (hf : Injective f) (ha : ∀ x, f x ∈ A) (B : Set X) :
    Pairwise (fun i j => Disjoint (Layers A B f i) (Layers A B f j)) := by
  intro n m h
  apply Set.disjoint_left.mpr
  intro x hx hy
  induction n generalizing m x with
  | zero =>
    cases m with
    | zero => exact h rfl
    | succ m =>
      obtain ⟨y,_,rfl⟩ := hy
      exact hx.2 (ha y)
  | succ n ih =>
    obtain ⟨y,hy',rfl⟩ := hx
    cases m with
    | zero => exact hy.2 (ha y)
    | succ m =>
      obtain ⟨z,hz,e⟩ := hy
      exact ih (fun u => h (congrArg Nat.succ u)) hy' (hf e ▸ hz)
abbrev IteratedStripsDisjoint := @exercise_8_3_2_disjoint

def strips (A B : Set X) (f : X → X) := ⋃ n, Layers A B f n
def later (A B : Set X) (f : X → X) := ⋃ n, Layers A B f (n+1)

-- 215:14-17 On the positive layers the map goes one step backwards, elsewhere it fixes x.
theorem exercise_8_3_2 (ab : A ⊆ B) (hf : Injective f) (ha : ∀ x, f x ∈ A) :
    ∃ g : A ≃ B, (∀ x : A, x.val ∈ later A B f → f (g x).val = x.val) ∧
      ∀ x : A, x.val ∉ later A B f → (g x).val = x.val := by
  classical
  let D := strips A B f
  have sub : D ⊆ B := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    cases n with
    | zero => exact hn.1
    | succ n => obtain ⟨y,_,rfl⟩ := hn; exact ab (ha y)
  have shift {x} (hx : x ∈ D) : f x ∈ later A B f := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,x,hn,rfl⟩
  have sub' : later A B f ⊆ D := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,hn⟩
  have stays (x : B) (h : x.val ∉ D) : x.val ∈ A :=
    Classical.byContradiction fun k => h (mem_iUnion.mpr ⟨0,x.property,k⟩)
  let t : B → A := fun x => if h : x.val ∈ D then ⟨f x,ha x⟩ else ⟨x,stays x h⟩
  have move (x : B) (h : x.val ∈ D) : (t x).val = f x := by simp [t,h]
  have fix (x : B) (h : x.val ∉ D) : (t x).val = x.val := by simp [t,h]
  have inj : Injective t := by
    intro x y eq
    have e := congrArg Subtype.val eq
    by_cases hx : x.val ∈ D <;> by_cases hy : y.val ∈ D
    · rw [move x hx,move y hy] at e
      exact Subtype.ext (hf e)
    · rw [move x hx,fix y hy] at e
      exact (hy (e ▸ sub' (shift hx))).elim
    · rw [fix x hx,move y hy] at e
      exact (hx (e.symm ▸ sub' (shift hy))).elim
    · rw [fix x hx,fix y hy] at e
      exact Subtype.ext e
  have onto : Surjective t := by
    intro x
    by_cases hx : x.val ∈ D
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      cases n with
      | zero => exact (hn.2 x.property).elim
      | succ n =>
        obtain ⟨y,hy,e⟩ := hn
        have k : y ∈ D := mem_iUnion.mpr ⟨n,hy⟩
        exact ⟨⟨y,sub k⟩,Subtype.ext ((move _ k).trans e)⟩
    · exact ⟨⟨x,ab x.property⟩,Subtype.ext (fix _ hx)⟩
  let e := Equiv.ofBijective t ⟨inj,onto⟩
  have step (x : A) : (t (e.symm x)).val = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨e.symm,?_,?_⟩
  · intro x hx
    by_cases k : (e.symm x).val ∈ D
    · exact (move _ k).symm.trans (step x)
    · exact (k (((fix _ k).symm.trans (step x)).symm ▸ sub' hx)).elim
  · intro x hx
    by_cases k : (e.symm x).val ∈ D
    · exact (hx (((move _ k).symm.trans (step x)) ▸ shift k)).elim
    · exact (fix _ k).symm.trans (step x)
abbrev ShiftPositiveLayersBack := @exercise_8_3_2

-- 215:18-19 The intermediate set and the smallest set are equinumerous.
theorem exercise_8_3_2_equal (ab : A ⊆ B) (hf : Injective f) (ha : ∀ x, f x ∈ A) :
    Equinumerous A B := by
  obtain ⟨e,_⟩ := exercise_8_3_2 ab hf ha
  exact ⟨e,e.bijective⟩
abbrev IntermediateSetEquinumerous := @exercise_8_3_2_equal

-- 215:20-25 Apply the strip construction to the image of X inside Y and the composite injection.
theorem exercise_8_3_3 (a : SizeAtMost X Y) (b : SizeAtMost Y X) : Equinumerous X Y := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨d,_⟩ := exercise_8_3_2 (subset_univ (range u)) (hu.comp hv) (fun y => ⟨v y,rfl⟩)
  let e := (Equiv.ofInjective u hu).trans (d.trans (Equiv.Set.univ Y))
  exact ⟨e,e.bijective⟩
abbrev SchroederBernsteinByLayers := @exercise_8_3_3

-- 215:28-29 Singletons embed and diagonalization excludes equality.
theorem exercise_8_3_4_power (X : Type*) : StrictlySmaller X (Set X) :=
  ⟨⟨fun x => {x},singleton_injective⟩,theorem_8_3_1 X⟩
abbrev PowerSetStrictGrowth := exercise_8_3_4_power

-- 215:29-31 Strict cardinal comparison is transitive.
theorem exercise_8_3_4_trans (h : StrictlySmaller X Y) (k : StrictlySmaller Y Z) :
    StrictlySmaller X Z := by
  obtain ⟨u,hu⟩ := h.1
  obtain ⟨v,hv⟩ := k.1
  refine ⟨⟨v ∘ u,hv.comp hu⟩,fun eq => ?_⟩
  obtain ⟨e⟩ := (EquinumerosityViaEquivalences _ _).mp eq
  exact h.2 (exercise_8_3_3 h.1 ⟨_,e.symm.injective.comp hv⟩)
abbrev StrictSizeTransitive := @exercise_8_3_4_trans

-- 215:32-33 A power set is finite or too large for an enumeration.
theorem exercise_8_3_5 (X : Type*) : ¬ Enumerable (Set X) := by
  classical
  rintro ⟨e⟩
  haveI : Countable (Set X) := Countable.of_equiv ℕ e
  haveI : Countable X := (show Injective (fun x : X => ({x} : Set X)) from singleton_injective).countable
  rcases finite_or_infinite X with h | h
  · letI := Fintype.ofFinite X
    exact not_finite_iff_infinite.mpr (Infinite.of_injective e e.injective) (by infer_instance)
  · obtain ⟨d⟩ := (CountableInfiniteBridge X).mpr ⟨inferInstance,h⟩
    exact theorem_8_3_1 X ⟨_,(d.symm.trans e).bijective⟩
abbrev NoDenumerablePowerSet := exercise_8_3_5

end Tao.Analysis1.Chapter08
