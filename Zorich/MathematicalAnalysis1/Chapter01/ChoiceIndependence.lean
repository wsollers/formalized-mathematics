import Zorich.MathematicalAnalysis1.Chapter01.SetFormulas

/-! §1.4.2, PDF 50:26–29. Complete the model and exhibit a disjoint
family of nonempty sets without a set of representatives. -/

namespace Zorich.MathematicalAnalysis1.Chapter01
noncomputable section
namespace ChoiceModel
open ZFSet Filter

private theorem empty_exists : ∃ E : Object, ∀ x, x ∉ E := by
  obtain ⟨E,h⟩ := collect (fun _ => False) ∅ (fun _ h => h.elim) (Eventually.of_forall fun _ _ => Iff.rfl)
  exact ⟨E,fun x => (h x).mp⟩

private theorem successor_exists (x : Object) :
    ∃ Y : Object, ∀ z, z ∈ Y ↔ z = x ∨ z ∈ x := by
  apply collect _ (insert x.val (contents x.val))
  · rintro z (rfl | h)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ h
  filter_upwards [eventually_fixed x] with i fixed z
  have member := flip_mem i z x
  have same : flip i z = flip i x ↔ z = x := (flip_twice i).injective.eq_iff
  rw [fixed] at member same
  exact or_congr same member

-- Form the empty set and each successor internally. Induction shows
-- that every one of these sets, hence also their range, is fixed.
theorem infinity_exists : ∃ A E : Object, (∀ x, x ∉ E) ∧ E ∈ A ∧
    ∀ x ∈ A, ∃ y ∈ A, ∀ z, z ∈ y ↔ z = x ∨ z ∈ x := by
  obtain ⟨E,empty⟩ := empty_exists
  choose next step using successor_exists
  let numeral : ℕ → Object := Nat.rec E fun _ x => next x
  have fixed (i n : ℕ) : flip i (numeral n) = numeral n := by
    induction n with
    | zero =>
      apply object_ext
      intro x
      obtain ⟨y,rfl⟩ := (flip_twice i).surjective x
      rw [flip_mem]
      exact iff_of_false (empty y) (empty _)
    | succ n ih =>
      apply object_ext
      intro x
      obtain ⟨y,rfl⟩ := (flip_twice i).surjective x
      rw [flip_mem]
      change y ∈ next (numeral n) ↔ flip i y ∈ next (numeral n)
      rw [step, step]
      have same : flip i y = flip i (numeral n) ↔ y = numeral n := (flip_twice i).injective.eq_iff
      have member := flip_mem i y (numeral n)
      rw [ih] at same member
      exact (or_congr same member).symm
  have invariant (i : ℕ) (x : Object) :
      (∃ n, flip i x = numeral n) ↔ ∃ n, x = numeral n := by
    apply exists_congr
    intro n
    have same : flip i x = flip i (numeral n) ↔ x = numeral n := (flip_twice i).injective.eq_iff
    rwa [fixed] at same
  obtain ⟨A,members⟩ := collect (fun x => ∃ n, x = numeral n)
    (ZFSet.range fun n => (numeral n).val)
    (by rintro _ ⟨n,rfl⟩; exact mem_range_self n)
    (Eventually.of_forall invariant)
  refine ⟨A,E,empty,(members _).mpr ⟨0,rfl⟩,fun x hx => ?_⟩
  obtain ⟨n,rfl⟩ := (members _).mp hx
  exact ⟨_,(members _).mpr ⟨n+1,rfl⟩,step _⟩

theorem supported_model : FirstSeven Object :=
  ⟨fun _ _ => ⟨by rintro rfl _; rfl,object_ext⟩, separation_exists,
    union_exists, pair_exists, power_exists, infinity_exists, replacement_exists⟩

-- The two members of each row are exchanged by the permutation
-- indexed by that row. All other permutations leave them fixed.
private theorem atom_hereditary (k : Label) : hereditary (atom k) := by
  intro n
  induction n with
  | zero =>
    rw [supportedAt]
    filter_upwards [eventually_gt_atTop k.1] with i large
    simp [permute_atom, toggle, large.ne]
  | succ n ih =>
    intro y hy
    rw [contents_atom, mem_singleton] at hy
    exact hy.symm ▸ ih

def point (i : ℕ) (b : Bool) : Object := ⟨atom (i,b), atom_hereditary _⟩

theorem flip_point (i j : ℕ) (b : Bool) :
    flip i (point j b) = point j (if j = i then !b else b) :=
  Subtype.ext (permute_atom i (j,b))

def row (i : ℕ) : Object := (pair_exists (point i false) (point i true)).choose

theorem row_members (i : ℕ) (x : Object) : x ∈ row i ↔ ∃ b, x = point i b := by
  apply (pair_exists (point i false) (point i true)).choose_spec x |>.trans
  simp [Bool.exists_bool]

theorem row_fixed (i j : ℕ) : flip i (row j) = row j := by
  have preserved (x : Object) (h : x ∈ row j) : flip i x ∈ row j := by
    obtain ⟨b,rfl⟩ := (row_members j x).mp h
    exact (row_members j _).mpr ⟨_,flip_point i j b⟩
  apply object_ext
  intro y
  obtain ⟨x,rfl⟩ := (flip_twice i).surjective y
  rw [flip_mem]
  exact ⟨preserved x, fun h => by simpa only [flip_twice i x] using preserved _ h⟩

theorem no_representatives : ¬ Eighth Object := by
  intro choice
  have invariant (i : ℕ) (X : Object) :
      (∃ n, flip i X = row n) ↔ ∃ n, X = row n := by
    apply exists_congr
    intro n
    have same : flip i X = flip i (row n) ↔ X = row n := (flip_twice i).injective.eq_iff
    rwa [row_fixed] at same
  obtain ⟨M,family⟩ := collect (fun X => ∃ n, X = row n)
    (ZFSet.range fun n => (row n).val)
    (by rintro _ ⟨n,rfl⟩; exact mem_range_self n)
    (Eventually.of_forall invariant)
  have inhabited (X : Object) (hX : X ∈ M) : ∃ x, x ∈ X := by
    obtain ⟨n,rfl⟩ := (family X).mp hX
    exact ⟨_,(row_members n _).mpr ⟨false,rfl⟩⟩
  have disjoint (X : Object) (hX : X ∈ M) (Y : Object) (hY : Y ∈ M)
      (z : Object) (hx : z ∈ X) (hy : z ∈ Y) : X = Y := by
    obtain ⟨n,rfl⟩ := (family X).mp hX
    obtain ⟨m,rfl⟩ := (family Y).mp hY
    obtain ⟨b,rfl⟩ := (row_members n z).mp hx
    obtain ⟨c,same⟩ := (row_members m _).mp hy
    have labels : (n,b) = (m,c) := atom_injective (congrArg Subtype.val same)
    exact congrArg row (congrArg Prod.fst labels)
  obtain ⟨C,selector⟩ := choice M inhabited disjoint
  -- Any proposed selector is fixed by some late exchange. On that row
  -- its chosen member must then be accompanied by the opposite member.
  obtain ⟨i,fixed⟩ := (eventually_fixed C).exists
  obtain ⟨x,⟨hx,hC⟩,unique⟩ := selector (row i) ((family _).mpr ⟨i,rfl⟩)
  have same := unique (flip i x)
    ⟨row_fixed i i ▸ (flip_mem i x (row i)).mpr hx,fixed ▸ (flip_mem i x C).mpr hC⟩
  obtain ⟨b,rfl⟩ := (row_members i x).mp hx
  rw [flip_point, if_pos rfl] at same
  have absurd : (i,!b) = (i,b) := atom_injective (congrArg Subtype.val same)
  cases b <;> simp at absurd

end ChoiceModel

open ChoiceModel

-- The same first-order principles 1–7 have models on both sides
-- of the disjoint-family choice statement, hence entail neither side.
theorem p050_l28 :
    (∃ (V : Type 1) (_ : Membership V V), FirstSeven V ∧ Eighth V) ∧
    (∃ (V : Type 1) (_ : Membership V V), FirstSeven V ∧ ¬ Eighth V) :=
  ⟨⟨Code,inferInstance,ordinary_model⟩,⟨Object,inferInstance,supported_model,no_representatives⟩⟩

abbrev ChoiceIndependence := p050_l28

end
end Zorich.MathematicalAnalysis1.Chapter01
