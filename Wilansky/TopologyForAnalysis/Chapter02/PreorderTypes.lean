import Wilansky.TopologyForAnalysis.Chapter02.FinitePreorders
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! The number of ways to add two points depends only on the isomorphism
type of the original relation. A table of types and relabelings therefore
reduces the count to one extension sum per type. The table is checked by
comparing the number of distinct relabeled relations with the known count. -/

namespace Wilansky.TopologyForAnalysis.Chapter02.FinitePreorders
variable {k : ℕ}

def extensionCount (strict : Bool) (r : Rel (Fin k)) : ℕ :=
  ∑ a : (Fin k → Bool) × (Fin k → Bool), if Fits strict r a.1 a.2 then
    ∑ b : (Fin k → Bool) × (Fin k → Bool), if Fits strict r b.1 b.2 then
      weight strict (decide (Link a.1 a.2 b.1 b.2 true)) (decide (Link a.1 a.2 b.1 b.2 false))
        (decide (Link b.1 b.2 a.1 a.2 true)) (decide (Link b.1 b.2 a.1 a.2 false))
    else 0 else 0

noncomputable def maskEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (bits_bijective k)

theorem extensionCount_masks (strict : Bool) (r : Rel (Fin k)) :
    (∑ a : Fin (2 ^ k) × Fin (2 ^ k), if Fits strict r (bits k a.1) (bits k a.2) then
      ∑ b : Fin (2 ^ k) × Fin (2 ^ k), if Fits strict r (bits k b.1) (bits k b.2) then
        weight strict
          (decide (Link (bits k a.1) (bits k a.2) (bits k b.1) (bits k b.2) true))
          (decide (Link (bits k a.1) (bits k a.2) (bits k b.1) (bits k b.2) false))
          (decide (Link (bits k b.1) (bits k b.2) (bits k a.1) (bits k a.2) true))
          (decide (Link (bits k b.1) (bits k b.2) (bits k a.1) (bits k a.2) false))
      else 0 else 0) = extensionCount strict r := by
  refine Fintype.sum_equiv ((maskEquiv k).prodCongr (maskEquiv k)) _ _ fun a => ?_
  refine if_congr Iff.rfl ?_ rfl
  exact Fintype.sum_equiv ((maskEquiv k).prodCongr (maskEquiv k)) _ _ fun b => rfl

theorem preorderCount_eq_extensions (strict : Bool) (k : ℕ) :
    preorderCount strict (Fin (k + 2)) =
      ∑ r ∈ Finset.univ.filter (Good (α := Fin k) strict), extensionCount strict r := by
  rw [preorderCount_eq_sum, Finset.sum_filter]
  refine Fintype.sum_equiv ((Equiv.refl (Fin k)).arrowCongr (maskEquiv k)) _ _ fun r => ?_
  exact if_congr Iff.rfl (extensionCount_masks strict _) rfl

theorem extensions_eq (strict : Bool) {masks : List ℕ} (all : Lists k masks)
    (r : Fin k → Fin (2 ^ k)) :
    extensions strict masks (rowList fun i => (r i).val) =
      extensionCount strict (fun i => bits k (r i)) := by
  rw [← extensionCount_masks, extensions, sumList_candidates all]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [sumList_candidates all]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [weight, weightMask, linkMask, link_true_iff, link_false_iff]

section Relabel
variable (σ : Equiv.Perm (Fin k))

theorem forall_relabel (P : Fin k → Prop) : (∀ x, P (σ x)) ↔ ∀ x, P x :=
  σ.forall_congr_right

theorem forall_relabel₂ (P : Fin k → Fin k → Prop) :
    (∀ x y, P (σ x) (σ y)) ↔ ∀ x y, P x y :=
  ⟨fun h x y => by simpa using h (σ.symm x) (σ.symm y), fun h x y => h _ _⟩

theorem fits_relabel (strict : Bool) (r : Rel (Fin k)) (low up : Fin k → Bool) :
    Fits strict (fun x y => r (σ x) (σ y)) (low ∘ σ) (up ∘ σ) ↔ Fits strict r low up :=
  and_congr (forall_relabel₂ σ fun x y => r x y → low y → low x) <|
    and_congr (forall_relabel₂ σ fun x y => up x → r x y → up y) <|
    and_congr (forall_relabel₂ σ fun x y => low x → up y → r x y) <|
    imp_congr Iff.rfl (forall_relabel σ fun x => low x → ¬ up x)

theorem link_relabel (low up low' up' : Fin k → Bool) (p : Bool) :
    Link (low ∘ σ) (up ∘ σ) (low' ∘ σ) (up' ∘ σ) p ↔ Link low up low' up' p :=
  and_congr (imp_congr Iff.rfl (and_congr (forall_relabel σ fun x => low x → low' x)
    (forall_relabel σ fun x => up' x → up x)))
    (imp_congr Iff.rfl (forall_relabel σ fun x => up x → ¬ low' x))

theorem good_relabel (strict : Bool) {r : Rel (Fin k)} (good : Good strict r) :
    Good strict (fun x y => r (σ x) (σ y)) :=
  ⟨fun _ => good.1 _, fun _ _ _ => good.2.1 _ _ _,
    fun s _ _ first second => σ.injective (good.2.2 s _ _ first second)⟩

theorem extensionCount_relabel (strict : Bool) (r : Rel (Fin k)) :
    extensionCount strict (fun x y => r (σ x) (σ y)) = extensionCount strict r := by
  let e : (Fin k → Bool) ≃ (Fin k → Bool) := σ.symm.arrowCongr (Equiv.refl _)
  refine (Fintype.sum_equiv (e.prodCongr e) _ _ fun a => ?_).symm
  refine if_congr (fits_relabel σ strict r a.1 a.2).symm ?_ rfl
  refine Fintype.sum_equiv (e.prodCongr e) _ _ fun b => ?_
  refine if_congr (fits_relabel σ strict r b.1 b.2).symm ?_ rfl
  congr 1 <;> exact decide_eq_decide.2 (link_relabel σ _ _ _ _ _).symm

end Relabel

/-! List operations written as direct folds, which the kernel reduces much
faster than compiled structural recursion. -/

section Folds
variable {β : Type*}

def sieve (p : β → Bool) (l : List β) : List β :=
  List.rec [] (fun x _ rest => bif p x then x :: rest else rest) l

def every (p : β → Bool) (l : List β) : Bool :=
  List.rec true (fun x _ rest => bif p x then rest else false) l

def total (f : β → ℕ) (l : List β) : ℕ := List.rec 0 (fun x _ rest => Nat.add (f x) rest) l

def size (l : List β) : ℕ := List.rec 0 (fun _ _ rest => Nat.succ rest) l

def pairTotal (w : β → β → ℕ) (l : List β) : ℕ :=
  List.rec 0 (fun x l rest => Nat.add (Nat.add (w x x) (Nat.mul 2 (total (w x) l))) rest) l

def pairWith (a : β) (l : List β) (more : List (β × β)) : List (β × β) :=
  List.rec more (fun b _ rest => (a, b) :: rest) l

theorem sieve_eq (p : β → Bool) (l : List β) : sieve p l = l.filter p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (bif p x then x :: sieve p l else sieve p l) = _
    rw [ih]; cases h : p x <;> simp [h]

theorem every_eq (p : β → Bool) (l : List β) : every p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (bif p x then every p l else false) = _
    rw [ih]; cases h : p x <;> simp [h]

theorem total_eq (f : β → ℕ) (l : List β) : total f l = sumList f l := by
  induction l with
  | nil => rfl
  | cons x l ih => change f x + total f l = _; rw [ih, sumList]

theorem size_eq (l : List β) : size l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => change size l + 1 = _; rw [ih, List.length_cons]

theorem pairTotal_eq (w : ℕ × ℕ → ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) :
    pairTotal w l = pairSum w l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change w x x + 2 * total (w x) l + pairTotal w l = _
    rw [ih, total_eq]; rfl

theorem pairWith_eq (a : β) (l : List β) (more : List (β × β)) :
    pairWith a l more = (l.map fun b => (a, b)) ++ more := by
  induction l with
  | nil => rfl
  | cons b l ih => change (a, b) :: pairWith a l more = _; rw [ih]; rfl

end Folds

def addedPairs (strict : Bool) (masks : List ℕ) (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [] (fun a _ rest => pairWith a (sieve (fun b => (!strict || disj a b) &&
      every (fun x => !bit a x.1 || sub b x.2) rows)
    (sieve (fun b => every (fun x => !bit b x.1 || sub x.2 b) rows) masks)) rest)
    (sieve (fun a => every (fun x => disj x.2 a || bit a x.1) rows) masks)

theorem addedPairs_eq (strict : Bool) (masks : List ℕ) (rows : List (ℕ × ℕ)) :
    addedPairs strict masks rows = fastCandidates strict masks rows := by
  have fold : ∀ (g : ℕ → List ℕ) (l : List ℕ),
      (List.rec [] (fun a _ rest => pairWith a (g a) rest) l : List (ℕ × ℕ)) =
        l.flatMap fun a => (g a).map fun b => (a, b) := by
    intro g l
    induction l with
    | nil => rfl
    | cons a l ih =>
      change pairWith a (g a) (List.rec [] (fun a _ rest => pairWith a (g a) rest) l) = _
      rw [ih, pairWith_eq, List.flatMap_cons]
  rw [addedPairs, fold]
  simp only [sieve_eq, every_eq]
  rfl

/-! Relations and relabelings are packed into natural numbers. -/

def row (k R i : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul k i)) (2 ^ k)
def packed (k R : ℕ) : Rel (Fin k) := fun x y => bit R (Nat.add (Nat.mul k x) y)
def image (p i : ℕ) : ℕ := Nat.land (Nat.shiftRight p (Nat.mul 3 i)) 7

def IsRelabeling (k p : ℕ) : Prop :=
  (∀ x : Fin k, image p x < k) ∧ ∀ x y : Fin k, image p x = image p y → x = y

instance (k p : ℕ) : Decidable (IsRelabeling k p) := by unfold IsRelabeling; infer_instance

noncomputable def IsRelabeling.perm {p : ℕ} (h : IsRelabeling k p) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun x => ⟨image p x, h.1 x⟩) <| Finite.injective_iff_bijective.mp
    fun x y same => h.2 x y (congrArg Fin.val same)

/-- The relation `R` relabeled by `p`. -/
def relabeled (k : ℕ) (t : ℕ × ℕ) : Rel (Fin k) :=
  fun x y => bit t.1 (Nat.add (Nat.mul k (image t.2 x)) (image t.2 y))

def key (k R p : ℕ) (cells : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun c _ rest => Nat.add (Nat.mul 2 rest)
    (Nat.land (Nat.shiftRight R (Nat.add (Nat.mul k (image p c.1)) (image p c.2))) 1)) cells

theorem key_cons (k R p : ℕ) (c : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    key k R p (c :: l) = Nat.add (Nat.mul 2 (key k R p l))
      (Nat.land (Nat.shiftRight R (Nat.add (Nat.mul k (image p c.1)) (image p c.2))) 1) := rfl

theorem bit_toNat (m i : ℕ) : Nat.land (Nat.shiftRight m i) 1 = (bit m i).toNat := by
  have small : Nat.land (Nat.shiftRight m i) 1 < 2 := by
    change (m >>> i) &&& 1 < 2
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  unfold bit
  interval_cases h : Nat.land (Nat.shiftRight m i) 1 <;> rfl

theorem key_congr {s t : ℕ × ℕ} (same : relabeled k s = relabeled k t) :
    ∀ cells : List (ℕ × ℕ), (∀ c ∈ cells, c.1 < k ∧ c.2 < k) →
      key k s.1 s.2 cells = key k t.1 t.2 cells
  | [], _ => rfl
  | c :: l, inside => by
    have here := inside c (by simp)
    have value := congrFun (congrFun same ⟨c.1, here.1⟩) ⟨c.2, here.2⟩
    simp only [relabeled] at value
    simp only [key_cons, bit_toNat, value, key_congr same l fun d h => inside d (by simp [h])]

/-- Split by binary digits to test that all entries differ. -/
def distinct (digits : ℕ) : List ℕ → Bool :=
  Nat.rec (fun l => List.rec true (fun _ tail _ => List.rec true (fun _ _ _ => false) tail) l)
    (fun n test l => List.rec true (fun _ _ _ =>
      bif test (sieve (fun m => bit m n) l) then test (sieve (fun m => !bit m n) l) else false) l)
    digits

theorem nodup_of_distinct : ∀ (n : ℕ) (l : List ℕ), distinct n l = true → l.Nodup
  | _, [], _ => List.nodup_nil
  | 0, [_], _ => List.nodup_singleton _
  | 0, _ :: _ :: _, h => Bool.noConfusion h
  | n + 1, x :: l, h => by
    change (bif distinct n (sieve (fun m => bit m n) (x :: l)) then
      distinct n (sieve (fun m => !bit m n) (x :: l)) else false) = true at h
    rw [Bool.cond_false_right, Bool.and_eq_true] at h
    have first := nodup_of_distinct n _ h.1
    have second := nodup_of_distinct n _ h.2
    rw [sieve_eq, List.nodup_iff_count_le_one] at first second
    rw [List.nodup_iff_count_le_one]
    intro a
    cases b : bit a n with
    | true => rw [← List.count_filter (p := fun m => bit m n) b]; exact first a
    | false => rw [← List.count_filter (p := fun m => !bit m n) (by simp [b])]; exact second a

/-- A relation, a mask selecting relabelings, and the rows of the relation. -/
abbrev Entry := ℕ × ℕ × List (ℕ × ℕ)

def chosen (perms : List (ℕ × ℕ)) (t : Entry) : List (ℕ × ℕ) :=
  sieve (fun q => bit t.2.1 q.1) perms

theorem mem_of_chosen {perms : List (ℕ × ℕ)} {t : Entry} {q : ℕ × ℕ} (h : q ∈ chosen perms t) :
    q ∈ perms := by
  rw [chosen, sieve_eq] at h
  exact List.mem_of_mem_filter h

def tableKeys (k : ℕ) (cells perms : List (ℕ × ℕ)) (table : List Entry) : List ℕ :=
  List.rec [] (fun t _ rest =>
    List.rec rest (fun q _ more => key k t.1 q.2 cells :: more) (chosen perms t)) table

theorem tableKeys_eq (k : ℕ) (cells perms : List (ℕ × ℕ)) (table : List Entry) :
    tableKeys k cells perms table =
      table.flatMap fun t => (chosen perms t).map fun q => key k t.1 q.2 cells := by
  induction table with
  | nil => rfl
  | cons t table ih =>
    rw [List.flatMap_cons, ← ih]
    change (List.rec (tableKeys k cells perms table)
      (fun q _ more => key k t.1 q.2 cells :: more) (chosen perms t) : List ℕ) = _
    induction chosen perms t with
    | nil => rfl
    | cons q l ih => exact congrArg (key k t.1 q.2 cells :: ·) ih

def fastExtensions (strict : Bool) (masks : List ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  pairTotal (fastWeight strict.toNat) (addedPairs strict masks rows)

def tableSum (strict : Bool) (masks : List ℕ) (perms : List (ℕ × ℕ)) (table : List Entry) : ℕ :=
  total (fun t => Nat.mul (size (chosen perms t)) (fastExtensions strict masks t.2.2)) table

def goodEntry (k : ℕ) (strict : Bool) (t : Entry) : Bool :=
  decide (t.2.2 = rowList (k := k) fun i => row k t.1 i) && goodMask strict t.2.2

theorem fastExtensions_eq (strict : Bool) (masks : List ℕ) (rows : List (ℕ × ℕ)) :
    fastExtensions strict masks rows = extensions strict masks rows := by
  rw [fastExtensions, pairTotal_eq, addedPairs_eq, pairSum_eq (fastWeight_comm _), extensions, sumList_fastCandidates]
  congr 1
  funext a
  rw [sumList_fastCandidates]
  congr 1
  funext b
  exact fastWeight_eq strict a b

theorem row_bits (R : ℕ) (i : Fin k) (small : row k R i < 2 ^ k) :
    bits k (⟨row k R i, small⟩ : Fin (2 ^ k)) = packed k R i := by
  funext y
  simp only [bits, packed, bit_eq, row]
  change (R >>> (k * i.val) % 2 ^ k).testBit y = R.testBit (k * i.val + y.val)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp

theorem preorderCount_eq_table (strict : Bool) {masks : List ℕ} (all : Lists k masks)
    {cells perms : List (ℕ × ℕ)} {table : List Entry} (digits : ℕ)
    (inside : ∀ c ∈ cells, c.1 < k ∧ c.2 < k)
    (relabelings : ∀ q ∈ perms, IsRelabeling k q.2)
    (good : table.all (goodEntry k strict) = true)
    (separate : distinct digits (tableKeys k cells perms table) = true)
    (complete : size (tableKeys k cells perms table) = preorderCount strict (Fin k)) :
    preorderCount strict (Fin (k + 2)) = tableSum strict masks perms table := by
  let pairs := table.flatMap fun t => (chosen perms t).map fun q => (t.1, q.2)
  have keys : tableKeys k cells perms table = pairs.map fun s => key k s.1 s.2 cells := by
    simp [tableKeys_eq, pairs, List.map_flatMap, Function.comp_def]
  have small (R : ℕ) (i : Fin k) : row k R i < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have entry {t : Entry} (member : t ∈ table) :
      Good strict (packed k t.1) ∧
        fastExtensions strict masks t.2.2 = extensionCount strict (packed k t.1) := by
    have test := List.all_eq_true.mp good t member
    rw [goodEntry, Bool.and_eq_true, decide_eq_true_iff] at test
    have rows : (fun i : Fin k => bits k (⟨row k t.1 i, small t.1 i⟩ : Fin (2 ^ k))) = packed k t.1 :=
      funext fun i => row_bits t.1 i _
    constructor
    · rw [← rows, ← goodMask_iff]
      exact test.1 ▸ test.2
    · rw [fastExtensions_eq, test.1, ← rows, ← extensions_eq strict all]
  have move {t : Entry} {q : ℕ × ℕ} (member : q ∈ chosen perms t) :
      ∃ σ : Equiv.Perm (Fin k), relabeled k (t.1, q.2) =
        fun x y => packed k t.1 (σ x) (σ y) :=
    ⟨(relabelings q (mem_of_chosen member)).perm, rfl⟩
  have nodup : (pairs.map (relabeled k)).Nodup := by
    have apart := nodup_of_distinct _ _ separate
    rw [keys, List.Nodup, List.pairwise_map] at apart
    rw [List.Nodup, List.pairwise_map]
    exact apart.imp fun differ same => differ (key_congr same cells inside)
  have covers : (pairs.map (relabeled k)).toFinset =
      Finset.univ.filter (Good (α := Fin k) strict) := by
    refine Finset.eq_of_subset_of_card_le (fun r member => ?_) ?_
    · simp only [pairs, List.mem_toFinset, List.mem_map, List.mem_flatMap] at member
      obtain ⟨_, ⟨t, first, q, second, rfl⟩, rfl⟩ := member
      obtain ⟨σ, eq⟩ := move second
      rw [eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good_relabel σ strict (entry first).1⟩
    · rw [List.toFinset_card_of_nodup nodup, List.length_map]
      change preorderCount strict (Fin k) ≤ _
      rw [← complete, size_eq, keys, List.length_map]
  rw [preorderCount_eq_extensions, ← covers, List.sum_toFinset _ nodup, List.map_map, tableSum, total_eq]
  simp only [size_eq]
  have asSum (f : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) : (l.map f).sum = sumList f l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [sumList, ih]
  rw [asSum, sumList_flatMap]
  have block (t : Entry) (member : t ∈ table) :
      sumList (extensionCount strict ∘ relabeled k)
        ((chosen perms t).map fun q => (t.1, q.2)) =
      Nat.mul (chosen perms t).length (fastExtensions strict masks t.2.2) := by
    rw [(entry member).2, sumList_map]
    have constant : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, q ∈ chosen perms t) →
        sumList (fun q => (extensionCount strict ∘ relabeled k) (t.1, q.2)) l =
          l.length * extensionCount strict (packed k t.1) := by
      intro l
      induction l with
      | nil => simp [sumList]
      | cons q l ih =>
        intro sub
        obtain ⟨σ, eq⟩ := move (sub q (by simp))
        rw [sumList, ih fun p h => sub p (by simp [h]), Function.comp_apply, eq,
          extensionCount_relabel, List.length_cons]
        ring
    exact constant _ fun _ h => h
  have sums : ∀ l : List Entry, (∀ t ∈ l, t ∈ table) →
      sumList (fun t => sumList (extensionCount strict ∘ relabeled k)
        ((chosen perms t).map fun q => (t.1, q.2))) l =
      sumList (fun t => Nat.mul (chosen perms t).length
        (fastExtensions strict masks t.2.2)) l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons t l ih =>
      intro sub
      rw [sumList, sumList, block t (sub t (by simp)), ih fun s h => sub s (by simp [h])]
  exact sums table fun _ h => h

end Wilansky.TopologyForAnalysis.Chapter02.FinitePreorders
