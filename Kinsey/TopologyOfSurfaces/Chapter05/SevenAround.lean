import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Seven countries, each with the six others around it in one circuit. If every corner belongs to three
countries, the seven circuits can be read in directions that fit together. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Seven
open Function

/-- The entry after `a` in a circuit of six. -/
def nxt (r : List (Fin 7)) (a : Fin 7) : Fin 7 := match r with
  | [u,v,w,x,y,z] => if a = u then v else if a = v then w else if a = w then x else
      if a = x then y else if a = y then z else u
  | _ => a

/-- The corner that `l` has with each of two neighbors around `i` also appears around `l`. -/
def fits (i l : Fin 7) (r q : List (Fin 7)) : Bool :=
  r.all fun j => nxt r j != l || nxt q i == j || nxt q j == i

def agree (i l : Fin 7) (r q : List (Fin 7)) (e f : Bool) : Bool :=
  r.all fun j => nxt r j != l || ((nxt q i != j || e == f) && (nxt q j != i || e != f))

def others (l : Fin 7) : List (Fin 7) := [1,2,3,4,5,6].filter (· ≠ l)
def ring : List (Fin 7) := [1,2,3,4,5,6]
def choices (l : Fin 7) : List (List (Fin 7)) :=
  ((others l).permutations'.map (0 :: ·)).filter fun r => fits 0 l ring r && fits l 0 r ring

/-- The reading direction of the circuit around `l`, compared with the one around `0`. -/
def sense (l : Fin 7) (r : List (Fin 7)) : Bool := l == 0 || nxt r 0 == nxt (ring.reverse) l

def both (i l : Fin 7) (r q : List (Fin 7)) : Bool := fits i l r q && fits l i q r

lemma search : ∀ a ∈ choices 1, ∀ b ∈ choices 2, both 1 2 a b = true →
    ∀ c ∈ choices 3, both 1 3 a c = true → both 2 3 b c = true →
    ∀ d ∈ choices 4, both 1 4 a d = true → both 2 4 b d = true → both 3 4 c d = true →
    ∀ e ∈ choices 5, both 1 5 a e = true → both 2 5 b e = true → both 3 5 c e = true → both 4 5 d e = true →
    ∀ f ∈ choices 6, both 1 6 a f = true → both 2 6 b f = true → both 3 6 c f = true → both 4 6 d f = true →
      both 5 6 e f = true →
    ∀ i l : Fin 7, i ≠ l → agree i l (![ring,a,b,c,d,e,f] i) (![ring,a,b,c,d,e,f] l)
      (sense i (![ring,a,b,c,d,e,f] i)) (sense l (![ring,a,b,c,d,e,f] l)) = true := by
  decide +kernel

lemma nxt_next {f : Fin 6 → Fin 7} (h : Injective f) (k : Fin 6) : nxt (List.ofFn f) (f k) = f (k+1) := by
  have e : List.ofFn f = [f 0,f 1,f 2,f 3,f 4,f 5] := by simp [List.ofFn_succ]
  rw [e]
  fin_cases k <;> simp [nxt,h.eq_iff]

section
variable (c : Fin 7 → Fin 6 → Fin 7) (inj : ∀ i, Injective (c i)) (off : ∀ i k, c i k ≠ i)
include inj off

lemma around_all {i l : Fin 7} (n : l ≠ i) : ∃ k, c i k = l := by
  have : Finset.univ.image (c i) = Finset.univ.erase i := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨off i k,Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ (inj i),Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  obtain ⟨k,_,e⟩ := Finset.mem_image.mp (this.ge (Finset.mem_erase.mpr ⟨n,Finset.mem_univ l⟩))
  exact ⟨k,e⟩

lemma in_choices {l : Fin 7} {k : Fin 6} (z : c l k = 0) :
    List.ofFn (fun m => c l (k+m)) ∈ (others l).permutations'.map (0 :: ·) := by
  have g : Injective fun m => c l (k+m) := (inj l).comp (add_right_injective k)
  have e : List.ofFn (fun m => c l (k+m)) = 0 :: List.ofFn fun m : Fin 5 => c l (k+m.succ) := by
    rw [List.ofFn_succ,add_zero,z]
  refine List.mem_map.mpr ⟨_,List.mem_permutations'.mpr ?_,e.symm⟩
  have g' : Injective fun m : Fin 5 => c l (k+m.succ) := g.comp (Fin.succ_injective _)
  have l0 : l ≠ 0 := fun h => off l k (z.trans h.symm)
  refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_ofFn.mpr g') (by clear * -; revert l; decide) ?_
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨m,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
    have a := off l (k+m.succ)
    have b : c l (k+m.succ) ≠ 0 := fun h => by
      have := g (a₁ := m.succ) (a₂ := 0) (by change c l _ = c l _; rw [h,add_zero,z])
      exact Fin.succ_ne_zero _ this
    generalize c l (k+m.succ) = y at a b
    clear * - a b l0
    revert y l; decide
  · rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr g'),List.length_ofFn]
    clear * - l0
    revert l; decide

/-- The circuits can be read in directions that fit together. -/
theorem turn_together (s : Fin 7 → Fin 7 → Bool) (start : ∀ k : Fin 6, c 0 k = k.succ)
    (turn : ∀ i k, (s i (c i (k+1)) = true ∧ ∃ m, c (c i (k+1)) m = i ∧ c (c i (k+1)) (m+1) = c i k) ∨
      (s i (c i (k+1)) = false ∧ ∃ m, c (c i (k+1)) m = c i k ∧ c (c i (k+1)) (m+1) = i)) :
    ∃ ε : Fin 7 → Bool, ∀ i l, i ≠ l → s i l = (ε i == ε l) := by
  have w (i : Fin 7) : ∃ k, i = 0 ∧ k = 0 ∨ i ≠ 0 ∧ c i k = 0 := by
    by_cases h : i = 0
    · exact ⟨0,.inl ⟨h,rfl⟩⟩
    · obtain ⟨k,hk⟩ := around_all c inj off (Ne.symm h)
      exact ⟨k,.inr ⟨h,hk⟩⟩
  choose z hz using w
  let R (i : Fin 7) : List (Fin 7) := List.ofFn fun m => c i (z i + m)
  have go (i : Fin 7) (k : Fin 6) : nxt (R i) (c i k) = c i (k+1) := by
    have := nxt_next ((inj i).comp (add_right_injective (z i))) (k - z i)
    simp only [comp_apply] at this
    rwa [add_sub_cancel,show z i + (k - z i + 1) = k+1 by abel] at this
  have mem {i x : Fin 7} (h : x ∈ R i) : ∃ k, c i k = x := by
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp h
    exact ⟨_,hk⟩
  have mem' (i : Fin 7) (k : Fin 6) : c i k ∈ R i := List.mem_ofFn.mpr ⟨k - z i,by rw [add_sub_cancel]⟩
  have fit (i l : Fin 7) : fits i l (R i) (R l) = true := by
    refine List.all_eq_true.mpr fun j hj => ?_
    obtain ⟨k,rfl⟩ := mem hj
    rw [go]
    by_cases e : c i (k+1) = l
    · subst e
      rcases turn i k with ⟨_,m,h1,h2⟩ | ⟨_,m,h1,h2⟩
      · have := go (c i (k+1)) m
        rw [h1,h2] at this
        simp [this]
      · have := go (c i (k+1)) m
        rw [h1,h2] at this
        simp [this]
    · simp [e]
  have two (i l : Fin 7) : both i l (R i) (R l) = true := by rw [both,fit,fit]; rfl
  have r0 : R 0 = ring := by
    have : z 0 = 0 := by
      rcases hz 0 with h | h
      · exact h.2
      · exact (h.1 rfl).elim
    change (List.ofFn fun m => c 0 (z 0 + m)) = _
    simp only [this,zero_add,start]
    decide
  have ch (i : Fin 7) (h : i ≠ 0) : R i ∈ choices i := by
    refine List.mem_filter.mpr ⟨in_choices c inj off ((hz i).resolve_left fun k => h k.1).2,?_⟩
    have := two 0 i
    rwa [r0] at this
  have fin := search (R 1) (ch 1 (by decide)) (R 2) (ch 2 (by decide)) (two _ _) (R 3) (ch 3 (by decide)) (two _ _)
    (two _ _) (R 4) (ch 4 (by decide)) (two _ _) (two _ _) (two _ _) (R 5) (ch 5 (by decide)) (two _ _) (two _ _)
    (two _ _) (two _ _) (R 6) (ch 6 (by decide)) (two _ _) (two _ _) (two _ _) (two _ _) (two _ _)
  have all (i : Fin 7) : ![ring,R 1,R 2,R 3,R 4,R 5,R 6] i = R i := by
    fin_cases i
    · exact r0.symm
    all_goals rfl
  refine ⟨fun i => sense i (R i),fun i l n => ?_⟩
  have a := fin i l n
  rw [all,all] at a
  obtain ⟨k,rfl⟩ := around_all c inj off n.symm
  obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by abel⟩
  have b := List.all_eq_true.mp a (c i k) (mem' i k)
  rw [go] at b
  rcases turn i k with ⟨h,m,h1,h2⟩ | ⟨h,m,h1,h2⟩
  · have g := go (c i (k+1)) m
    rw [h1,h2] at g
    rw [h]
    simp [g] at b
    simp [b.1]
  · have g := go (c i (k+1)) m
    rw [h1,h2] at g
    rw [h]
    simp [g] at b
    simp [b.2]
end

end Kinsey.TopologyOfSurfaces.Chapter05.Seven
