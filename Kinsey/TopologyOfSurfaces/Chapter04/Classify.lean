import Kinsey.TopologyOfSurfaces.Chapter04.WordModels
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words

set_option linter.unusedSimpArgs false

/-- How many sides of a polygon carry a given name. -/
def tally (a : ℕ) (w : Word) : ℕ := (w.map Mark.label).count a

lemma tally_append (a : ℕ) (v w : Word) : tally a (v ++ w) = tally a v + tally a w := by
  simp [tally]
lemma tally_cons (a c : ℕ) (b : Bool) (w : Word) :
    tally a (Mark.mk c b :: w) = tally a w + if c = a then 1 else 0 := by
  simp [tally,List.count_cons]
lemma tally_nil (a : ℕ) : tally a [] = 0 := rfl
lemma tally_back (a : ℕ) (w : Word) : tally a (back w) = tally a w := by
  have : Mark.label ∘ Mark.turn = Mark.label := rfl
  simp [tally,back,this]
lemma free_tally {a : ℕ} {w : Word} : Free a w ↔ tally a w = 0 := by
  simp [tally,Free,List.count_eq_zero]
lemma tally_split {a : ℕ} {w : Word} (h : 0 < tally a w) :
    ∃ A s B, w = A ++ [Mark.mk a s] ++ B := by
  obtain ⟨⟨c,s⟩,hm,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hm
  exact ⟨A,s,B,by simp⟩

/-- Every name occurs on exactly two sides, or on none. -/
def Paired (w : Word) : Prop := ∀ a, tally a w = 0 ∨ tally a w = 2

/-- Signed count of the sides carrying a given name. -/
def tilt (a : ℕ) : Word → ℤ
  | [] => 0
  | m :: w => (if m.label = a then (if m.along then 1 else -1) else 0) + tilt a w

lemma tilt_nil (a : ℕ) : tilt a [] = 0 := rfl
lemma tilt_cons (a c : ℕ) (b : Bool) (w : Word) : tilt a (Mark.mk c b :: w) =
    (if c = a then (if b then 1 else -1) else 0) + tilt a w := rfl
lemma tilt_append (a : ℕ) (v w : Word) : tilt a (v ++ w) = tilt a v + tilt a w := by
  induction v with
  | nil => simp [tilt]
  | cons m v ih => rw [List.cons_append,tilt,tilt,ih,add_assoc]
lemma tilt_free {a : ℕ} {w : Word} (h : Free a w) : tilt a w = 0 := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    rw [tilt,if_neg (h m (by simp)),ih fun x hx => h x (List.mem_cons_of_mem _ hx),add_zero]

/-- No pair is twisted: every name is read equally often in the two directions. -/
def Level (w : Word) : Prop := ∀ a, tilt a w = 0

lemma cyc (A B : Word) : Same [A ++ B] [B ++ A] := roll A B []

lemma twin_past {a : ℕ} {X Q : Word} (hX : Free a X) (hQ : Free a Q) :
    Same [X ++ Q ++ [Mark.mk a true,Mark.mk a true]] [X ++ [Mark.mk a true,Mark.mk a true] ++ Q] := by
  have bX := hX.back
  have bQ := hQ.back
  have k1 := gather (a := a) (U := []) (P := X ++ Q) (R := []) free_nil
    (free_append.mpr ⟨hX,hQ⟩) (by simp)
  have k2 := cross (a := a) (U := []) (V := []) (P := X) (Q := Q) (R := []) free_nil free_nil
    hX hQ (by simp)
  have k3 := gather (a := a) (U := X) (P := back Q) (R := []) hX bQ (by simp)
  have k4 := overturn (back X ++ back Q ++ [Mark.mk a true,Mark.mk a true]) []
  have k5 := cyc ([Mark.mk a false,Mark.mk a false] ++ Q) X
  have k6 := flip_top (a := a) (R := []) (w := X ++ ([Mark.mk a false,Mark.mk a false] ++ Q))
    (v := X ++ ([Mark.mk a true,Mark.mk a true] ++ Q)) (by simp)
    (by simp only [List.map_append,flip_free hX,flip_free hQ]; simp [paint])
  simp only [back_append,back_back,back_cons,back_nil,Bool.not_true,Bool.not_false,
    List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
  exact k1.symm.trans (k2.trans (k3.trans (k4.trans (k5.trans k6))))

lemma handle_past {a b : ℕ} (ab : a ≠ b) {X Y : Word} (aX : Free a X) (bX : Free b X)
    (aY : Free a Y) (bY : Free b Y) :
    Same [X ++ Y ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false]]
      [Y ++ X ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false]] := by
  have k1 := assemble ab (U := X) (X := []) (Y := Y) (Z := []) (R := []) aX free_nil aY free_nil
    bX free_nil bY free_nil (by simp) (by simp)
  have k2 := cyc (X ++ [Mark.mk a true,Mark.mk b true]) (Y ++ [Mark.mk a false,Mark.mk b false])
  have k3 := flip_top (a := a) (R := [])
    (w := Y ++ [Mark.mk a false,Mark.mk b false] ++ (X ++ [Mark.mk a true,Mark.mk b true]))
    (v := Y ++ [Mark.mk a true,Mark.mk b false] ++ (X ++ [Mark.mk a false,Mark.mk b true])) (by simp)
    (by simp only [List.map_append,flip_free aX,flip_free aY]; simp [paint,ab.symm])
  have k4 := flip_top (a := b) (R := [])
    (w := Y ++ [Mark.mk a true,Mark.mk b false] ++ (X ++ [Mark.mk a false,Mark.mk b true]))
    (v := Y ++ [Mark.mk a true,Mark.mk b true] ++ (X ++ [Mark.mk a false,Mark.mk b false])) (by simp)
    (by simp only [List.map_append,flip_free bX,flip_free bY]; simp [paint,ab])
  have k5 := assemble ab (U := Y) (X := []) (Y := X) (Z := []) (R := []) aY free_nil aX free_nil
    bY free_nil bX free_nil (by simp) (by simp)
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
  exact k1.symm.trans (k2.trans (k3.trans (k4.trans k5)))

lemma other {r s : Bool} (h : ¬ r = s) : r = !s := by
  cases r <;> cases s <;> first | rfl | exact absurd rfl h

/-- The repeated pair in any word: a twist, a fold, or two crossing opposing pairs. -/
lemma shapes {U : Word} (hp : Paired U) (hU : U ≠ []) :
    (∃ P a s Q T, U = P ++ [Mark.mk a s] ++ Q ++ [Mark.mk a s] ++ T) ∨
    (∃ P a s T, U = P ++ [Mark.mk a s,Mark.mk a !s] ++ T) ∨
    ∃ P a s X b r Y Z T, U = P ++ [Mark.mk a s] ++ X ++ [Mark.mk b r] ++ Y ++ [Mark.mk a !s] ++ Z ++
      [Mark.mk b !r] ++ T := by
  have key (n : ℕ) : ∀ P a s Q s' T, Q.length ≤ n →
      U = P ++ [Mark.mk a s] ++ Q ++ [Mark.mk a s'] ++ T →
      (∃ P a s Q T, U = P ++ [Mark.mk a s] ++ Q ++ [Mark.mk a s] ++ T) ∨
      (∃ P a s T, U = P ++ [Mark.mk a s,Mark.mk a !s] ++ T) ∨
      ∃ P a s X b r Y Z T, U = P ++ [Mark.mk a s] ++ X ++ [Mark.mk b r] ++ Y ++ [Mark.mk a !s] ++ Z ++
        [Mark.mk b !r] ++ T := by
    induction n with
    | zero =>
      intro P a s Q s' T hQ h
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hQ)
      by_cases ss : s' = s
      · subst ss; exact .inl ⟨_,_,_,_,_,h⟩
      · obtain rfl : s' = !s := other ss
        exact .inr (.inl ⟨P,a,s,T,by rw [h]; simp only [List.append_assoc,List.cons_append,List.nil_append,Bool.not_not]⟩)
    | succ n ih =>
      intro P a s Q s' T hQ h
      by_cases ss : s' = s
      · subst ss; exact .inl ⟨_,_,_,_,_,h⟩
      obtain rfl : s' = !s := other ss
      rcases Q with _ | ⟨⟨b,r⟩,Q⟩
      · exact .inr (.inl ⟨P,a,s,T,by rw [h]; simp only [List.append_assoc,List.cons_append,List.nil_append,Bool.not_not]⟩)
      have c := hp b
      have d := hp a
      rw [h] at c d
      simp only [tally_append,tally_cons,tally_nil,if_true] at c d
      have ab : a ≠ b := by rintro rfl; simp at d; omega
      simp only [if_neg ab] at c
      have c' : 0 < tally b P ∨ 0 < tally b Q ∨ 0 < tally b T := by omega
      rcases c' with c | c | c <;> obtain ⟨A,r',B,rfl⟩ := tally_split c
      · by_cases rr : r' = r
        · subst rr
          exact .inl ⟨A,b,r',B ++ [Mark.mk a s],Q ++ [Mark.mk a !s] ++ T,by rw [h]; simp only [List.append_assoc,List.cons_append,List.nil_append,Bool.not_not]⟩
        · obtain rfl : r = !r' := other (Ne.symm rr)
          exact .inr (.inr ⟨A,b,r',B,a,s,[],Q,T,by rw [h]; simp only [List.append_assoc,List.cons_append,List.nil_append,Bool.not_not]⟩)
      · exact ih (P ++ [Mark.mk a s]) b r A r' (B ++ [Mark.mk a !s] ++ T)
          (by simp at hQ; omega) (by rw [h]; simp only [List.append_assoc,List.cons_append,List.nil_append])
      · by_cases rr : r' = r
        · subst rr
          exact .inl ⟨P ++ [Mark.mk a s],b,r',Q ++ [Mark.mk a !s] ++ A,B,by rw [h]; simp only [List.append_assoc,List.cons_append,List.nil_append,Bool.not_not]⟩
        · obtain rfl : r' = !r := other rr
          exact .inr (.inr ⟨P,a,s,[],b,r,Q,A,B,by rw [h]; simp only [List.append_assoc,List.cons_append,List.nil_append,Bool.not_not]⟩)
  obtain ⟨⟨a,s⟩,V,rfl⟩ := List.exists_cons_of_ne_nil hU
  have c := hp a
  rw [tally_cons,if_pos rfl] at c
  obtain ⟨A,r,B,rfl⟩ := tally_split (a := a) (w := V) (by omega)
  exact key _ [] a s A r B le_rfl (by simp)

/-- A list of doubled letters. -/
def twins (l : List ℕ) : Word := l.flatMap fun a => [Mark.mk a true,Mark.mk a true]
/-- A list of handle blocks. -/
def grips (l : List (ℕ × ℕ)) : Word :=
  l.flatMap fun p => [Mark.mk p.1 true,Mark.mk p.2 true,Mark.mk p.1 false,Mark.mk p.2 false]

lemma twins_cons (a l) : twins (a :: l) = Mark.mk a true :: Mark.mk a true :: twins l := rfl
lemma grips_cons (p l) : grips (p :: l) = Mark.mk p.1 true :: Mark.mk p.2 true ::
    Mark.mk p.1 false :: Mark.mk p.2 false :: grips l := rfl
lemma grips_append (k l) : grips (k ++ l) = grips k ++ grips l := by simp [grips]

lemma twist_step {P Q T S V : Word} {a : ℕ} {s : Bool} (aP : Free a P) (aQ : Free a Q)
    (aT : Free a T) (aS : Free a S) (aV : Free a V) :
    Same [P ++ [Mark.mk a s] ++ Q ++ [Mark.mk a s] ++ T ++ S ++ V]
      [P ++ back Q ++ T ++ S ++ [Mark.mk a true,Mark.mk a true] ++ V] := by
  have bQ := aQ.back
  have k0 := flip_top (a := a) (R := []) (w := P ++ [Mark.mk a false] ++ Q ++ [Mark.mk a false] ++ T ++ S ++ V)
    (v := P ++ [Mark.mk a true] ++ Q ++ [Mark.mk a true] ++ T ++ S ++ V) (by simp)
    (by simp only [List.map_append,flip_free aP,flip_free aQ,flip_free aT,flip_free aS,flip_free aV]
        simp [paint])
  have k1 := cyc (P ++ [Mark.mk a true] ++ Q ++ [Mark.mk a true]) (T ++ S ++ V)
  have k2 := gather (a := a) (U := T ++ S ++ V ++ P) (P := Q) (R := [])
    (by simp [free_append, *]) aQ (by simp)
  have k3 := overturn (back (T ++ S ++ V ++ P) ++ Q ++ [Mark.mk a true,Mark.mk a true]) []
  have k4 := flip_top (a := a) (R := [])
    (w := [Mark.mk a false,Mark.mk a false] ++ back Q ++ T ++ S ++ V ++ P)
    (v := [Mark.mk a true,Mark.mk a true] ++ back Q ++ T ++ S ++ V ++ P) (by simp)
    (by simp only [List.map_append,flip_free aP,flip_free bQ,flip_free aT,flip_free aS,flip_free aV]
        simp [paint])
  have k5 := cyc ([Mark.mk a true,Mark.mk a true] ++ back Q ++ T ++ S) (V ++ P)
  have k6 := (twin_past (a := a) (X := V ++ P) (Q := back Q ++ T ++ S)
    (by simp [free_append, *]) (by simp [free_append, *])).symm
  have k7 := cyc V (P ++ back Q ++ T ++ S ++ [Mark.mk a true,Mark.mk a true])
  have k : Same [P ++ [Mark.mk a true] ++ Q ++ [Mark.mk a true] ++ T ++ S ++ V]
      [P ++ back Q ++ T ++ S ++ [Mark.mk a true,Mark.mk a true] ++ V] := by
    simp only [back_append,back_back,back_cons,back_nil,Bool.not_true,Bool.not_false,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
    exact k1.trans (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans k7)))))
  cases s
  · exact k0.trans k
  · exact k

lemma handle_step' {P X Y Z T S : Word} {a b : ℕ} (ab : a ≠ b) {s r : Bool} (aP : Free a P)
    (aX : Free a X) (aY : Free a Y) (aZ : Free a Z) (aT : Free a T) (aS : Free a S)
    (bP : Free b P) (bX : Free b X) (bY : Free b Y) (bZ : Free b Z) (bT : Free b T)
    (bS : Free b S) :
    Same [P ++ [Mark.mk a s] ++ X ++ [Mark.mk b r] ++ Y ++ [Mark.mk a !s] ++ Z ++ [Mark.mk b !r] ++ T ++ S]
      [P ++ Z ++ Y ++ X ++ T ++
        [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false] ++ S] := by
  have j1 (r : Bool) := flip_top (a := a) (R := [])
    (w := P ++ [Mark.mk a false] ++ X ++ [Mark.mk b r] ++ Y ++ [Mark.mk a true] ++ Z ++ [Mark.mk b !r] ++ T ++ S)
    (v := P ++ [Mark.mk a true] ++ X ++ [Mark.mk b r] ++ Y ++ [Mark.mk a false] ++ Z ++ [Mark.mk b !r] ++ T ++ S)
    (by simp) (by
      simp only [List.map_append,flip_free aP,flip_free aX,flip_free aY,flip_free aZ,flip_free aT,
        flip_free aS]
      simp [paint,ab.symm])
  have j2 := flip_top (a := b) (R := [])
    (w := P ++ [Mark.mk a true] ++ X ++ [Mark.mk b false] ++ Y ++ [Mark.mk a false] ++ Z ++ [Mark.mk b true] ++ T ++ S)
    (v := P ++ [Mark.mk a true] ++ X ++ [Mark.mk b true] ++ Y ++ [Mark.mk a false] ++ Z ++ [Mark.mk b false] ++ T ++ S)
    (by simp) (by
      simp only [List.map_append,flip_free bP,flip_free bX,flip_free bY,flip_free bZ,flip_free bT,
        flip_free bS]
      simp [paint,ab])
  have k1 := cyc (P ++ [Mark.mk a true] ++ X ++ [Mark.mk b true] ++ Y ++ [Mark.mk a false] ++ Z ++
    [Mark.mk b false]) (T ++ S)
  have k2 := assemble ab (U := T ++ S ++ P) (X := X) (Y := Y) (Z := Z) (R := [])
    (by simp [free_append, *]) aX aY aZ (by simp [free_append, *]) bX bY bZ (by simp) (by simp)
  have k3 := handle_past ab (X := T) (Y := S ++ P ++ Z ++ Y ++ X) aT bT
    (by simp [free_append, *]) (by simp [free_append, *])
  have k4 := cyc S (P ++ Z ++ Y ++ X ++ T ++
    [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false])
  have k : Same [P ++ [Mark.mk a true] ++ X ++ [Mark.mk b true] ++ Y ++ [Mark.mk a false] ++ Z ++
      [Mark.mk b false] ++ T ++ S] [P ++ Z ++ Y ++ X ++ T ++
        [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false] ++ S] := by
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at *
    exact k1.trans (k2.trans (k3.trans k4))
  cases s <;> cases r
  · exact (j1 false).trans (j2.trans k)
  · exact (j1 true).trans k
  · exact j2.trans k
  · exact k

/-- Sorting a paired word into handle blocks followed by doubled letters. -/
lemma sorted (n : ℕ) : ∀ (U : Word) (h : List (ℕ × ℕ)) (t : List ℕ), U.length ≤ n →
    Paired U → Paired (U ++ grips h ++ twins t) → U ++ grips h ++ twins t ≠ [] →
    ((t = [] ∧ Level U) ∧ ∃ a, Same [U ++ grips h ++ twins t] [[Mark.mk a true,Mark.mk a false]]) ∨
    ∃ h' t', Paired (grips h' ++ twins t') ∧ grips h' ++ twins t' ≠ [] ∧
      (t' = [] ↔ t = [] ∧ Level U) ∧ Same [U ++ grips h ++ twins t] [grips h' ++ twins t'] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U h t hn hU hp ne
  by_cases e : U = []
  · subst e; 
    exact .inr ⟨h,t,by simpa using hp,by simpa using ne,
      ⟨fun z => ⟨z,fun _ => rfl⟩,fun z => z.1⟩,.refl _⟩
  set H := grips h with hH
  set K := twins t with hK
  rcases shapes hU e with ⟨P,a,s,Q,T,rfl⟩ | ⟨P,a,s,T,rfl⟩ | ⟨P,a,s,X,b,r,Y,Z,T,rfl⟩
  · have c := hp a
    simp only [tally_append,tally_cons,tally_nil,if_true] at c
    have m := twist_step (s := s) (a := a) (P := P) (Q := Q) (T := T) (S := H) (V := K)
      (free_tally.mpr (by omega)) (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
    have g : P ++ back Q ++ T ++ H ++ [Mark.mk a true,Mark.mk a true] ++ K =
        (P ++ back Q ++ T) ++ grips h ++ twins (a :: t) := by simp [twins_cons,hH,hK]
    rw [g] at m
    have l : (P ++ back Q ++ T).length < n := by simp [back_length] at hn ⊢; omega
    rcases ih _ l (P ++ back Q ++ T) h (a :: t) le_rfl (by
        intro d
        have := hU d
        have := c
        by_cases da : a = d
        · subst da
          simp only [tally_append,tally_cons,tally_nil,tally_back,if_true] at *
          omega
        · simp only [tally_append,tally_cons,tally_nil,tally_back,if_neg da] at *
          omega) (by
        intro d
        have := hp d
        simp only [← hH,← hK,tally_append,tally_cons,tally_nil,tally_back,twins_cons] at *
        split_ifs at * <;> omega) (by simp [twins_cons]) with ⟨z0,a,q⟩ | ⟨h',t',q1,q2,q0,q3⟩
    · exact absurd z0.1 (by simp)
    · refine .inr ⟨h',t',q1,q2,⟨fun z => absurd (q0.mp z).1 (by simp),fun z => ?_⟩,m.trans q3⟩
      have := z.2 a
      simp only [tilt_append,tilt_cons,tilt_nil,if_true,
        tilt_free (free_tally.mpr (show tally a P = 0 by omega)),
        tilt_free (free_tally.mpr (show tally a Q = 0 by omega)),
        tilt_free (free_tally.mpr (show tally a T = 0 by omega))] at this
      cases s <;> simp at this
  · have c := hp a
    simp only [tally_append,tally_cons,tally_nil,if_true] at c
    have aA : Free a (T ++ H ++ K ++ P) := by
      simp only [free_tally,tally_append]; omega
    have k1 := cyc (P ++ [Mark.mk a s,Mark.mk a !s]) (T ++ H ++ K)
    have k2 := flip_top (a := a) (R := [])
      (w := T ++ H ++ K ++ P ++ [Mark.mk a false,Mark.mk a true])
      (v := T ++ H ++ K ++ P ++ [Mark.mk a true,Mark.mk a false]) (by simp)
      (by rw [List.map_append,flip_free aA]; simp [paint])
    have k3 : Same [P ++ [Mark.mk a s,Mark.mk a !s] ++ T ++ H ++ K]
        [T ++ H ++ K ++ P ++ [Mark.mk a true,Mark.mk a false]] := by
      cases s <;> simp only [List.append_assoc,Bool.not_true,Bool.not_false] at *
      · exact k1.trans k2
      · exact k1
    have lv : Level (P ++ T) ↔ Level (P ++ [Mark.mk a s,Mark.mk a !s] ++ T) := by
      refine forall_congr' fun d => ?_
      simp only [tilt_append,tilt_cons,tilt_nil]
      by_cases da : a = d <;> cases s <;> simp [da]
    by_cases z : T ++ H ++ K ++ P = []
    · rw [z] at k3
      have z' : P ++ T = [] := by simp at z; simp [z.1,z.2.2.2]
      have t0 : t = [] := by
        rcases t with _ | ⟨c,t⟩
        · rfl
        · simp [hK,twins_cons] at z
      exact .inl ⟨⟨t0,lv.mp (by rw [z']; exact fun _ => rfl)⟩,a,k3⟩
    have k4 := zip z aA (R := []) (by simp)
    have k5 := cyc (T ++ H ++ K) P
    have m : Same [P ++ [Mark.mk a s,Mark.mk a !s] ++ T ++ H ++ K] [P ++ T ++ grips h ++ twins t] := by
      have := k3.trans (k4.trans k5)
      simpa only [List.append_assoc] using this
    have l : (P ++ T).length < n := by simp at hn ⊢; omega
    rcases ih _ l (P ++ T) h t le_rfl (by
        intro d
        have := hU d
        simp only [tally_append,tally_cons,tally_nil] at *
        by_cases da : a = d
        · subst da; simp only [if_true] at *; omega
        · simp only [if_neg da] at *; omega) (by
        intro d
        have := hp d
        simp only [← hH,← hK,tally_append,tally_cons,tally_nil] at *
        by_cases da : a = d
        · subst da; simp only [if_true] at *; omega
        · simp only [if_neg da] at *; omega)
        (by intro q; apply z; simp at q; simp [q.1,q.2.1,hH,hK,q.2.2]) with ⟨z0,a,q⟩ | ⟨h',t',q1,q2,q0,q3⟩
    · exact .inl ⟨⟨z0.1,lv.mp z0.2⟩,a,m.trans q⟩
    · exact .inr ⟨h',t',q1,q2,q0.trans (and_congr_right fun _ => lv),m.trans q3⟩
  · have c := hp a
    have d := hp b
    have ab : a ≠ b := by
      rintro rfl
      simp only [tally_append,tally_cons,tally_nil,if_true] at c
      omega
    simp only [tally_append,tally_cons,tally_nil,if_true,if_neg ab,if_neg ab.symm] at c d
    have m := handle_step' (s := s) (r := r) ab (P := P) (X := X) (Y := Y) (Z := Z) (T := T)
      (S := H ++ K)
      (free_tally.mpr (by omega)) (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by rw [tally_append]; omega))
      (free_tally.mpr (by omega)) (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by rw [tally_append]; omega))
    have g : P ++ Z ++ Y ++ X ++ T ++
        [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false] ++ (H ++ K) =
        (P ++ Z ++ Y ++ X ++ T) ++ grips ((a,b) :: h) ++ twins t := by simp [grips_cons,hH,hK]
    rw [g,← List.append_assoc] at m
    have lv : Level (P ++ Z ++ Y ++ X ++ T) ↔ Level (P ++ [Mark.mk a s] ++ X ++ [Mark.mk b r] ++ Y ++
        [Mark.mk a !s] ++ Z ++ [Mark.mk b !r] ++ T) := by
      refine forall_congr' fun d => ?_
      simp only [tilt_append,tilt_cons,tilt_nil]
      have e : tilt d (P ++ Z ++ Y ++ X ++ T) = tilt d P + tilt d X + tilt d Y + tilt d Z + tilt d T := by
        simp only [tilt_append]; ring
      have f : ∀ c : ℕ, ∀ q : Bool, (if c = d then (if q then (1:ℤ) else -1) else 0) +
          (if c = d then (if (!q) then (1:ℤ) else -1) else 0) = 0 := by
        intro c q; split_ifs <;> cases q <;> simp at *
      have fa := f a s
      have fb := f b r
      constructor <;> intro h <;> linarith
    have l : (P ++ Z ++ Y ++ X ++ T).length < n := by simp at hn ⊢; omega
    rcases ih _ l (P ++ Z ++ Y ++ X ++ T) ((a,b) :: h) t le_rfl (by
        intro e
        have := hU e
        simp only [tally_append,tally_cons,tally_nil] at *
        by_cases ea : a = e
        · subst ea; simp only [if_true,if_neg ab.symm] at *; omega
        · by_cases eb : b = e
          · subst eb; simp only [if_true,if_neg ab] at *; omega
          · simp only [if_neg ea,if_neg eb] at *; omega) (by
        intro e
        have := hp e
        simp only [← hH,← hK,tally_append,tally_cons,tally_nil,grips_cons] at *
        split_ifs at * <;> omega) (by simp [grips_cons]) with ⟨z0,a,q⟩ | ⟨h',t',q1,q2,q0,q3⟩
    · exact .inl ⟨⟨z0.1,lv.mp z0.2⟩,a,m.trans q⟩
    · exact .inr ⟨h',t',q1,q2,q0.trans (and_congr_right fun _ => lv),m.trans q3⟩

/-- One doubled letter converts all handle blocks to doubled letters. -/
lemma convert (h : List (ℕ × ℕ)) : ∀ t : List ℕ, t ≠ [] → Paired (grips h ++ twins t) →
    ∃ t', t'.length = 2*h.length + t.length ∧ Paired (twins t') ∧
      Same [grips h ++ twins t] [twins t'] := by
  induction h using List.reverseRecOn with
  | nil => intro t _ hp; exact ⟨t,by simp,by simpa [grips] using hp,.refl _⟩
  | append_singleton h p ih =>
    obtain ⟨a,b⟩ := p
    intro t ht hp
    obtain ⟨c,t,rfl⟩ := List.exists_cons_of_ne_nil ht
    have ca := hp a
    have cb := hp b
    have cc := hp c
    simp only [grips_append,grips_cons,twins_cons,tally_append,tally_cons,if_true] at ca cb cc
    have ab : a ≠ b := by rintro rfl; simp only [if_true] at ca; omega
    have ac : a ≠ c := by rintro rfl; simp only [if_true] at ca; omega
    have bc : b ≠ c := by rintro rfl; simp only [if_true] at cb; omega
    simp only [if_neg ab,if_neg ab.symm,if_neg ac,if_neg ac.symm,if_neg bc,if_neg bc.symm] at ca cb cc
    have k1 := cyc (grips (h ++ [(a,b)]) ++ [Mark.mk c true,Mark.mk c true]) (twins t)
    have k2 := trade ab ac bc (U := twins t ++ grips h) (R := [])
      (by simp only [free_tally,tally_append]; omega) (by simp only [free_tally,tally_append]; omega)
      (by simp only [free_tally,tally_append]; omega) (by simp) (by simp) (by simp)
    have k3 := cyc (twins t) (grips h ++ [Mark.mk b true,Mark.mk b true,Mark.mk a true,Mark.mk a true,
      Mark.mk c true,Mark.mk c true])
    have m : Same [grips (h ++ [(a,b)]) ++ twins (c :: t)] [grips h ++ twins (b :: a :: c :: t)] := by
      simp only [grips_append,grips_cons,twins_cons,List.append_assoc,List.cons_append,
        List.nil_append,List.append_nil,show grips [] = [] from rfl] at *
      exact k1.trans (k2.trans k3)
    obtain ⟨t',l,q1,q2⟩ := ih (b :: a :: c :: t) (by simp) (by
      intro e
      have := hp e
      simp only [grips_append,grips_cons,twins_cons,tally_append,tally_cons,
        show grips [] = [] from rfl,tally_nil] at *
      split_ifs at * <;> omega)
    exact ⟨t',by simp at l ⊢; omega,q1,m.trans q2⟩

/-- Any injective list of names can be renamed to an initial segment. -/
lemma renumber {l : List ℕ} (hl : l.Nodup) :
    ∃ σ : Equiv.Perm ℕ, l.map σ = List.range l.length := by
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair l.get (Fin.val : Fin l.length → ℕ)
    hl.injective_get Fin.val_injective
  refine ⟨σ,List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
  simpa using h ⟨i,by simpa using h1⟩

lemma twins_nodup {t : List ℕ} (h : Paired (twins t)) : t.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro a
  have e : tally a (twins t) = 2 * t.count a := by
    clear h
    induction t with
    | nil => rfl
    | cons b t ih =>
      rw [twins_cons,tally_cons,tally_cons,ih,List.count_cons]
      simp only [beq_iff_eq]
      split_ifs <;> omega
  have := h a
  omega

lemma grips_nodup {h : List (ℕ × ℕ)} (hp : Paired (grips h)) :
    (h.flatMap fun p => [p.1,p.2]).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro a
  have e : tally a (grips h) = 2 * (h.flatMap fun p => [p.1,p.2]).count a := by
    clear hp
    induction h with
    | nil => rfl
    | cons b t ih =>
      rw [grips_cons,tally_cons,tally_cons,tally_cons,tally_cons,ih,List.flatMap_cons,
        List.count_append,List.count_cons,List.count_cons]
      simp only [beq_iff_eq,List.count_nil]
      split_ifs <;> omega
  have := hp a
  omega

lemma twins_same {t : List ℕ} (h : Paired (twins t)) : Same [twins t] [CrosscapWord t.length] := by
  obtain ⟨σ,hσ⟩ := renumber (twins_nodup h)
  have := recolor σ (fun _ => true) [twins t]
  have e : (twins t).map (paint σ fun _ => true) = CrosscapWord t.length := by
    rw [CrosscapWord,figure_4_31,← hσ,List.flatMap_map,twins,List.map_flatMap]
    rfl
  rwa [List.map_cons,e] at this

lemma grips_same {h : List (ℕ × ℕ)} (hp : Paired (grips h)) :
    Same [grips h] [HandleWord h.length] := by
  obtain ⟨σ,hσ⟩ := renumber (grips_nodup hp)
  have := recolor σ (fun _ => true) [grips h]
  have e : (grips h).map (paint σ fun _ => true) = HandleWord h.length := by
    clear this hp
    have len : ∀ h : List (ℕ × ℕ), (h.flatMap fun p => [p.1,p.2]).length = 2*h.length := by
      intro h
      induction h with
      | nil => rfl
      | cons p h ih => rw [List.flatMap_cons,List.length_append,ih]; simp; omega
    rw [len] at hσ
    induction h using List.reverseRecOn with
    | nil => rfl
    | append_singleton h p ih =>
      have l : (h ++ [p]).length = h.length+1 := by simp
      rw [l,show 2*(h.length+1) = 2*h.length+1+1 by omega,List.range_succ,List.range_succ,
        List.flatMap_append,List.map_append,List.append_assoc] at hσ
      obtain ⟨h1,h2⟩ := List.append_inj hσ (by simp [len])
      have h3 : σ p.1 = 2*h.length ∧ σ p.2 = 2*h.length+1 := by simpa using h2
      rw [grips_append,List.map_append,ih h1,l,handle_step]
      simp [grips,handle,paint,h3.1,h3.2]
  rwa [List.map_cons,e] at this

/-- Every polygon whose sides are identified in pairs is a sphere or a handle polygon when no
pair is twisted, and a doubled-letter polygon otherwise. -/
theorem word_types {w : Word} (hp : Paired w) (ne : w ≠ []) :
    (Level w ∧ ((∃ a, Same [w] [[Mark.mk a true,Mark.mk a false]]) ∨
      ∃ n, Same [w] [HandleWord (n+1)])) ∨
    (¬ Level w ∧ ∃ n, Same [w] [CrosscapWord (n+1)]) := by
  have e : w ++ grips [] ++ twins [] = w := by simp [grips,twins]
  rcases sorted _ w [] [] le_rfl hp (by rwa [e]) (by rwa [e]) with ⟨z,a,q⟩ | ⟨h,t,q1,q2,q0,q3⟩
  · rw [e] at q; exact .inl ⟨z.2,.inl ⟨a,q⟩⟩
  rw [e] at q3
  rcases t with _ | ⟨c,t⟩
  · have z : grips h ++ twins [] = grips h := by simp [twins]
    rw [z] at q1 q2 q3
    obtain ⟨p,h,rfl⟩ := List.exists_cons_of_ne_nil (show h ≠ [] by rintro rfl; exact q2 rfl)
    exact .inl ⟨(q0.mp rfl).2,.inr ⟨h.length,q3.trans (grips_same q1)⟩⟩
  · obtain ⟨t',l,r1,r2⟩ := convert h (c :: t) (by simp) q1
    refine .inr ⟨fun z => absurd (q0.mpr ⟨rfl,z⟩) (by simp),2*h.length+t.length,q3.trans (r2.trans ?_)⟩
    have := twins_same r1
    rwa [l] at this

end Kinsey.TopologyOfSurfaces.Chapter04.Words
