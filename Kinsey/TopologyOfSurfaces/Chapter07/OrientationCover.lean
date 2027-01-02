import Kinsey.TopologyOfSurfaces.Chapter07.LiftedMesh

/-! The orientable two-fold cover of a closed nonorientable surface. Two copies of the standard
polygon of the surface are glued so that the two sides of each doubled letter lead to different
copies. Exchanging the copies moves every point. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07.Orienting
open Set Topology Function Metric Chapter03 Chapter04 Chapter05 Chapter04.Words
open Chapter07 hiding side
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

def front : ℕ → Word
  | 0 => []
  | n+1 => front n ++ [Mark.mk (2*n) true,Mark.mk (2*n+1) true]
def rear : ℕ → Word
  | 0 => []
  | n+1 => rear n ++ [Mark.mk (2*n+1) true,Mark.mk (2*n) true]

/-- The other side carrying the same letter. -/
def partner (i : ℕ) : ℕ := if i % 2 = 0 then i+1 else i-1

lemma partner_twice (i : ℕ) : partner (partner i) = i := by unfold partner; split_ifs <;> omega
lemma partner_half (i : ℕ) : partner i / 2 = i/2 := by unfold partner; split_ifs <;> omega
lemma partner_lt {i n : ℕ} (h : i < 2*n) : partner i < 2*n := by unfold partner; split_ifs <;> omega
lemma half_eq {i k : ℕ} (h : i/2 = k/2) : k = i ∨ k = partner i := by unfold partner; split_ifs <;> omega

lemma front_length (n : ℕ) : (front n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [front,ih]; omega
lemma rear_length (n : ℕ) : (rear n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rear,ih]; omega

lemma last_two {A : Word} {n i : ℕ} (h : A.length = 2*n) (a b : Mark) :
    (A ++ [a,b])[i]? = if i < 2*n then A[i]? else if i = 2*n then some a
      else if i = 2*n+1 then some b else none := by
  split_ifs with h1 h2 h3
  · exact List.getElem?_append_left (by omega)
  · rw [List.getElem?_append_right (by omega),h2,h]; simp
  · rw [List.getElem?_append_right (by omega),h3,h]; simp
  · exact List.getElem?_eq_none (by simp; omega)

lemma front_get (n i c : ℕ) (b : Bool) : (front n)[i]? = some ⟨c,b⟩ ↔ i < 2*n ∧ c = i ∧ b = true := by
  induction n with
  | zero => simp [front]
  | succ n ih =>
    rw [front,last_two (front_length n)]
    split_ifs with h1 h2 h3
    · rw [ih]; constructor <;> rintro ⟨h,rfl,rfl⟩ <;> exact ⟨by omega,rfl,rfl⟩
    · simp only [Option.some.injEq,Mark.mk.injEq]; constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨by omega,h2.symm,rfl⟩
      · rintro ⟨_,rfl,rfl⟩; exact ⟨h2.symm,rfl⟩
    · simp only [Option.some.injEq,Mark.mk.injEq]; constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨by omega,h3.symm,rfl⟩
      · rintro ⟨_,rfl,rfl⟩; exact ⟨h3.symm,rfl⟩
    · simp; omega

lemma rear_get (n i c : ℕ) (b : Bool) :
    (rear n)[i]? = some ⟨c,b⟩ ↔ i < 2*n ∧ c = partner i ∧ b = true := by
  induction n with
  | zero => simp [rear]
  | succ n ih =>
    rw [rear,last_two (rear_length n)]
    split_ifs with h1 h2 h3
    · rw [ih]; constructor <;> rintro ⟨h,rfl,rfl⟩ <;> exact ⟨by omega,rfl,rfl⟩
    · have e : partner i = 2*n+1 := by unfold partner; split_ifs <;> omega
      simp only [Option.some.injEq,Mark.mk.injEq,e]; constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨by omega,rfl,rfl⟩
      · rintro ⟨_,rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · have e : partner i = 2*n := by unfold partner; split_ifs <;> omega
      simp only [Option.some.injEq,Mark.mk.injEq,e]; constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨by omega,rfl,rfl⟩
      · rintro ⟨_,rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · simp; omega

lemma crosscap_get (n i c : ℕ) (b : Bool) :
    (CrosscapWord n)[i]? = some ⟨c,b⟩ ↔ i < 2*n ∧ c = i/2 ∧ b = true := by
  induction n with
  | zero => simp [CrosscapWord,figure_4_31]
  | succ n ih =>
    rw [crosscap_step,last_two (crosscap_length n)]
    split_ifs with h1 h2 h3
    · rw [ih]; constructor <;> rintro ⟨h,rfl,rfl⟩ <;> exact ⟨by omega,rfl,rfl⟩
    · have e : i/2 = n := by omega
      simp only [Option.some.injEq,Mark.mk.injEq,e]; constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨by omega,rfl,rfl⟩
      · rintro ⟨_,rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · have e : i/2 = n := by omega
      simp only [Option.some.injEq,Mark.mk.injEq,e]; constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨by omega,rfl,rfl⟩
      · rintro ⟨_,rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · simp; omega

abbrev Above (n : ℕ) := Pasted [front n,rear n]
abbrev Below (n : ℕ) := Pasted [CrosscapWord n]

/-- The letter at side `i` of sheet `j`. -/
def letter (j : Fin 2) (i : ℕ) : ℕ := if j = 0 then i else partner i

lemma marks_above {n : ℕ} (j : Fin 2) (z : D) (c : ℕ) (t : I) :
    Marks ([front n,rear n].get j) z c t ↔ ∃ i < 2*n, c = letter j i ∧ z = Words.side (2*n) i t := by
  fin_cases j
  · change Marks (front n) z c t ↔ _
    simp only [Marks,front_get,front_length,letter]
    constructor
    · rintro ⟨i,b,⟨h,rfl,rfl⟩,e⟩; exact ⟨c,h,by simp,e⟩
    · rintro ⟨i,h,e,e'⟩; exact ⟨i,true,⟨h,by simpa using e,rfl⟩,e'⟩
  · change Marks (rear n) z c t ↔ _
    simp only [Marks,rear_get,rear_length,letter]
    constructor
    · rintro ⟨i,b,⟨h,rfl,rfl⟩,e⟩; exact ⟨i,h,by simp,e⟩
    · rintro ⟨i,h,e,e'⟩; exact ⟨i,true,⟨h,by simpa using e,rfl⟩,e'⟩

lemma marks_below {n : ℕ} (j : Fin 1) (z : D) (c : ℕ) (t : I) :
    Marks ([CrosscapWord n].get j) z c t ↔ ∃ i < 2*n, c = i/2 ∧ z = Words.side (2*n) i t := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change Marks (CrosscapWord n) z c t ↔ _
  simp only [Marks,crosscap_get,crosscap_length]
  constructor
  · rintro ⟨i,b,⟨h,rfl,rfl⟩,e⟩; exact ⟨i,h,rfl,e⟩
  · rintro ⟨i,h,e,e'⟩; exact ⟨i,true,⟨h,e,rfl⟩,e'⟩

lemma letter_half (j : Fin 2) (i : ℕ) : letter j i / 2 = i/2 := by
  unfold letter; split_ifs; · rfl
  · exact partner_half i

/-- Exchange of the two copies. -/
def other (j : Fin 2) : Fin 2 := 1-j
lemma other_twice (j : Fin 2) : other (other j) = j := by fin_cases j <;> rfl
lemma letter_other (j : Fin 2) (i : ℕ) : letter (other j) i = partner (letter j i) := by
  fin_cases j
  · rfl
  · exact (partner_twice i).symm

def fold (n : ℕ) : Above n → Below n := Quot.lift (fun x => Words.tile [CrosscapWord n] 0 x.2) (by
  rintro ⟨j,z⟩ ⟨j',z'⟩ ⟨c,t,h,h'⟩
  obtain ⟨i,hi,e,rfl⟩ := (marks_above j z c t).mp h
  obtain ⟨i',hi',e',rfl⟩ := (marks_above j' z' c t).mp h'
  exact Quot.sound ⟨c/2,t,(marks_below 0 _ _ _).mpr ⟨i,hi,by rw [e,letter_half],rfl⟩,
    (marks_below 0 _ _ _).mpr ⟨i',hi',by rw [e',letter_half],rfl⟩⟩)

lemma fold_cont (n : ℕ) : Continuous (fold n) :=
  continuous_quot_lift _ ((Words.tile [CrosscapWord n] 0).continuous.comp continuous_snd)

lemma fold_onto (n : ℕ) : Surjective (fold n) := by
  intro y
  obtain ⟨j,z,rfl⟩ := tile_cover _ y
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨Quot.mk _ ((0 : Fin 2),z),rfl⟩

def swap (n : ℕ) : Above n → Above n :=
  Quot.map (fun x => ((other x.1 : Fin 2),x.2)) (by
    rintro ⟨j,z⟩ ⟨j',z'⟩ ⟨c,t,h,h'⟩
    obtain ⟨i,hi,e,rfl⟩ := (marks_above j z c t).mp h
    obtain ⟨i',hi',e',rfl⟩ := (marks_above j' z' c t).mp h'
    exact ⟨partner c,t,(marks_above (other j) _ _ _).mpr ⟨i,hi,by rw [e,letter_other],rfl⟩,
      (marks_above (other j') _ _ _).mpr ⟨i',hi',by rw [e',letter_other],rfl⟩⟩)

lemma swap_cont (n : ℕ) : Continuous (swap n) :=
  continuous_quot_lift _ (continuous_quot_mk.comp
    (((continuous_of_discreteTopology (f := other)).comp continuous_fst).prodMk continuous_snd))

lemma fold_swap (n : ℕ) (x : Above n) : fold n (swap n x) = fold n x := by
  induction x using Quot.ind; rfl

/-- The pair of points over a point of the base. -/
def pair (n : ℕ) : Below n → Set (Above n) :=
  Quot.lift (fun x => {Quot.mk _ ((0 : Fin 2),x.2),Quot.mk _ ((1 : Fin 2),x.2)}) (by
    rintro ⟨j,z⟩ ⟨j',z'⟩ ⟨c,t,h,h'⟩
    obtain ⟨i,hi,e,rfl⟩ := (marks_below j z c t).mp h
    obtain ⟨i',hi',e',rfl⟩ := (marks_below j' z' c t).mp h'
    have glue (a b : Fin 2) (h : letter a i = letter b i') :
        (Quot.mk _ (a,Words.side (2*n) i t) : Above n) = Quot.mk _ (b,Words.side (2*n) i' t) :=
      Quot.sound ⟨letter a i,t,(marks_above a _ _ _).mpr ⟨i,hi,rfl,rfl⟩,
        (marks_above b _ _ _).mpr ⟨i',hi',h,rfl⟩⟩
    change ({_,_} : Set (Above n)) = {_,_}
    rcases half_eq (e.symm.trans e') with rfl | rfl
    · rfl
    · rw [glue 0 1 (by simp [letter,partner_twice]),glue 1 0 (by simp [letter]),Set.pair_comm])

lemma fold_fibers (n : ℕ) (x y : Above n) : fold n x = fold n y ↔ x = y ∨ x = swap n y := by
  constructor
  · intro h
    obtain ⟨⟨j,z⟩,rfl⟩ := Quot.exists_rep x
    obtain ⟨⟨j',z'⟩,rfl⟩ := Quot.exists_rep y
    have e : ({Quot.mk _ ((0 : Fin 2),z),Quot.mk _ ((1 : Fin 2),z)} : Set (Above n)) =
        {Quot.mk _ ((0 : Fin 2),z'),Quot.mk _ ((1 : Fin 2),z')} := congrArg (pair n) h
    have m : (Quot.mk _ (j,z) : Above n) ∈
        ({Quot.mk _ ((0 : Fin 2),z),Quot.mk _ ((1 : Fin 2),z)} : Set (Above n)) := by
      fin_cases j
      · exact .inl rfl
      · exact .inr rfl
    rw [e] at m
    fin_cases j'
    · exact m
    · have e1 : other (1 : Fin 2) = 0 := rfl
      have e2 : swap n (Quot.mk _ ((1 : Fin 2),z')) = Quot.mk _ ((0 : Fin 2),z') := by
        change Quot.mk _ ((other 1 : Fin 2),z') = _
        rw [e1]
      change _ = Quot.mk _ ((1 : Fin 2),z') ∨ _ = swap n (Quot.mk _ ((1 : Fin 2),z'))
      rw [e2]
      exact (Or.symm m : _ = _ ∨ _ = _)
  · rintro (rfl | rfl)
    · rfl
    · exact fold_swap n y

def sheetSign (j : Fin 2) : ℝ := if j = 0 then 1 else -1

lemma side_power {n : ℕ} (hn : 0 < n) (i : ℕ) (t : I) :
    (Words.side (2*n) i t).val^n = (-1)^i * (Circle.exp (Real.pi*t.val) : ℂ) := by
  have e : Circle.exp (2*Real.pi*((i+t.val)/(2*n : ℕ)))^n = Circle.exp (Real.pi*i) * Circle.exp (Real.pi*t.val) := by
    rw [← Circle.exp_nsmul,← Circle.exp_add]
    congr 1
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast; rw [nsmul_eq_mul]; field_simp
  have k : Circle.exp (Real.pi*i) = Circle.exp Real.pi^i := by
    rw [← Circle.exp_nsmul,nsmul_eq_mul,mul_comm]
  rw [k] at e
  have := congrArg (fun u : Circle => (u : ℂ)) e
  change ((Circle.exp (2*Real.pi*((i+t.val)/(2*n : ℕ))) : Circle) : ℂ)^n = _
  simpa [Circle.coe_exp,Complex.exp_pi_mul_I] using this

/-- A function that changes sign when the copies are exchanged and never vanishes. -/
def odd {n : ℕ} (hn : 0 < n) : Above n → ℂ × ℝ :=
  Quot.lift (fun x => ((sheetSign x.1 : ℂ)*x.2.val^n,sheetSign x.1*(1-‖x.2.val‖))) (by
    have rim (i : ℕ) (t : I) : ‖(Words.side (2*n) i t).val‖ = 1 := Circle.norm_coe _
    have sg (j : Fin 2) (i : ℕ) : (sheetSign j : ℂ)*(-1)^i = (-1)^(letter j i) := by
      fin_cases j
      · simp [sheetSign,letter]
      · have : (-1 : ℂ)^(partner i) = -(-1)^i := by
          unfold partner
          split_ifs with h
          · rw [pow_succ,mul_neg_one]
          · obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
            rw [Nat.add_sub_cancel,pow_succ]; ring
        simp [sheetSign,letter,this]
    rintro ⟨j,z⟩ ⟨j',z'⟩ ⟨c,t,h,h'⟩
    obtain ⟨i,hi,e,rfl⟩ := (marks_above j z c t).mp h
    obtain ⟨i',hi',e',rfl⟩ := (marks_above j' z' c t).mp h'
    simp only [rim,side_power hn,← mul_assoc,sg,← e,← e',sub_self,mul_zero])

lemma odd_swap {n : ℕ} (hn : 0 < n) (x : Above n) : odd hn (swap n x) = -odd hn x := by
  obtain ⟨⟨j,z⟩,rfl⟩ := Quot.exists_rep x
  have : sheetSign (other j) = -sheetSign j := by
    fin_cases j <;> norm_num [sheetSign,other]
  change ((sheetSign (other j) : ℂ)*z.val^n,sheetSign (other j)*(1-‖z.val‖)) =
    -((sheetSign j : ℂ)*z.val^n,sheetSign j*(1-‖z.val‖))
  rw [this]; ext <;> simp

lemma odd_ne {n : ℕ} (hn : 0 < n) (x : Above n) : odd hn x ≠ 0 := by
  obtain ⟨⟨j,z⟩,rfl⟩ := Quot.exists_rep x
  intro h
  have s : sheetSign j ≠ 0 := by fin_cases j <;> norm_num [sheetSign]
  have h1 : (sheetSign j : ℂ)*z.val^n = 0 := congrArg Prod.fst h
  have h2 : sheetSign j*(1-‖z.val‖) = 0 := congrArg Prod.snd h
  have z0 : z.val = 0 := pow_eq_zero_iff hn.ne' |>.mp
    ((mul_eq_zero.mp h1).resolve_left (by exact_mod_cast s))
  rw [z0] at h2
  simp [s] at h2

lemma swap_free {n : ℕ} (hn : 0 < n) (x : Above n) : swap n x ≠ x := by
  intro h
  have e := odd_swap hn x
  rw [h] at e
  exact odd_ne hn x (self_eq_neg.mp e)

lemma tally_front (n a : ℕ) : tally a (front n) = if a < 2*n then 1 else 0 := by
  induction n with
  | zero => simp [front,tally]
  | succ n ih =>
    rw [front,tally_append,ih,tally_cons,tally_cons,tally_nil]
    split_ifs <;> omega
lemma tally_rear (n a : ℕ) : tally a (rear n) = if a < 2*n then 1 else 0 := by
  induction n with
  | zero => simp [rear,tally]
  | succ n ih =>
    rw [rear,tally_append,ih,tally_cons,tally_cons,tally_nil]
    split_ifs <;> omega
lemma tilt_front (n a : ℕ) : tilt a (front n) = if a < 2*n then 1 else 0 := by
  induction n with
  | zero => simp [front,tilt]
  | succ n ih =>
    rw [front,tilt_append,ih,tilt_cons,tilt_cons,tilt_nil]
    split_ifs <;> first | omega | simp_all
lemma tilt_rear (n a : ℕ) : tilt a (rear n) = if a < 2*n then 1 else 0 := by
  induction n with
  | zero => simp [rear,tilt]
  | succ n ih =>
    rw [rear,tilt_append,ih,tilt_cons,tilt_cons,tilt_nil]
    split_ifs <;> first | omega | simp_all
lemma tilt_back (a : ℕ) (w : Word) : tilt a (back w) = -tilt a w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨c,b⟩ := m
    rw [← List.singleton_append,back_append,tilt_append,tilt_append,ih,back_single,tilt_cons,
      tilt_cons,tilt_nil]
    cases b <;> by_cases h : c = a <;> simp [h]

/-- Gluing the two copies along one letter leaves a single polygon with matched letters, all read
in opposite directions. -/
lemma one_polygon (n : ℕ) : ∃ w : Word, w ≠ [] ∧ Paired w ∧ Level w ∧ Same [front (n+1),rear (n+1)] [w] := by
  let d := 2*n+1
  let A := front n ++ [Mark.mk (2*n) true]
  let B := back (rear n) ++ [Mark.mk (2*n) false]
  have eA : front (n+1) = A ++ [Mark.mk d true] := by simp [A,d,front]
  have eB : back (rear (n+1)) = [Mark.mk (2*n) false,Mark.mk d false] ++ back (rear n) := by
    rw [rear,back_append]; rfl
  have fA : Free d A := free_tally.mpr (by
    simp only [A,tally_append,tally_front,tally_cons,tally_nil,d]; split_ifs <;> omega)
  have fB : Free d B := free_tally.mpr (by
    simp only [B,tally_append,tally_back,tally_rear,tally_cons,tally_nil,d]; split_ifs <;> omega)
  have k1 : Same [front (n+1),rear (n+1)] [rear (n+1),front (n+1)] := shuffle (List.Perm.swap _ _ [])
  have k2 := overturn (rear (n+1)) [front (n+1)]
  have k3 := roll [Mark.mk (2*n) false,Mark.mk d false] (back (rear n)) [front (n+1)]
  have k4 : Same [B ++ [Mark.mk d false],front (n+1)] [front (n+1),B ++ [Mark.mk d false]] :=
    shuffle (List.Perm.swap _ _ [])
  have k5 := cut (A := A) (B := B) (R := []) (d := d) (by simp [A]) (by simp [B]) fA fB (by simp)
  rw [← eB] at k3
  have e : back (rear n) ++ [Mark.mk (2*n) false,Mark.mk d false] = B ++ [Mark.mk d false] := by simp [B]
  rw [e] at k3
  rw [← eA] at k5
  refine ⟨A ++ B,by simp [A],fun a => ?_,fun a => ?_,k1.trans (k2.trans (k3.trans (k4.trans k5.symm)))⟩
  · simp only [A,B,tally_append,tally_back,tally_rear,tally_front,tally_cons,tally_nil]
    split_ifs <;> omega
  · simp only [A,B,tilt_append,tilt_back,tilt_rear,tilt_front,tilt_cons,tilt_nil]
    split_ifs <;> simp_all

/-- The two copies together form a sphere or a surface with handles. -/
theorem above_type (n : ℕ) : ∃ b : Normal, b.holes = 0 ∧ b.twisted = false ∧
    Nonempty (Above (n+1) ≃ₜ Pasted [b.word]) := by
  obtain ⟨w,ne,hp,lv,e⟩ := one_polygon n
  rcases word_types hp ne with ⟨_,⟨a,h⟩ | ⟨m,h⟩⟩ | ⟨h,_⟩
  · obtain ⟨f⟩ := sphere_word a
    obtain ⟨g⟩ := sphere_word 0
    exact ⟨⟨false,0,0,by simp⟩,rfl,rfl,(e.trans h).map fun k => k.trans (f.trans g.symm)⟩
  · exact ⟨⟨false,m+1,0,by simp⟩,rfl,rfl,e.trans h⟩
  · exact absurd lv h

theorem normal_surface (a : Normal) : Surface (Pasted [a.word]) := by
  rcases a with ⟨t,g,h,pos⟩
  cases t
  · rcases g with _ | g
    · obtain ⟨f⟩ := sphere_word 0
      exact Surface.pull (f.trans globeCoordinates) p071_l13
    · exact (handles g).1
  · obtain ⟨g,rfl⟩ : ∃ k, g = k+1 := ⟨g-1,by have := pos rfl; omega⟩
    exact (crosscaps g).1

end
end Kinsey.TopologyOfSurfaces.Chapter07.Orienting

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Topology Function Chapter03 Chapter04 Chapter05 Chapter04.Words
noncomputable section
variable {m n : ℕ}

/-- A connected closed surface with a finite triangulation whose triangles cannot be directed
consistently has a two-fold cover whose lifted triangles can. The cover is connected, and a surface
with `g` crosscaps is covered by the surface with `g-1` handles. `p173_l09` in OrientedSurfaces.lean
covers every surface, without a given triangulation. -/
theorem p173_l09_triangulated {X : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    (T : Triangulation (Fin m) (Fin n) X) (hT : TriangulatedSurface T) {R : Fin m → Corners n}
    (up : ∀ i, Rising (R i)) (hR : T.labels = fun i => corners (R i)) (non : ¬Directed R) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X) (a b : Normal)
      (S : Triangulation (Fin (m*2)) (Fin (n*2)) E) (Q : Fin (m*2) → Corners (n*2)),
      ConnectedSpace E ∧ CompactSpace E ∧ definition_7_15 2 p ∧ Double p ∧
      TriangulatedSurface S ∧ (∀ i, Rising (Q i)) ∧ S.labels = (fun i => corners (Q i)) ∧
      Directed Q ∧ a.holes = 0 ∧ a.twisted = true ∧ Nonempty (X ≃ₜ Pasted [a.word]) ∧
      b.holes = 0 ∧ b.twisted = false ∧ b.genus+1 = a.genus ∧ Nonempty (E ≃ₜ Pasted [b.word]) := by
  obtain ⟨a,ha,⟨e⟩⟩ := triangulated_normal T hT
  obtain ⟨i⟩ := surface_root T
  obtain ⟨g⟩ := meshCoordinates T
  have iT : ClosedSurfaceIncidence T.labels := hT
  have g' := g
  rw [hR] at g' iT
  have tw : a.twisted = true := by
    by_contra c
    exact non ((mesh_type up i iT ha (g'.symm.trans e)).2.mpr (by simpa using c))
  have word : a.word = CrosscapWord a.genus := by simp [Normal.word,tw]
  obtain ⟨r,hr⟩ : ∃ r, a.genus = r+1 := ⟨a.genus-1,by have := a.positive tw; omega⟩
  have pos : 0 < a.genus := a.positive tw
  obtain ⟨b,hb,fb,f⟩ := Orienting.above_type r
  rw [← hr] at f
  obtain ⟨f⟩ := f
  rw [word] at e
  have sE : Surface (Orienting.Above a.genus) := Surface.pull f (Orienting.normal_surface b)
  haveI : T2Space (Orienting.Above a.genus) := sE.1
  haveI : CompactSpace X := (theorem_4_12 T).mpr inferInstance
  haveI : ConnectedSpace (Pasted [b.word]) := one_connected _
  haveI : ConnectedSpace (Orienting.Above a.genus) := f.symm.surjective.connectedSpace f.symm.continuous
  have dbl : Double (e.symm ∘ Orienting.fold a.genus) := paired _ (Orienting.swap a.genus)
    (e.symm.continuous.comp (Orienting.fold_cont _)) (e.symm.surjective.comp (Orienting.fold_onto _))
    (Orienting.swap_cont _) (Orienting.swap_free pos)
    (fun x y => e.symm.injective.eq_iff.trans (Orienting.fold_fibers _ x y))
  have num (y : X) : Nonempty (↥((e.symm ∘ Orienting.fold a.genus) ⁻¹' {y}) ≃ Fin 2) := by
    have h := dbl.2.2 y
    haveI := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
    exact ⟨Finite.equivFinOfCardEq h⟩
  obtain ⟨S,Q,hS,uq,hQ,_⟩ := lifted_mesh dbl.1 num T hT up hR
  obtain ⟨j⟩ := surface_root S
  obtain ⟨k⟩ := meshCoordinates S
  have iS : ClosedSurfaceIncidence S.labels := hS
  rw [hQ] at k iS
  have def' := covering_manifold sE (triangulated_surface T hT) dbl.1
  have c := triangulated_cover def' 2 num S T
  rw [triangulated_chi S hS hb f,triangulated_chi T hT ha (by rw [word]; exact e)] at c
  refine ⟨_,inferInstance,_,a,b,S,Q,inferInstance,inferInstance,def',dbl,hS,uq,hQ,
    (mesh_type uq j iS hb (k.symm.trans f)).2.mpr fb,ha,tw,⟨by rw [word]; exact e⟩,hb,fb,?_,⟨f⟩⟩
  simp only [Normal.chi,fb,tw,ha,hb] at c
  simp at c
  omega
abbrev TriangulatedOrientableCover := @p173_l09_triangulated

end
end Kinsey.TopologyOfSurfaces.Chapter07
