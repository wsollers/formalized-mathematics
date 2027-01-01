import Kinsey.TopologyOfSurfaces.Chapter04.Pasting

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

lemma same_pairing {W V : List Word} (e : Fin W.length ≃ Fin V.length)
    (h : ∀ x y, pairing W x y ↔ pairing V (e x.1,x.2) (e y.1,y.2)) : Same W V := by
  let f : C(Pasted W,Pasted V) := ⟨Quot.map (fun x => (e x.1,x.2)) fun x y => (h x y).mp,
    continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))⟩
  let g : C(Pasted V,Pasted W) := ⟨Quot.map (fun x => (e.symm x.1,x.2)) fun x y k =>
      (h _ _).mpr (by simpa using k),
    continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))⟩
  refine same_of f g (fun j z => ?_) (fun j z => ?_)
  · exact congrArg (fun j => tile W j z) (e.symm_apply_apply j)
  · exact congrArg (fun j => tile V j z) (e.apply_symm_apply j)

lemma perm_get {W V : List Word} (h : W.Perm V) :
    ∃ e : Fin W.length ≃ Fin V.length, ∀ j, V.get (e j) = W.get j := by
  induction h with
  | nil => exact ⟨.refl _,fun _ => rfl⟩
  | @cons x W V _ ih =>
    obtain ⟨e,he⟩ := ih
    let k : Fin (W.length+1) ≃ Fin (V.length+1) :=
      (finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm)
    refine ⟨k,Fin.cases rfl fun j => ?_⟩
    have : k j.succ = (e j).succ := by simp [k]
    change (x :: V).get (k j.succ) = _
    rw [this]
    exact he j
  | swap x y W =>
    refine ⟨Equiv.swap (⟨0,by simp⟩ : Fin (W.length+2)) ⟨1,by simp⟩,
      Fin.cases ?_ fun j => Fin.cases ?_ (fun j => ?_) j⟩
    · have : Equiv.swap (⟨0,by simp⟩ : Fin (W.length+2)) ⟨1,by simp⟩ 0 = ⟨1,by simp⟩ :=
        Equiv.swap_apply_left _ _
      change (x :: y :: W).get (Equiv.swap (⟨0,by simp⟩ : Fin (W.length+2)) ⟨1,by simp⟩ 0) = _
      rw [this]
      rfl
    · have : Equiv.swap (⟨0,by simp⟩ : Fin (W.length+2)) ⟨1,by simp⟩ ⟨1,by simp⟩ = ⟨0,by simp⟩ :=
        Equiv.swap_apply_right _ _
      change (x :: y :: W).get
        (Equiv.swap (⟨0,by simp⟩ : Fin (W.length+2)) ⟨1,by simp⟩ ⟨1,by simp⟩) = _
      rw [this]
      rfl
    · have : Equiv.swap (⟨0,by simp⟩ : Fin (W.length+2)) ⟨1,by simp⟩ j.succ.succ = j.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      change (x :: y :: W).get
        (Equiv.swap (⟨0,by simp⟩ : Fin (W.length+2)) ⟨1,by simp⟩ j.succ.succ) = _
      rw [this]
      rfl
  | trans _ _ ih jh =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨k,hk⟩ := jh
    exact ⟨e.trans k,fun j => (hk _).trans (he j)⟩

/-- The order in which the polygons are listed does not matter. -/
theorem shuffle {W V : List Word} (h : W.Perm V) : Same W V := by
  obtain ⟨e,he⟩ := perm_get h
  exact same_pairing e fun x y => by simp only [pairing,he]

def paint (σ : Equiv.Perm ℕ) (s : ℕ → Bool) (m : Mark) : Mark :=
  ⟨σ m.label,m.along == s m.label⟩

lemma marks_paint (σ : Equiv.Perm ℕ) (s : ℕ → Bool) (w : Word) (z : D) (c : ℕ) (t : I) :
    Marks (w.map (paint σ s)) z (σ c) (toward (s c) t) ↔ Marks w z c t := by
  have swing (b k : Bool) : toward (b == k) (toward k t) = toward b t := by
    cases b <;> cases k <;> simp [toward]
  constructor
  · rintro ⟨i,b,hi,rfl⟩
    rw [List.getElem?_map,Option.map_eq_some_iff] at hi
    obtain ⟨⟨c',b'⟩,hi,hm⟩ := hi
    obtain ⟨h1,rfl⟩ := Mark.mk.inj hm
    obtain rfl := σ.injective h1
    exact ⟨i,b',hi,by rw [List.length_map,swing]⟩
  · rintro ⟨i,b,hi,rfl⟩
    exact ⟨i,b == s c,by rw [List.getElem?_map,hi]; rfl,by rw [List.length_map,swing]⟩

/-- Renaming edges, or reversing all arrows carrying one name, changes nothing. -/
theorem recolor (σ : Equiv.Perm ℕ) (s : ℕ → Bool) (W : List Word) :
    Same W (W.map (List.map (paint σ s))) := by
  refine same_pairing (finCongr (List.length_map _).symm) fun x y => ?_
  have g (j : Fin W.length) :
      (W.map (List.map (paint σ s))).get (finCongr (List.length_map _).symm j) =
        (W.get j).map (paint σ s) := by simp
  simp only [pairing,g]
  constructor
  · rintro ⟨c,t,hx,hy⟩
    exact ⟨σ c,toward (s c) t,(marks_paint ..).mpr hx,(marks_paint ..).mpr hy⟩
  · rintro ⟨c,t,hx,hy⟩
    obtain ⟨c,rfl⟩ := σ.surjective c
    rw [← toward_twice (s c) t] at hx hy
    exact ⟨c,_,(marks_paint ..).mp hx,(marks_paint ..).mp hy⟩

lemma turn_sides {w v : Word} (R : List Word) (u : D ≃ₜ D)
    (h : ∀ i c b, w[i]? = some (Mark.mk c b) → ∃ j k, v[j]? = some (Mark.mk c k) ∧
      ∀ t, u (side w.length i (toward b t)) = side v.length j (toward k t))
    (h' : ∀ j c k, v[j]? = some (Mark.mk c k) → ∃ i b, w[i]? = some (Mark.mk c b) ∧
      ∀ t, u (side w.length i (toward b t)) = side v.length j (toward k t)) :
    Same (w :: R) (v :: R) := by
  refine turn R u fun z c t => ⟨?_,?_⟩
  · rintro ⟨i,b,hi,rfl⟩
    obtain ⟨j,k,hj,e⟩ := h i c b hi
    exact ⟨j,k,hj,e t⟩
  · rintro ⟨j,k,hj,hz⟩
    obtain ⟨i,b,hi,e⟩ := h' j c k hj
    exact ⟨i,b,hi,u.injective (hz.trans (e t).symm)⟩

def spin (c : Circle) : D ≃ₜ D where
  toFun z := ⟨c * z.val,by
    have := mem_closedBall_zero_iff.mp z.property
    rwa [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul]⟩
  invFun z := ⟨(c⁻¹ : Circle) * z.val,by
    have := mem_closedBall_zero_iff.mp z.property
    rwa [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul]⟩
  left_inv z := Subtype.ext (by
    change ((c⁻¹ : Circle) : ℂ) * (c * z.val) = z.val
    rw [← mul_assoc,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul])
  right_inv z := Subtype.ext (by
    change (c : ℂ) * ((c⁻¹ : Circle) * z.val) = z.val
    rw [← mul_assoc,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_mul])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma wrap_add (x y : ℝ) : Wrap (x + y) = Wrap x * Wrap y := by
  simp only [Wrap,p057_l14]
  rw [← Circle.exp_add]
  congr 1
  ring

lemma spin_side (N k i : ℕ) (t : I) :
    spin (Wrap (k / N)) (side N i t) = side N (k+i) t := by
  apply Subtype.ext
  change ((Wrap _ : Circle) : ℂ) * ((Wrap _ : Circle) : ℂ) = ((Wrap _ : Circle) : ℂ)
  rw [← Circle.coe_mul,← wrap_add]
  congr 2
  push_cast
  ring

lemma side_period {N : ℕ} (hN : 0 < N) (i : ℕ) (t : I) : side N (N+i) t = side N i t := by
  have n : (N : ℝ) ≠ 0 := by positivity
  rw [side,side,post,post,show (((N+i : ℕ) : ℝ)+t.val)/N = 1 + (i+t.val)/N by
    push_cast; field_simp; ring,wrap_add,p057_l18.2.2.2.1,one_mul]

/-- The starting corner of a polygon word is immaterial. -/
theorem roll (A B : Word) (R : List Word) : Same ((A ++ B) :: R) ((B ++ A) :: R) := by
  have lAB : (A ++ B).length = B.length + A.length := by simp [add_comm]
  have lBA : (B ++ A).length = B.length + A.length := by simp
  have first (i : ℕ) (t : I) : spin (Wrap (B.length / (B.length + A.length : ℕ)))
      (side (A ++ B).length i t) = side (B ++ A).length (B.length+i) t := by
    rw [lAB,lBA,spin_side]
  have second (i : ℕ) (hi : i < B.length) (t : I) :
      spin (Wrap (B.length / (B.length + A.length : ℕ)))
        (side (A ++ B).length (A.length+i) t) = side (B ++ A).length i t := by
    rw [first,lBA,← add_assoc,side_period (by omega)]
  refine turn_sides R (spin (Wrap (B.length / (B.length + A.length : ℕ)))) ?_ ?_
  · intro i c b hi
    rcases get_append.mp hi with h | ⟨j,rfl,h⟩
    · exact ⟨_,b,get_append.mpr (.inr ⟨i,rfl,h⟩),fun t => first _ _⟩
    · exact ⟨j,b,get_append.mpr (.inl h),fun t => second j (get_lt h) _⟩
  · intro i c b hi
    rcases get_append.mp hi with h | ⟨j,rfl,h⟩
    · exact ⟨_,b,get_append.mpr (.inr ⟨i,rfl,h⟩),fun t => second i (get_lt h) _⟩
    · exact ⟨j,b,get_append.mpr (.inl h),fun t => first _ _⟩

def Mark.turn (m : Mark) : Mark := ⟨m.label,!m.along⟩

/-- The same boundary read in the other direction. -/
def back (w : Word) : Word := (w.map Mark.turn).reverse

lemma back_append (A B : Word) : back (A ++ B) = back B ++ back A := by simp [back]
lemma back_back (A : Word) : back (back A) = A := by
  have : Mark.turn ∘ Mark.turn = id := by funext m; simp [Mark.turn]
  simp [back,← List.map_reverse,this]
lemma back_length (A : Word) : (back A).length = A.length := by simp [back]
lemma back_nil : back [] = [] := rfl
lemma back_single (c b) : back [Mark.mk c b] = [Mark.mk c !b] := rfl
lemma Free.back {a : ℕ} {w : Word} (h : Free a w) : Free a (back w) := by
  intro m hm
  simp only [Words.back,List.mem_reverse,List.mem_map] at hm
  obtain ⟨k,hk,rfl⟩ := hm
  exact h k hk

def conjugate (z : D) : D := ⟨(starRingEnd ℂ) z.val,by
  have := mem_closedBall_zero_iff.mp z.property
  rwa [mem_closedBall_zero_iff,RCLike.norm_conj]⟩

lemma conjugate_cont : Continuous conjugate :=
  (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

def mirror : D ≃ₜ D where
  toFun := conjugate
  invFun := conjugate
  left_inv _ := Subtype.ext (Complex.conj_conj _)
  right_inv _ := Subtype.ext (Complex.conj_conj _)
  continuous_toFun := conjugate_cont
  continuous_invFun := conjugate_cont

lemma mirror_side {N i : ℕ} (hi : i < N) (t : I) :
    mirror (side N i t) = side N (N-1-i) (unitInterval.symm t) := by
  have n : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  apply Subtype.ext
  change (starRingEnd ℂ) ((Wrap ((i+t.val)/N) : Circle) : ℂ) =
    ((Wrap (((N-1-i : ℕ)+(unitInterval.symm t).val)/N) : Circle) : ℂ)
  rw [← Circle.coe_inv_eq_conj]
  refine congrArg (fun z : Circle => (z : ℂ)) (inv_eq_of_mul_eq_one_right ?_)
  rw [← wrap_add,← p057_l18.2.2.2.1]
  congr 1
  rw [Nat.sub_sub,Nat.cast_sub (by omega),unitInterval.coe_symm_eq]
  push_cast
  field_simp
  ring

/-- A polygon may be turned over. -/
theorem overturn (w : Word) (R : List Word) : Same (w :: R) (back w :: R) := by
  have key (w : Word) {i c b} (h : w[i]? = some (Mark.mk c b)) :
      (back w)[w.length-1-i]? = some (Mark.mk c !b) := by
    have hi := get_lt h
    rw [back,List.getElem?_reverse (by rw [List.length_map]; omega),List.length_map,
      show w.length-1-(w.length-1-i) = i by omega,List.getElem?_map,h]
    rfl
  have swing (b : Bool) (t : I) : unitInterval.symm (toward b t) = toward (!b) t := by
    cases b <;> simp [toward]
  refine turn_sides R mirror ?_ ?_
  · intro i c b h
    exact ⟨_,_,key w h,fun t => by rw [mirror_side (get_lt h),back_length,swing]⟩
  · intro i c b h
    have hi := get_lt h
    rw [back_length] at hi
    have k := key (back w) h
    rw [back_back,back_length] at k
    exact ⟨_,_,k,fun t => by
      rw [mirror_side (by omega),back_length,swing,Bool.not_not,
        show w.length-1-(w.length-1-i) = i by omega]⟩

lemma paint_free {σ : Equiv.Perm ℕ} {s : ℕ → Bool} {w : Word}
    (h : ∀ m ∈ w, σ m.label = m.label ∧ s m.label = true) : w.map (paint σ s) = w := by
  refine (List.map_congr_left fun m hm => ?_).trans (List.map_id w)
  obtain ⟨a,b⟩ := h m hm
  simp [paint,a,b]

/-- A label avoiding a finite list of words. -/
lemma fresh (W : List Word) : ∃ d, ∀ w ∈ W, Free d w := by
  obtain ⟨d,hd⟩ := (W.flatten.map Mark.label).toFinset.exists_notMem
  refine ⟨d,fun w hw m hm e => hd ?_⟩
  rw [List.mem_toFinset,← e]
  exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨w,hw,hm⟩)

lemma free_append {a : ℕ} {A B : Word} : Free a (A ++ B) ↔ Free a A ∧ Free a B := by
  simp [Free,or_imp,forall_and]

lemma free_single {a c : ℕ} {b : Bool} : Free a [Mark.mk c b] ↔ c ≠ a := by simp [Free]
lemma free_cons {a : ℕ} {m : Mark} {w : Word} :
    Free a (m :: w) ↔ m.label ≠ a ∧ Free a w := by simp [Free]
lemma free_nil {a : ℕ} : Free a [] := by simp [Free]

lemma rename {a d : ℕ} {W : List Word} (h : ∀ w ∈ W, Free a w ∧ Free d w) :
    W.map (List.map (paint (Equiv.swap d a) fun _ => true)) = W := by
  refine (List.map_congr_left fun w hw => ?_).trans (List.map_id W)
  exact paint_free fun m hm =>
    ⟨Equiv.swap_apply_of_ne_of_ne ((h w hw).2 m hm) ((h w hw).1 m hm),rfl⟩

/-- Reversing the two arrows with one label. -/
theorem flip {a : ℕ} (W : List Word) : Same W
    (W.map (List.map (paint (Equiv.refl ℕ) fun c => decide (c ≠ a)))) := recolor _ _ _

lemma flip_free {a : ℕ} {w : Word} (h : Free a w) :
    w.map (paint (Equiv.refl ℕ) fun c => decide (c ≠ a)) = w :=
  paint_free fun m hm => ⟨rfl,decide_eq_true (h m hm)⟩

lemma flip_free_all {a : ℕ} {R : List Word} (h : ∀ w ∈ R, Free a w) :
    R.map (List.map (paint (Equiv.refl ℕ) fun c => decide (c ≠ a))) = R :=
  (List.map_congr_left fun w hw => flip_free (h w hw)).trans (List.map_id R)

/-- Cut a polygon between an edge and its opposing partner, then paste along that edge. -/
theorem twist {a : ℕ} {U V P Q : Word} {R : List Word} (hU : Free a U) (hV : Free a V)
    (hP : Free a P) (hQ : Free a Q) (hR : ∀ w ∈ R, Free a w) :
    Same ((U ++ V ++ [Mark.mk a true] ++ P ++ Q ++ [Mark.mk a false]) :: R)
      ((V ++ U ++ [Mark.mk a true] ++ Q ++ P ++ [Mark.mk a false]) :: R) := by
  obtain ⟨d,hd⟩ := fresh ([Mark.mk a true] :: U :: V :: P :: Q :: R)
  have ad : a ≠ d := free_single.mp (hd [Mark.mk a true] (by simp))
  have dU : Free d U := hd _ (by simp)
  have dV : Free d V := hd _ (by simp)
  have dP : Free d P := hd _ (by simp)
  have dQ : Free d Q := hd _ (by simp)
  have dR : ∀ w ∈ R, Free d w := fun w hw => hd _ (by simp [hw])
  have s1 := roll U (V ++ [Mark.mk a true] ++ P ++ Q ++ [Mark.mk a false]) R
  have s2 := cut (A := V ++ [Mark.mk a true] ++ P) (B := Q ++ [Mark.mk a false] ++ U) (R := R)
    (d := d) (by simp) (by simp) (by simp [free_append,free_cons, *])
    (by simp [free_append,free_cons, *]) dR
  have s3 := roll (V ++ [Mark.mk a true]) (P ++ [Mark.mk d true])
    ((Q ++ [Mark.mk a false] ++ U ++ [Mark.mk d false]) :: R)
  have s4 := shuffle (List.Perm.swap (Q ++ [Mark.mk a false] ++ U ++ [Mark.mk d false])
    (P ++ [Mark.mk d true] ++ V ++ [Mark.mk a true]) R)
  have s5 := roll (Q ++ [Mark.mk a false]) (U ++ [Mark.mk d false])
    ((P ++ [Mark.mk d true] ++ V ++ [Mark.mk a true]) :: R)
  have s6 := shuffle (List.Perm.swap (P ++ [Mark.mk d true] ++ V ++ [Mark.mk a true])
    (U ++ [Mark.mk d false] ++ Q ++ [Mark.mk a false]) R)
  have s7 := (cut (A := P ++ [Mark.mk d true] ++ V) (B := U ++ [Mark.mk d false] ++ Q) (R := R)
    (d := a) (by simp) (by simp) (by simp [free_append,free_cons, ad.symm, *])
    (by simp [free_append,free_cons, ad.symm, *]) hR).symm
  have s8 := roll (P ++ [Mark.mk d true]) (V ++ U ++ [Mark.mk d false] ++ Q) R
  have s9 := recolor (Equiv.swap d a) (fun c => decide (c ≠ d))
    ((V ++ U ++ [Mark.mk d false] ++ Q ++ P ++ [Mark.mk d true]) :: R)
  have keep {w : Word} (h : Free a w) (k : Free d w) :
      w.map (paint (Equiv.swap d a) fun c => decide (c ≠ d)) = w :=
    paint_free fun m hm => ⟨Equiv.swap_apply_of_ne_of_ne (k m hm) (h m hm),
      decide_eq_true (k m hm)⟩
  have keepR : R.map (List.map (paint (Equiv.swap d a) fun c => decide (c ≠ d))) = R :=
    (List.map_congr_left fun w hw => keep (hR w hw) (dR w hw)).trans (List.map_id R)
  simp only [List.map_cons,List.map_append,keep,keepR,hU,hV,hP,hQ,dU,dV,dP,dQ,List.map_nil,paint,
    Equiv.swap_apply_left] at s9
  simp only [List.append_assoc] at *
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans
    (by simpa using s9))))))))

/-- Cut a polygon between two edges with equal direction, then paste along them. -/
theorem cross {a : ℕ} {U V P Q : Word} {R : List Word} (hU : Free a U) (hV : Free a V)
    (hP : Free a P) (hQ : Free a Q) (hR : ∀ w ∈ R, Free a w) :
    Same ((U ++ V ++ [Mark.mk a true] ++ P ++ Q ++ [Mark.mk a true]) :: R)
      ((P ++ [Mark.mk a true] ++ V ++ back Q ++ [Mark.mk a true] ++ back U) :: R) := by
  obtain ⟨d,hd⟩ := fresh ([Mark.mk a true] :: U :: V :: P :: Q :: R)
  have ad : a ≠ d := free_single.mp (hd [Mark.mk a true] (by simp))
  have dU : Free d U := hd _ (by simp)
  have dV : Free d V := hd _ (by simp)
  have dP : Free d P := hd _ (by simp)
  have dQ : Free d Q := hd _ (by simp)
  have dR : ∀ w ∈ R, Free d w := fun w hw => hd _ (by simp [hw])
  have bU := hU.back
  have bQ := hQ.back
  have cU := dU.back
  have cQ := dQ.back
  have s1 := roll U (V ++ [Mark.mk a true] ++ P ++ Q ++ [Mark.mk a true]) R
  have s2 := cut (A := V ++ [Mark.mk a true] ++ P) (B := Q ++ [Mark.mk a true] ++ U) (R := R)
    (d := d) (by simp) (by simp) (by simp [free_append,free_cons, *])
    (by simp [free_append,free_cons, *]) dR
  have s3 := roll (V ++ [Mark.mk a true]) (P ++ [Mark.mk d true])
    ((Q ++ [Mark.mk a true] ++ U ++ [Mark.mk d false]) :: R)
  have s4 := shuffle (List.Perm.swap (Q ++ [Mark.mk a true] ++ U ++ [Mark.mk d false])
    (P ++ [Mark.mk d true] ++ V ++ [Mark.mk a true]) R)
  have s5 := (roll Q ([Mark.mk a true] ++ U ++ [Mark.mk d false])
    ((P ++ [Mark.mk d true] ++ V ++ [Mark.mk a true]) :: R)).trans (overturn _ _)
  have s6 := shuffle (List.Perm.swap (P ++ [Mark.mk d true] ++ V ++ [Mark.mk a true])
    (back Q ++ [Mark.mk d true] ++ back U ++ [Mark.mk a false]) R)
  have s7 := (cut (A := P ++ [Mark.mk d true] ++ V) (B := back Q ++ [Mark.mk d true] ++ back U)
    (R := R) (d := a) (by simp) (by simp) (by simp [free_append,free_cons, ad.symm, *])
    (by simp [free_append,free_cons, ad.symm, *]) hR).symm
  have s9 := recolor (Equiv.swap d a) (fun _ => true)
    ((P ++ [Mark.mk d true] ++ V ++ back Q ++ [Mark.mk d true] ++ back U) :: R)
  have keep {w : Word} (h : Free a w) (k : Free d w) :
      w.map (paint (Equiv.swap d a) fun _ => true) = w :=
    paint_free fun m hm => ⟨Equiv.swap_apply_of_ne_of_ne (k m hm) (h m hm),rfl⟩
  have keepR : R.map (List.map (paint (Equiv.swap d a) fun _ => true)) = R :=
    (List.map_congr_left fun w hw => keep (hR w hw) (dR w hw)).trans (List.map_id R)
  simp only [List.map_cons,List.map_append,keep,keepR,hV,hP,bQ,bU,dV,dP,cQ,cU,List.map_nil,paint,
    Equiv.swap_apply_left] at s9
  simp only [List.append_assoc,back_append,back_single,Bool.not_true,Bool.not_false] at *
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans
    (by simpa using s9)))))))

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
