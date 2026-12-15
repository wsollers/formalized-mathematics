import Bridger.RealAnalysisConstructive.Chapter01.Intervals

namespace Bridger.RealAnalysisConstructive.Chapter01
variable (I J K : Q)

def away : Prop := 0 < I.fst ∨ I.snd < 0

def recip (h : away I) : Q :=
  box (1/I.snd) (1/I.fst) (h.elim (fun a => one_div_le_one_div_of_le a I.fst_le_snd)
    fun a => one_div_le_one_div_of_neg_of_le a I.fst_le_snd)

theorem p034_l06 : (0 : ℚ) ∈ box (-2/3) 1 (by norm_num) ∧ (1 : ℚ) / (-2/3) < 1 / 1 := by
  norm_num [box]

theorem proposition_1_1_21 (h : away I) :
    smallest (fun A => ∀ x : ℚ, x ∈ I → 1/x ∈ A) (recip I h) := by
  refine ⟨?_,fun {_} k => ⟨(k _ (right I)).1,(k _ (left I)).2⟩⟩
  intro x hx
  rcases h with a|a
  · exact ⟨one_div_le_one_div_of_le (a.trans_le hx.1) hx.2,one_div_le_one_div_of_le a hx.1⟩
  · exact ⟨one_div_le_one_div_of_neg_of_le a hx.2,one_div_le_one_div_of_neg_of_le (hx.2.trans_lt a) hx.1⟩

def width : ℚ := I.snd - I.fst

theorem width_nn : 0 ≤ width I := sub_nonneg.mpr I.fst_le_snd

theorem proposition_1_1_23 : width (plus I J) = width I + width J := by simp [width,plus,box]; ring

theorem proposition_1_1_24 : width (opp I) = width I := by simp [width,opp,box] <;> ring

lemma reciprocalEstimate (h : away I) (d : ℚ) (hd : 0 < d) (k : d ≤ I.fst * I.snd) :
    width (recip I h) ≤ width I / d := by
  have hp := hd.trans_le k
  have f := left_ne_zero_of_mul (ne_of_gt hp)
  have s := right_ne_zero_of_mul (ne_of_gt hp)
  change 1 / I.fst - 1 / I.snd ≤ _
  rw [show 1 / I.fst - 1 / I.snd = width I / (I.fst * I.snd) by
    unfold width; field_simp]
  exact div_le_div_of_nonneg_left (width_nn I) hd k

theorem proposition_1_1_25 {c : ℚ} (h : 0 < c) (a : c ≤ I.fst) :
    width (recip I (.inl (h.trans_le a))) ≤ width I / c^2 :=
  reciprocalEstimate I _ _ (by positivity) (by rw [sq]; exact mul_le_mul a (a.trans I.fst_le_snd) h.le (h.le.trans a))

theorem proposition_1_1_26 {d : ℚ} (h : d < 0) (a : I.snd ≤ d) :
    width (recip I (.inr (a.trans_lt h))) ≤ width I / d^2 := by
  apply reciprocalEstimate I _ _ (sq_pos_of_ne_zero h.ne)
  rw [sq]
  exact (mul_le_mul_of_nonpos_right (I.fst_le_snd.trans a) h.le).trans
    (mul_le_mul_of_nonpos_left a ((I.fst_le_snd.trans a).trans h.le))

theorem spanEnds (x y : ℚ) (P : ℚ → Prop) (a : P x) (b : P y) :
    P (min x y) ∧ P (max x y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h]; exact ⟨a,b⟩
  · rw [min_eq_right h,max_eq_left h]; exact ⟨b,a⟩

theorem prodEnds (P : ℚ → Prop) (h : ∀ x : ℚ, x ∈ I → ∀ y : ℚ, y ∈ J → P (x*y)) :
    P (times I J).fst ∧ P (times I J).snd := by
  have a := spanEnds _ _ P (h _ (left I) _ (left J)) (h _ (left I) _ (right J))
  have b := spanEnds _ _ P (h _ (right I) _ (left J)) (h _ (right I) _ (right J))
  exact ⟨(spanEnds _ _ P a.1 b.1).1,(spanEnds _ _ P a.2 b.2).2⟩

theorem diameter {x y : ℚ} (a : x ∈ I) (b : y ∈ I) : |x-y| ≤ width I := by
  rw [abs_le,width]; constructor <;> linarith [a.1,a.2,b.1,b.2]

def bounded (A : ℚ) := -A ≤ I.fst ∧ I.snd ≤ A
lemma bounded_abs {A x : ℚ} (h : bounded I A) (a : x ∈ I) : |x| ≤ A :=
  abs_le.mpr ⟨h.1.trans a.1,a.2.trans h.2⟩

theorem proposition_1_1_27 {A B : ℚ} (ha : 0 < A) (hb : 0 < B) (a : bounded I A) (b : bounded J B) :
    width (times I J) ≤ B * width I + A * width J := by
  let P := fun z : ℚ => ∃ x ∈ I, ∃ y ∈ J, z = x*y
  obtain ⟨⟨x,hx,y,hy,h⟩,⟨u,hu,v,hv,k⟩⟩ :=
    prodEnds I J P (fun x hx y hy => ⟨x,hx,y,hy,rfl⟩)
  rw [width,k,h,show u*v-x*y = v*(u-x)+x*(v-y) by ring]
  refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (bounded_abs J b hv) (diameter I hu hx) (abs_nonneg _) hb.le)
    (mul_le_mul (bounded_abs I a hx) (diameter J hv hy) (abs_nonneg _) ha.le)

theorem p035_l16 (A : ℚ) : bounded I A ↔ |I.fst| ≤ A ∧ |I.snd| ≤ A :=
  ⟨fun h => ⟨bounded_abs I h (left I),bounded_abs I h (right I)⟩,
    fun h => ⟨(abs_le.mp h.1).1,(abs_le.mp h.2).2⟩⟩

def mag : Q := if a : 0 < I.fst then I else if b : I.snd < 0 then opp I else
  box 0 (max (-I.fst) I.snd) ((le_of_not_gt b).trans (le_max_right _ _))

theorem proposition_1_1_29 : smallest (fun A => ∀ x : ℚ, x ∈ I → |x| ∈ A) (mag I) := by
  unfold mag
  split
  · rename_i a
    have e : ∀ x : ℚ, x ∈ I → |x| = x := fun _ p => abs_of_pos (a.trans_le p.1)
    exact ⟨fun x p => by rwa [e _ p],fun {A} h => (proposition_1_1_6 _ _).1.mpr
      fun x p => by rw [← e _ p]; exact h x p⟩
  split
  · rename_i b
    have e : ∀ x : ℚ, x ∈ I → |x| = -x := fun _ p => abs_of_neg (p.2.trans_lt b)
    exact ⟨fun x p => by rw [e _ p]; exact (proposition_1_1_17_2 I).1 x p,
      fun {A} h => (proposition_1_1_17_2 I).2 (show ∀ x : ℚ, x ∈ I → -x ∈ A from
        fun x p => by rw [← e _ p]; exact h x p)⟩
  · rename_i a b
    have z : (0 : ℚ) ∈ I := ⟨le_of_not_gt a,le_of_not_gt b⟩
    constructor
    · intro x hx
      exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [le_max_left (-I.fst) I.snd,hx.1],
        hx.2.trans (le_max_right _ _)⟩⟩
    · intro A h
      exact ⟨by simpa using (h 0 z).1, max_le ((neg_le_abs _).trans (h _ (left I)).2)
        ((le_abs_self _).trans (h _ (right I)).2)⟩

theorem exercise_1_1_14_a (h : I ≤ J) : width I ≤ width J := sub_le_sub h.2 h.1

theorem p035_l35 : mag I ≤ I ∨ mag I ≤ opp I := by
  simp only [mag, NonemptyInterval.le_def, opp, box]
  split_ifs <;> grind

theorem proposition_1_1_30 : width (mag I) ≤ width I := (p035_l35 I).elim
  (exercise_1_1_14_a _ _) fun h => (exercise_1_1_14_a _ _ h).trans_eq (proposition_1_1_24 I)

def upper : Q := box (max I.fst J.fst) (max I.snd J.snd) (max_le_max I.fst_le_snd J.fst_le_snd)
def lower : Q := box (min I.fst J.fst) (min I.snd J.snd) (min_le_min I.fst_le_snd J.fst_le_snd)

theorem p035_l41 (h : I ≤ J) : (lower I J).toProd = (J.fst,I.snd) ∧ (upper I J).toProd = (I.fst,J.snd) := by
  simp [lower,upper,box,min_eq_right h.1,min_eq_left h.2,max_eq_left h.1,max_eq_right h.2]

theorem proposition_1_1_32 :
    (sep K (upper I J) ↔ sep K I ∨ sep K J) ∧ (sep (upper I J) K ↔ sep I K ∧ sep J K) ∧
    (sep K (lower I J) ↔ sep K I ∧ sep K J) ∧ (sep (lower I J) K ↔ sep I K ∨ sep J K) :=
  ⟨lt_max_iff,max_lt_iff,lt_min_iff,min_lt_iff⟩

theorem proposition_1_1_33 : smallest (covers max I J) (upper I J) ∧ smallest (covers min I J) (lower I J) :=
  ⟨⟨fun _ a _ b => ⟨max_le_max a.1 b.1,max_le_max a.2 b.2⟩,
    fun {_} h => ⟨(h _ (left I) _ (left J)).1,(h _ (right I) _ (right J)).2⟩⟩,
   ⟨fun _ a _ b => ⟨min_le_min a.1 b.1,min_le_min a.2 b.2⟩,
    fun {_} h => ⟨(h _ (left I) _ (left J)).1,(h _ (right I) _ (right J)).2⟩⟩⟩

theorem proposition_1_1_34 : width (upper I J) ≤ max (width I) (width J) ∧
    width (lower I J) ≤ max (width I) (width J) := by
  simp only [width,upper,lower,box]
  grind

theorem p036_l10 : let A := box 0 1000 (by norm_num); let B := box 999 1000 (by norm_num);
    width (upper A B) = 1 ∧ width (lower A B) = 1000 := by norm_num [width, upper, lower, box]

def upperMany (L : List Q) := L.foldl upper I
def lowerMany (L : List Q) := L.foldl lower I

lemma foldEnds (f : Q → Q → Q) (g : ℚ → ℚ → ℚ) (e : ∀ X Y,
    (f X Y).fst = g X.fst Y.fst ∧ (f X Y).snd = g X.snd Y.snd) (L : List Q) :
    (L.foldl f I).fst = (L.map (·.fst)).foldl g I.fst ∧
    (L.foldl f I).snd = (L.map (·.snd)).foldl g I.snd := by
  induction L generalizing I with
  | nil => exact ⟨rfl,rfl⟩
  | cons J L ih => simpa [(e I J).1,(e I J).2] using ih (f I J)

theorem p036_l16 (L : List Q) :
    ((upperMany I L).fst = (L.map (·.fst)).foldl max I.fst ∧
     (upperMany I L).snd = (L.map (·.snd)).foldl max I.snd) ∧
    ((lowerMany I L).fst = (L.map (·.fst)).foldl min I.fst ∧
     (lowerMany I L).snd = (L.map (·.snd)).foldl min I.snd) :=
  ⟨foldEnds I upper max (fun _ _ => ⟨rfl,rfl⟩) L,foldEnds I lower min (fun _ _ => ⟨rfl,rfl⟩) L⟩

def foldCover (g : ℚ → ℚ → ℚ) (L : List Q) (A : Q) :=
  ∀ x : ℚ, x ∈ I → ∀ ys : List ℚ, List.Forall₂ (fun y B => y ∈ B) ys L → ys.foldl g x ∈ A

lemma foldHull (f : Q → Q → Q) (g : ℚ → ℚ → ℚ) (e : ∀ X Y,
    (f X Y).fst = g X.fst Y.fst ∧ (f X Y).snd = g X.snd Y.snd)
    (k : ∀ X Y, covers g X Y (f X Y)) (L : List Q) :
    smallest (foldCover I g L) (L.foldl f I) := by
  constructor
  · intro x hx ys h
    induction h generalizing x I with
    | nil => exact hx
    | cons a _ ih => exact ih _ _ (k _ _ x hx _ a)
  · intro A h
    have points (p : Q → ℚ) (hp : ∀ X, p X ∈ X) :
        List.Forall₂ (fun y B => y ∈ B) (L.map p) L := by
      clear h
      induction L with
      | nil => exact .nil
      | cons X _ ih => exact .cons (hp X) ih
    rw [NonemptyInterval.le_def,(foldEnds I f g e L).1,(foldEnds I f g e L).2]
    exact ⟨(h _ (left I) _ (points (·.fst) left)).1,(h _ (right I) _ (points (·.snd) right)).2⟩

theorem proposition_1_1_36 (L : List Q) : smallest (foldCover I max L) (upperMany I L) ∧
    smallest (foldCover I min L) (lowerMany I L) :=
  ⟨foldHull I upper max (fun _ _ => ⟨rfl,rfl⟩) (fun X Y => (proposition_1_1_33 X Y).1.1) L,
   foldHull I lower min (fun _ _ => ⟨rfl,rfl⟩) (fun X Y => (proposition_1_1_33 X Y).2.1) L⟩

theorem example_1_1_37 : mag I = upper (upper I (opp I)) zeroI := by
  have h := I.fst_le_snd
  rw [p029_l31]
  simp only [mag,upper,opp,box,zeroI,pt,NonemptyInterval.pure]
  split_ifs <;> grind

theorem proposition_1_1_38 (L : List Q) :
    width (upperMany I L) ≤ (L.map width).foldl max (width I) ∧
    width (lowerMany I L) ≤ (L.map width).foldl max (width I) := by
  have mono (xs : List ℚ) (a b : ℚ) (h : a ≤ b) : xs.foldl max a ≤ xs.foldl max b := by
    induction xs generalizing a b with
    | nil => exact h
    | cons x _ ih => exact ih _ _ (max_le_max h le_rfl)
  induction L generalizing I with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons J L ih =>
    exact ⟨(ih (upper I J)).1.trans (mono _ _ _ (proposition_1_1_34 I J).1),
      (ih (lower I J)).2.trans (mono _ _ _ (proposition_1_1_34 I J).2)⟩

abbrev IntervalReciprocal := @recip
abbrev ReversedReciprocals := @p034_l06
abbrev ReciprocalHull := @proposition_1_1_21
abbrev IntervalWidth := @width
abbrev AddWidths := @proposition_1_1_23
abbrev OppositeWidth := @proposition_1_1_24
abbrev PositiveReciprocalWidth := @proposition_1_1_25
abbrev NegativeReciprocalWidth := @proposition_1_1_26
abbrev ProductWidth := @proposition_1_1_27
abbrev AbsoluteEndpoints := @p035_l16
abbrev IntervalMagnitude := @mag
abbrev AbsoluteHull := @proposition_1_1_29
abbrev WidthMonotone := @exercise_1_1_14_a
abbrev AbsoluteInclusion := @p035_l35
abbrev AbsoluteWidth := @proposition_1_1_30
abbrev UpperChoice := @upper
abbrev LowerChoice := @lower
abbrev NestedExtrema := @p035_l41
abbrev IntervalExtremaOrder := @proposition_1_1_32
abbrev IntervalExtremaHulls := @proposition_1_1_33
abbrev IntervalExtremaWidths := @proposition_1_1_34
abbrev ThousandExtrema := @p036_l10
abbrev FiniteIntervalMaximum := @upperMany
abbrev FiniteIntervalMinimum := @lowerMany
abbrev FoldExtremaEndpoints := @p036_l16
abbrev FiniteExtremaHulls := @proposition_1_1_36
abbrev MagnitudeAsTripleMaximum := @example_1_1_37
abbrev FiniteExtremaWidths := @proposition_1_1_38

end Bridger.RealAnalysisConstructive.Chapter01
