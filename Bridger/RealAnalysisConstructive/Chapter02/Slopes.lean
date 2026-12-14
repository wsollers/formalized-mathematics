import Bridger.RealAnalysisConstructive.Chapter02.Functions

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set

def Lower (f : ℝ → ℝ) (A B L : ℝ) :=
  ∀ ⦃x y⦄, A ≤ x → x ≤ y → y ≤ B → L*(y-x) ≤ f y-f x
def Upper (f : ℝ → ℝ) (A B K : ℝ) :=
  ∀ ⦃x y⦄, A ≤ x → x ≤ y → y ≤ B → f y-f x ≤ K*(y-x)
def leftLip (f : ℝ → ℝ) (A B : ℝ) := ∃ L, 0 < L ∧ Lower f A B L
def rightLip (f : ℝ → ℝ) (A B : ℝ) := ∃ K, 0 < K ∧ Upper f A B K
structure Bi (f : ℝ → ℝ) (A B L K : ℝ) : Prop where
  pos : 0 < L
  ord : L ≤ K
  lo : Lower f A B L
  hi : Upper f A B K
def twoSided (f : ℝ → ℝ) (A B : ℝ) := ∃ L K, Bi f A B L K

variable {f g : ℝ → ℝ} {A B L K M N x y : ℝ}

lemma Bi.top (h : Bi f A B L K) : 0 < K := h.pos.trans_le h.ord

lemma of_bounds (p : 0 < L) (o : L ≤ K)
    (h : ∀ x y, A ≤ x → x ≤ y → y ≤ B → L*(y-x) ≤ f y-f x ∧ f y-f x ≤ K*(y-x)) :
    Bi f A B L K :=
  ⟨p,o,fun x y a b c => (h x y a b c).1,fun x y a b c => (h x y a b c).2⟩

lemma factorBounds {u : ℝ} (o : x ≤ y) (l : L ≤ u) (k : u ≤ K)
    (e : f y-f x = u*(y-x)) :
    L*(y-x) ≤ f y-f x ∧ f y-f x ≤ K*(y-x) := by
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right l (sub_nonneg.mpr o),
    mul_le_mul_of_nonneg_right k (sub_nonneg.mpr o)⟩

theorem exercise_2_1_5 (h : leftLip f A B) :
    MonotoneOn f (Icc A B) ∧ StrictMonoOn f (Icc A B) ∧ InjOn f (Icc A B) := by
  obtain ⟨L,p,k⟩ := h
  have s : StrictMonoOn f (Icc A B) := fun _ a _ b t =>
    sub_pos.mp ((mul_pos p (sub_pos.mpr t)).trans_le (k a.1 t.le b.2))
  exact ⟨s.monotoneOn,s,s.injOn⟩

theorem Bi.strict (h : Bi f A B L K) : StrictMonoOn f (Icc A B) :=
  (exercise_2_1_5 ⟨L,h.pos,h.lo⟩).2.1

theorem exercise_2_1_9 (h : Bi f A B L K) (a : x ∈ Icc A B) (b : y ∈ Icc A B) :
    |f y-f x| ≤ K*|y-x| := by
  have aux : ∀ s ∈ Icc A B, ∀ t ∈ Icc A B, s ≤ t → |f t-f s| ≤ K*|t-s| := by
    intro s i t j o
    rw [abs_of_nonneg (sub_nonneg.mpr (h.strict.monotoneOn i j o)),
      abs_of_nonneg (sub_nonneg.mpr o)]
    exact h.hi i.1 o j.2
  by_contra k
  have u : ¬ x ≤ y := fun e => k (aux _ a _ b e)
  have v : ¬ y ≤ x := fun e => k (by rw [abs_sub_comm,abs_sub_comm y]; exact aux _ b _ a e)
  exact v (le_of_not_ge u)

theorem p090_l11 (h : Bi f A B L K) (a : x ∈ Icc A B) (b : y ∈ Icc A B)
    {δ : ℝ} (w : |y-x| ≤ δ) : f y-f x ≤ K*δ :=
  (le_abs_self _).trans ((exercise_2_1_9 h a b).trans (mul_le_mul_of_nonneg_left w h.top.le))

theorem exercise_2_1_6 (h : Bi f A B L K) (a : A ≤ x) (t : x < y) (b : y ≤ B) :
    (f y-f x)/(y-x) ∈ Icc L K :=
  ⟨(le_div_iff₀ (sub_pos.mpr t)).mpr (h.lo a t.le b),
   (div_le_iff₀ (sub_pos.mpr t)).mpr (h.hi a t.le b)⟩

lemma cubicFactor (a : A ≤ x) (t : x ≤ y) (b : y ≤ B) (p : 0 ≤ A) :
    3*A^2 ≤ y^2+x*y+x^2 ∧ y^2+x*y+x^2 ≤ 3*B^2 := by
  have ax := a.trans t
  have by' := t.trans b
  have xp := p.trans a
  have yp := xp.trans t
  have bp := yp.trans b
  constructor
  · nlinarith [mul_self_le_mul_self p ax,mul_self_le_mul_self p a,mul_le_mul a ax p xp]
  · nlinarith [mul_self_le_mul_self yp b,mul_self_le_mul_self xp by',mul_le_mul by' b yp bp]

theorem p089_l51 (p : 0 < L) (l : L ≤ 2) (k : 14 ≤ K) :
    Bi (fun x => x^3+2*x+1) 0 2 L K := by
  apply of_bounds p (by linarith)
  intro x y a t b
  obtain ⟨u,v⟩ := cubicFactor a t b le_rfl
  exact factorBounds (f := fun x => x^3+2*x+1) (u := y^2+x*y+x^2+2)
    t (by linarith) (by linarith) (by ring)

theorem p090_l06 : Bi (fun x => x^3+2*x+1) 0 2 2 14 ∧
    Bi (fun x => x^3+2*x+1) 0 2 (3/2) 15 :=
  ⟨p089_l51 (by norm_num) le_rfl le_rfl, p089_l51 (by norm_num) (by norm_num) (by norm_num)⟩

theorem exercise_2_1_1 : Bi (fun x => 2*x^2-3*x+4) 1 3 1 9 := by
  apply of_bounds (by norm_num) (by norm_num)
  intro x y a t b
  exact factorBounds (f := fun x => 2*x^2-3*x+4) (u := 2*(x+y)-3)
    t (by linarith) (by linarith) (by ring)

theorem exercise_2_1_2 (p : 0 < A) (e : A ≤ B) :
    Bi (fun x => x^2) A B (2*A) (2*B) ∧ Bi (fun x => x^3) A B (3*A^2) (3*B^2) := by
  constructor
  · apply of_bounds (by positivity) (by linarith)
    intro x y a t b
    exact factorBounds (f := fun x => x^2) (u := x+y) t (by linarith) (by linarith) (by ring)
  · apply of_bounds (by positivity) (by nlinarith [mul_self_le_mul_self p.le e])
    intro x y a t b
    obtain ⟨u,v⟩ := cubicFactor a t b p.le
    exact factorBounds (f := fun x => x^3) t u v (by ring)

theorem exercise_2_1_3_counterexample (f : ℝ → ℝ) : leftLip f 0 0 := by
  refine ⟨1,one_pos,?_⟩
  intro x y a b c; have : x = y := by linarith
  rw [this]; simp

lemma tiny {d : ℝ} (hd : 0 < d) (p : 0 < L) :
    ∃ t, 0 < t ∧ t ≤ d ∧ t < L ∧ t^2 < L := by
  let t := min d (min (L/2) 1)
  have ht : 0 < t := by unfold t; positivity
  have a : t ≤ L/2 := (min_le_right _ _).trans (min_le_left _ _)
  have b : t ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨t,ht,min_le_left _ _,by linarith,by nlinarith⟩

theorem exercise_2_1_3_corrected (a : A ≤ 0) (b : 0 ≤ B) (o : A < B) :
    ¬ leftLip (fun x => x^2) A B ∧ ¬ leftLip (fun x => x^3) A B := by
  constructor <;> rintro ⟨L,p,k⟩ <;> rcases lt_or_eq_of_le b with h|h
  · obtain ⟨t,u,v,w,_⟩ := tiny h p
    nlinarith [k a u.le v]
  · obtain ⟨t,u,v,_,_⟩ := tiny (show 0 < -A by linarith) p
    nlinarith [k (show A ≤ -t by linarith) (by linarith) b]
  · obtain ⟨t,u,v,_,w⟩ := tiny h p
    nlinarith [k a u.le v,mul_lt_mul_of_pos_right w u]
  · obtain ⟨t,u,v,_,w⟩ := tiny (show 0 < -A by linarith) p
    nlinarith [k (show A ≤ -t by linarith) (by linarith) b,mul_lt_mul_of_pos_right w u]

lemma cubicUpper {R : ℝ} (a : -R ≤ A) (b : B ≤ R) (p : 0 ≤ R) :
    Upper (fun x => x^3) A B (3*R^2) := by
  intro x y h t k
  have u : x^2 ≤ R^2 := sq_le_sq.mpr (by rw [abs_of_nonneg p]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have v : y^2 ≤ R^2 := sq_le_sq.mpr (by rw [abs_of_nonneg p]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
  nlinarith [mul_le_mul_of_nonneg_right
    (show y^2+x*y+x^2 ≤ 3*R^2 by nlinarith [sq_nonneg (x-y)]) (sub_nonneg.mpr t)]

theorem exercise_2_1_3_right (A B : ℝ) :
    rightLip (fun x => x^2) A B ∧ rightLip (fun x => x^3) A B := by
  let R := |A|+|B|+1
  have p : 0 < R := by unfold R; positivity
  have a : -R ≤ A := by unfold R; linarith [neg_le_abs A,abs_nonneg B]
  have b : B ≤ R := by unfold R; linarith [le_abs_self B,abs_nonneg A]
  refine ⟨⟨2*R,by positivity,?_⟩,3*R^2,by positivity,cubicUpper a b p.le⟩
  intro x y h t k
  nlinarith [mul_le_mul_of_nonneg_right (show x+y ≤ 2*R by linarith) (sub_nonneg.mpr t)]

theorem exercise_2_1_4 (p : 0 < A) :
    Bi (fun x => x^2/(1+x)) A B (A/(1+A)) 1 := by
  apply of_bounds (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  intro x y a t b
  have u := p.trans_le a
  have v := u.trans_le t
  refine factorBounds (f := fun x => x^2/(1+x)) (u := 1-1/((1+x)*(1+y))) t ?_ ?_ ?_
  · rw [le_sub_comm,show 1-A/(1+A) = 1/(1+A) by field_simp <;> ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos u v])
  · exact sub_le_self _ (by positivity)
  · field_simp <;> ring

theorem exercise_2_1_7 : Bi (fun x => 7-30*x+33*x^2-4*x^3) 1 (3/2) 9 57 := by
  apply of_bounds (by norm_num) (by norm_num)
  intro x y a t b
  obtain ⟨u,v⟩ := cubicFactor a t b (by norm_num)
  exact factorBounds (f := fun x => 7-30*x+33*x^2-4*x^3)
    (u := -30+33*(x+y)-4*((x+y)^2-x*y)) t (by nlinarith) (by nlinarith) (by ring)

theorem exercise_2_1_8_a (h : Bi f A B L K) (i : Bi g A B M N) {r : ℝ} (p : 0 < r) :
    Bi (fun x => f x + g x) A B (L+M) (K+N) ∧ Bi (fun x => r*f x) A B (r*L) (r*K) := by
  constructor
  · apply of_bounds (add_pos h.pos i.pos) (add_le_add h.ord i.ord)
    intro x y a t b
    constructor <;> linarith [h.lo a t b,h.hi a t b,i.lo a t b,i.hi a t b]
  · apply of_bounds (mul_pos p h.pos) (mul_le_mul_of_nonneg_left h.ord p.le)
    intro x y a t b
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (h.lo a t b) p.le,
      mul_le_mul_of_nonneg_left (h.hi a t b) p.le]

theorem exercise_2_1_8_b_counterexample :
    ∃ f g : ℝ → ℝ, Bi f 0 1 1 1 ∧ Bi g 0 1 1 1 ∧ ¬ leftLip (f ∘ g) 0 1 := by
  refine ⟨fun x => min x 1,fun x => x+2,?_,?_,?_⟩
  · apply of_bounds one_pos le_rfl
    intro x y l o r
    rw [min_eq_left r,min_eq_left (o.trans r),one_mul]; exact ⟨le_rfl,le_rfl⟩
  · apply of_bounds one_pos le_rfl
    intro x y l o r
    constructor <;> linarith
  · rintro ⟨L,p,h⟩
    have q := h le_rfl zero_le_one le_rfl
    norm_num [Function.comp] at q
    linarith

theorem exercise_2_1_8_b_corrected (h : Bi f A B L K) (i : Bi g A B M N)
    (d : MapsTo g (Icc A B) (Icc A B)) : Bi (f ∘ g) A B (L*M) (K*N) := by
  apply of_bounds (mul_pos h.pos i.pos) (mul_le_mul h.ord i.ord i.pos.le h.top.le)
  intro x y a t b
  have X : x ∈ Icc A B := ⟨a,t.trans b⟩
  have Y : y ∈ Icc A B := ⟨a.trans t,b⟩
  have e := i.strict.monotoneOn X Y t
  rw [mul_assoc,mul_assoc K]
  exact ⟨(mul_le_mul_of_nonneg_left (i.lo a t b) h.pos.le).trans (h.lo (d X).1 e (d Y).2),
    (h.hi (d X).1 e (d Y).2).trans (mul_le_mul_of_nonneg_left (i.hi a t b) h.top.le)⟩

theorem exercise_2_1_8_c (h : Bi f A B L K) (i : Bi g A B M N) (o : A ≤ B)
    {s t u v : ℝ} (p : 0 < s) (q : 0 < u)
    (F : MapsTo f (Icc A B) (Icc s t)) (G : MapsTo g (Icc A B) (Icc u v)) :
    Bi (fun x => f x*g x) A B (u*L+s*M) (v*K+t*N) := by
  have st := (F (left_mem_Icc.mpr o)).1.trans (F (left_mem_Icc.mpr o)).2
  have uv := (G (left_mem_Icc.mpr o)).1.trans (G (left_mem_Icc.mpr o)).2
  apply of_bounds (add_pos (mul_pos q h.pos) (mul_pos p i.pos))
    (add_le_add (mul_le_mul uv h.ord h.pos.le (q.le.trans uv)) (mul_le_mul st i.ord i.pos.le (p.le.trans st)))
  intro x y a e b
  obtain ⟨fx,xt⟩ := F (show x ∈ Icc A B from ⟨a,e.trans b⟩)
  obtain ⟨gy,yv⟩ := G (show y ∈ Icc A B from ⟨a.trans e,b⟩)
  have dl := mul_nonneg h.pos.le (sub_nonneg.mpr e)
  have dm := mul_nonneg i.pos.le (sub_nonneg.mpr e)
  constructor
  · nlinarith [mul_le_mul gy (h.lo a e b) dl (q.le.trans gy),
      mul_le_mul fx (i.lo a e b) dm (p.le.trans fx)]
  · nlinarith [mul_le_mul yv (h.hi a e b) (dl.trans (h.lo a e b)) (q.le.trans uv),
      mul_le_mul xt (i.hi a e b) (dm.trans (i.lo a e b)) (p.le.trans st)]

abbrev LeftCondition := @leftLip
abbrev RightCondition := @rightLip
abbrev SlopeCertificate := @Bi
abbrev BothConditions := @twoSided
abbrev CubicBounds := @p089_l51
abbrev TwoSlopePairs := @p090_l06
abbrev IncreasingRule := @Bi.strict
abbrev RadiusBound := @p090_l11
abbrev QuadraticSlopes := @exercise_2_1_1
abbrev SquareCubeSlopes := @exercise_2_1_2
abbrev SingletonSlopes := @exercise_2_1_3_counterexample
abbrev VanishingSecants := @exercise_2_1_3_corrected
abbrev FiniteUpperSlopes := @exercise_2_1_3_right
abbrev QuotientSecants := @exercise_2_1_4
abbrev LeftCancellation := @exercise_2_1_5
abbrev SecantRange := @exercise_2_1_6
abbrev SignedCubic := @exercise_2_1_7
abbrev LinearCombinations := @exercise_2_1_8_a
abbrev CompositionOutsideRange := @exercise_2_1_8_b_counterexample
abbrev ComposedSlopes := @exercise_2_1_8_b_corrected
abbrev ProductSlopes := @exercise_2_1_8_c
abbrev AbsoluteEstimate := @exercise_2_1_9

end
end Bridger.RealAnalysisConstructive.Chapter02
