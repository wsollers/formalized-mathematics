import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
Partitions of an interval, their Darboux and sample sums, and the lower and
upper integrals. One lemma drives the chapter: cutting a partition at a point
can only improve both sums, and changes a fine partition very little.
-/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03.Darboux
open Set Filter
open scoped Topology
variable {a b c d x y m M v δ ε : ℝ} {f g : ℝ → ℝ}

inductive Part : ℝ → ℝ → Type
  | point (x : ℝ) : Part x x
  | cell {x y : ℝ} (h : x < y) : Part x y
  | join {x y z : ℝ} (p : Part x y) (q : Part y z) : Part x z

theorem Part.le (p : Part a b) : a ≤ b := by
  induction p with
  | point => exact le_rfl
  | cell h => exact h.le
  | join _ _ l r => exact l.trans r

def single (h : a ≤ b) : Part a b :=
  if e : a = b then e ▸ Part.point a else .cell (lt_of_le_of_ne h e)

def Part.all : {a b : ℝ} → Part a b → (ℝ → ℝ → Prop) → Prop
  | _, _, .point _, _ => True
  | x, y, .cell _, r => r x y
  | _, _, .join p q, r => p.all r ∧ q.all r

def Part.sum : {a b : ℝ} → Part a b → (ℝ → ℝ → ℝ) → ℝ
  | _, _, .point _, _ => 0
  | x, y, .cell _, w => w x y * (y-x)
  | _, _, .join p q, w => p.sum w + q.sum w

def lo (f : ℝ → ℝ) (x y : ℝ) := sInf (f '' Icc x y)
def hi (f : ℝ → ℝ) (x y : ℝ) := sSup (f '' Icc x y)
def Part.L (p : Part a b) (f : ℝ → ℝ) := p.sum (lo f)
def Part.U (p : Part a b) (f : ℝ → ℝ) := p.sum (hi f)
def Part.fine (p : Part a b) (δ : ℝ) := p.all fun x y => y-x < δ
def Bounds (f : ℝ → ℝ) (a b m M : ℝ) := ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M
def Bd (f : ℝ → ℝ) (a b : ℝ) := ∃ m M, Bounds f a b m M
def lower (f : ℝ → ℝ) (a b : ℝ) := sSup (range fun p : Part a b => p.L f)
def upper (f : ℝ → ℝ) (a b : ℝ) := sInf (range fun p : Part a b => p.U f)

@[simp] theorem Part.joinL (p : Part a b) (q : Part b c) : (p.join q).L f = p.L f + q.L f := rfl
@[simp] theorem Part.joinU (p : Part a b) (q : Part b c) : (p.join q).U f = p.U f + q.U f := rfl

/-! ### Bounds on cells -/

theorem Bounds.sub (h : Bounds f a b m M) (l : a ≤ x) (r : y ≤ b) : Bounds f x y m M :=
  fun t k => h t ⟨l.trans k.1,k.2.trans r⟩

theorem Bd.sub (h : Bd f a b) (l : a ≤ x) (r : y ≤ b) : Bd f x y :=
  h.imp fun _ => Exists.imp fun _ w => w.sub l r

theorem Bounds.extrema (h : Bounds f a b m M) (e : a ≤ b) : m ≤ lo f a b ∧ hi f a b ≤ M :=
  ⟨le_csInf ((nonempty_Icc.mpr e).image f) (forall_mem_image.mpr fun x k => (h x k).1),
    csSup_le ((nonempty_Icc.mpr e).image f) (forall_mem_image.mpr fun x k => (h x k).2)⟩

theorem Bd.localBounds (h : Bd f a b) : Bounds f a b (lo f a b) (hi f a b) := by
  obtain ⟨m,M,h⟩ := h
  exact fun x k => ⟨csInf_le ⟨m,forall_mem_image.mpr fun y j => (h y j).1⟩ (mem_image_of_mem f k),
    le_csSup ⟨M,forall_mem_image.mpr fun y j => (h y j).2⟩ (mem_image_of_mem f k)⟩

theorem Bd.gap (h : Bd f a b) (e : a ≤ b) : lo f a b ≤ hi f a b :=
  let k := h.localBounds a (left_mem_Icc.mpr e); k.1.trans k.2

theorem Bounds.span (h : Bounds f a b m M) (e : a ≤ b) : m ≤ M :=
  let k := h a (left_mem_Icc.mpr e); k.1.trans k.2

theorem Bd.join (l : Bd f a b) (r : Bd f b c) : Bd f a c := by
  obtain ⟨m,M,l⟩ := l
  obtain ⟨n,N,r⟩ := r
  refine ⟨min m n,max M N,fun t k => ?_⟩
  rcases le_total t b with i|i
  · exact ⟨(min_le_left _ _).trans (l t ⟨k.1,i⟩).1,(l t ⟨k.1,i⟩).2.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (r t ⟨i,k.2⟩).1,(r t ⟨i,k.2⟩).2.trans (le_max_right _ _)⟩

/-! ### Cellwise arguments -/

theorem Part.imp (p : Part a b) {r s : ℝ → ℝ → Prop}
    (h : p.all r) (w : ∀ x y, a ≤ x → x < y → y ≤ b → r x y → s x y) : p.all s := by
  induction p with
  | point => trivial
  | cell e => exact w _ _ le_rfl e le_rfl h
  | join p q i j =>
    exact ⟨i h.1 fun x y l e k => w x y l e (k.trans q.le),
      j h.2 fun x y l => w x y (p.le.trans l)⟩

theorem Part.trivially (p : Part a b) : p.all fun _ _ => True := by
  induction p with
  | point => trivial
  | cell => trivial
  | join _ _ i j => exact ⟨i,j⟩

theorem Part.test (p : Part a b) {r : ℝ → ℝ → Prop}
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → r x y) : p.all r :=
  p.imp p.trivially fun x y l e k _ => h x y l e k

theorem Part.mono (p : Part a b) {v w : ℝ → ℝ → ℝ}
    (h : p.all fun x y => v x y ≤ w x y) : p.sum v ≤ p.sum w := by
  induction p with
  | point => exact le_rfl
  | cell e => exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr e.le)
  | join _ _ i j => exact add_le_add (i h.1) (j h.2)

theorem Part.level (p : Part a b) (k : ℝ) : p.sum (fun _ _ => k) = k*(b-a) := by
  induction p with
  | point => simp [Part.sum]
  | cell => rfl
  | join _ _ i j => rw [Part.sum,i,j]; ring

theorem gapSum (p : Part a b) :
    p.sum (fun _ _ => 1) = b-a ∧ p.U f - p.L f = p.sum (fun x y => hi f x y - lo f x y) := by
  refine ⟨(p.level 1).trans (one_mul _),?_⟩
  induction p with
  | point => simp [Part.U,Part.L,Part.sum]
  | cell => simp only [Part.U,Part.L,Part.sum]; ring
  | join _ _ i j => rw [Part.joinU,Part.joinL,Part.sum,← i,← j]; ring

theorem sumBounds (h : Bounds f a b m M) (p : Part a b) :
    m*(b-a) ≤ p.L f ∧ p.L f ≤ p.U f ∧ p.U f ≤ M*(b-a) := by
  rw [← p.level m,← p.level M]
  exact ⟨p.mono (p.test fun x y l e r => ((h.sub l r).extrema e.le).1),
    p.mono (p.test fun x y l e r => Bd.gap ⟨m,M,h.sub l r⟩ e.le),
    p.mono (p.test fun x y l e r => ((h.sub l r).extrema e.le).2)⟩

/-! ### Cutting a partition -/

theorem Part.cut (p : Part a b) (h : Bounds f a b m M) (l : a ≤ c) (r : c ≤ b) :
    ∃ (q : Part a c) (s : Part c b), p.L f ≤ q.L f + s.L f ∧ q.U f + s.U f ≤ p.U f ∧
      ∀ δ, 0 ≤ δ → p.fine δ → q.fine δ ∧ s.fine δ ∧
        q.L f + s.L f ≤ p.L f + (M-m)*δ ∧ p.U f ≤ q.U f + s.U f + (M-m)*δ := by
  have W := sub_nonneg.mpr (h.span p.le)
  induction p with
  | point x =>
    obtain rfl := le_antisymm l r
    refine ⟨.point _,.point _,by simp [Part.L,Part.sum],by simp [Part.U,Part.sum],
      fun δ k _ => ⟨trivial,trivial,?_,?_⟩⟩ <;>
      simpa [Part.L,Part.U,Part.sum] using mul_nonneg W k
  | @cell x z e =>
    rcases l.eq_or_lt with rfl|l
    · refine ⟨.point _,.cell e,by simp [Part.L,Part.sum],by simp [Part.U,Part.sum],
        fun δ k t => ⟨trivial,t,?_,?_⟩⟩ <;>
        simpa [Part.L,Part.U,Part.sum] using mul_nonneg W k
    rcases r.eq_or_lt with rfl|r
    · refine ⟨.cell e,.point _,by simp [Part.L,Part.sum],by simp [Part.U,Part.sum],
        fun δ k t => ⟨t,trivial,?_,?_⟩⟩ <;>
        simpa [Part.L,Part.U,Part.sum] using mul_nonneg W k
    have B := Bd.localBounds ⟨m,M,h⟩
    have E := h.extrema e.le
    have s := (B.sub le_rfl r.le).extrema l.le
    have t := (B.sub l.le le_rfl).extrema r.le
    have i := (h.sub le_rfl r.le).extrema l.le
    have j := (h.sub l.le le_rfl).extrema r.le
    have i' := Bd.gap ⟨m,M,h.sub le_rfl r.le⟩ l.le
    have j' := Bd.gap ⟨m,M,h.sub l.le le_rfl⟩ r.le
    have u := sub_pos.mpr l
    have v := sub_pos.mpr r
    refine ⟨.cell l,.cell r,?_,?_,fun δ k t => ⟨?_,?_,?_,?_⟩⟩
    · change lo f x z*(z-x) ≤ lo f x c*(c-x)+lo f c z*(z-c)
      nlinarith
    · change hi f x c*(c-x)+hi f c z*(z-c) ≤ hi f x z*(z-x)
      nlinarith
    · change c-x < δ; linarith [show z-x < δ from t]
    · change z-c < δ; linarith [show z-x < δ from t]
    · change lo f x c*(c-x)+lo f c z*(z-c) ≤ lo f x z*(z-x)+(M-m)*δ
      nlinarith [mul_le_mul_of_nonneg_left (show z-x ≤ δ from le_of_lt t) W]
    · change hi f x z*(z-x) ≤ hi f x c*(c-x)+hi f c z*(z-c)+(M-m)*δ
      nlinarith [mul_le_mul_of_nonneg_left (show z-x ≤ δ from le_of_lt t) W]
  | @join x y z p₁ p₂ i j =>
    rcases le_total c y with k|k
    · obtain ⟨q,s,A,B,C⟩ := i (h.sub le_rfl p₂.le) l k
      refine ⟨q,s.join p₂,by simp only [joinL]; linarith,by simp only [joinU]; linarith,
        fun δ n t => ?_⟩
      obtain ⟨t₁,t₂,D,E⟩ := C δ n t.1
      exact ⟨t₁,⟨t₂,t.2⟩,by simp only [joinL]; linarith,by simp only [joinU]; linarith⟩
    · obtain ⟨q,s,A,B,C⟩ := j (h.sub p₁.le le_rfl) k r
      refine ⟨p₁.join q,s,by simp only [joinL]; linarith,by simp only [joinU]; linarith,
        fun δ n t => ?_⟩
      obtain ⟨t₁,t₂,D,E⟩ := C δ n t.2
      exact ⟨⟨t.1,t₁⟩,t₂,by simp only [joinL]; linarith,by simp only [joinU]; linarith⟩

theorem Part.combine (p q : Part a b) (h : Bounds f a b m M) :
    ∃ r : Part a b, p.L f ≤ r.L f ∧ r.U f ≤ q.U f := by
  induction p with
  | point x => exact ⟨q,by simpa [Part.L,Part.sum] using (sumBounds h q).1,le_rfl⟩
  | cell e => exact ⟨q,(sumBounds (Bd.localBounds ⟨m,M,h⟩) q).1,le_rfl⟩
  | join p₁ p₂ i j =>
    obtain ⟨s,t,_,B,_⟩ := q.cut h p₁.le p₂.le
    obtain ⟨u,A,C⟩ := i s (h.sub le_rfl p₂.le)
    obtain ⟨v,D,E⟩ := j t (h.sub p₁.le le_rfl)
    exact ⟨u.join v,add_le_add A D,(add_le_add C E).trans B⟩

theorem Part.approximate (p : Part a b) (h : Bounds f a b m M) :
    ∃ C, 0 ≤ C ∧ ∀ δ, 0 ≤ δ → ∀ q : Part a b, q.fine δ →
      p.L f - C*δ ≤ q.L f ∧ q.U f ≤ p.U f + C*δ := by
  induction p with
  | point x =>
    refine ⟨0,le_rfl,fun δ _ q _ => ?_⟩
    have k := sumBounds h q
    simp only [sub_self,mul_zero] at k
    simpa [Part.L,Part.U,Part.sum] using And.intro k.1 k.2.2
  | cell e =>
    refine ⟨0,le_rfl,fun δ _ q _ => ?_⟩
    have k := sumBounds (Bd.localBounds ⟨m,M,h⟩) q
    simpa [Part.L,Part.U,Part.sum] using And.intro k.1 k.2.2
  | join p₁ p₂ i j =>
    obtain ⟨C,c,i⟩ := i (h.sub le_rfl p₂.le)
    obtain ⟨D,d,j⟩ := j (h.sub p₁.le le_rfl)
    have W := sub_nonneg.mpr (h.span (p₁.le.trans p₂.le))
    refine ⟨C+D+(M-m),by positivity,fun δ k q n => ?_⟩
    obtain ⟨s,t,_,_,E⟩ := q.cut h p₁.le p₂.le
    obtain ⟨k₁,k₂,A,B⟩ := E δ k n
    have u := i δ k s k₁
    have v := j δ k t k₂
    simp only [joinL,joinU]
    constructor <;> linarith [u.1,u.2,v.1,v.2]

/-! ### Lower and upper integrals -/

theorem crossOrder (p q : Part a b) (h : Bd f a b) : p.L f ≤ q.U f := by
  obtain ⟨m,M,h⟩ := h
  obtain ⟨r,i,j⟩ := p.combine q h
  exact i.trans ((sumBounds h r).2.1.trans j)

theorem sumsBounded (h : Bd f a b) :
    BddAbove (range fun p : Part a b => p.L f) ∧ BddBelow (range fun p : Part a b => p.U f) ∧
    BddBelow (range fun p : Part a b => p.L f) ∧
    BddAbove (range fun p : Part a b => p.U f) := by
  obtain ⟨m,M,h⟩ := h
  refine ⟨⟨M*(b-a),?_⟩,⟨m*(b-a),?_⟩,⟨m*(b-a),?_⟩,⟨M*(b-a),?_⟩⟩ <;> rintro _ ⟨p,rfl⟩ <;>
    obtain ⟨i,j,k⟩ := sumBounds h p
  exacts [j.trans k,i.trans j,i,k]

theorem Bd.inside (h : Bd f a b) (p : Part a b) :
    p.L f ≤ lower f a b ∧ upper f a b ≤ p.U f :=
  ⟨le_csSup (sumsBounded h).1 ⟨p,rfl⟩,csInf_le (sumsBounded h).2.1 ⟨p,rfl⟩⟩

theorem lower_le (e : a ≤ b) (h : ∀ p : Part a b, p.L f ≤ v) : lower f a b ≤ v :=
  csSup_le ⟨_,single e,rfl⟩ (forall_mem_range.mpr h)

theorem le_upper (e : a ≤ b) (h : ∀ p : Part a b, v ≤ p.U f) : v ≤ upper f a b :=
  le_csInf ⟨_,single e,rfl⟩ (forall_mem_range.mpr h)

theorem Bd.order (h : Bd f a b) (e : a ≤ b) : lower f a b ≤ upper f a b :=
  lower_le e fun p => le_upper e fun q => crossOrder p q h

theorem boundsOrder (h : Bounds f a b m M) (e : a ≤ b) :
    m*(b-a) ≤ lower f a b ∧ lower f a b ≤ upper f a b ∧ upper f a b ≤ M*(b-a) :=
  have k : Bd f a b := ⟨m,M,h⟩
  have s := sumBounds h (single e)
  ⟨s.1.trans (k.inside _).1,k.order e,(k.inside _).2.trans s.2.2⟩

theorem bothAdditive (i : a ≤ b) (j : b ≤ c) (h : Bd f a c) :
    lower f a c = lower f a b + lower f b c ∧
    upper f a c = upper f a b + upper f b c := by
  have l := h.sub le_rfl j
  have r := h.sub i le_rfl
  obtain ⟨m,M,k⟩ := id h
  constructor <;> apply le_antisymm
  · refine lower_le (i.trans j) fun p => ?_
    obtain ⟨q,s,A,_⟩ := p.cut k i j
    exact A.trans (add_le_add (l.inside q).1 (r.inside s).1)
  · rw [← le_sub_iff_add_le]
    refine lower_le i fun q => ?_
    rw [le_sub_comm]
    refine lower_le j fun s => ?_
    linarith [(h.inside (q.join s)).1,Part.joinL (f := f) q s]
  · rw [← sub_le_iff_le_add]
    refine le_upper i fun q => ?_
    rw [sub_le_comm]
    refine le_upper j fun s => ?_
    linarith [(h.inside (q.join s)).2,Part.joinU (f := f) q s]
  · refine le_upper (i.trans j) fun p => ?_
    obtain ⟨q,s,_,B,_⟩ := p.cut k i j
    exact (add_le_add (l.inside q).2 (r.inside s).2).trans B

theorem smallProduct (K : ℝ) (h : 0 < ε) : ∃ d : ℝ, 0 < d ∧ K*d < ε := by
  refine ⟨ε/(|K|+1),by positivity,?_⟩
  rw [mul_div_assoc',div_lt_iff₀ (by positivity)]
  nlinarith [le_abs_self K]

theorem Bd.mesh (h : Bd f a b) (e : a ≤ b) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d →
      lower f a b - ε < p.L f ∧ p.U f < upper f a b + ε := by
  obtain ⟨_,⟨p,rfl⟩,i⟩ := exists_lt_of_lt_csSup (s := range fun p : Part a b => p.L f)
    ⟨_,single e,rfl⟩ (show lower f a b - ε/2 < lower f a b by linarith)
  obtain ⟨_,⟨q,rfl⟩,j⟩ := exists_lt_of_csInf_lt (s := range fun p : Part a b => p.U f)
    ⟨_,single e,rfl⟩ (show upper f a b < upper f a b + ε/2 by linarith)
  obtain ⟨m,M,h⟩ := h
  obtain ⟨C,hC,H⟩ := p.approximate h
  obtain ⟨D,hD,K⟩ := q.approximate h
  obtain ⟨d,k,w⟩ := smallProduct (C+D) (half_pos u)
  refine ⟨d,k,fun r t => ?_⟩
  have s := (H d k.le r t).1
  have z := (K d k.le r t).2
  have n := mul_nonneg hC k.le
  have o := mul_nonneg hD k.le
  simp only at i j
  constructor <;> linarith

/-! ### Uniform partitions -/

def Grid (p : Part a b) (n : ℕ) (d : ℝ) :=
  p.all (fun x y => y-x = d) ∧
  ∀ w, p.sum w = ∑ i ∈ Finset.range n, w (a+i*d) (a+(i+1:ℝ)*d) * d

private theorem gridTo (hd : 0 < d) (n : ℕ) : ∀ c, c = a+n*d → ∃ p : Part a c, Grid p n d := by
  induction n with
  | zero =>
    intro c e
    obtain rfl : c = a := by simpa using e
    exact ⟨.point c,trivial,fun w => by simp [Part.sum]⟩
  | succ n ih =>
    intro c e
    obtain ⟨p,h,w⟩ := ih _ rfl
    have t : c-(a+n*d) = d := by rw [e]; push_cast; ring
    have l : a+n*d < c := by linarith
    refine ⟨p.join (.cell l),⟨h,t⟩,fun v => ?_⟩
    rw [Part.sum,w,Finset.sum_range_succ]
    congr 1
    change v _ c*(c-(a+n*d)) = _
    rw [t,e]; push_cast; rfl

theorem grid (e : a < b) (n : ℕ) (hn : 0 < n) :
    ∃ p : Part a b, Grid p n ((b-a)/n) := by
  have k : (0:ℝ) < n := Nat.cast_pos.mpr hn
  exact gridTo (div_pos (sub_pos.mpr e) k) n b (by field_simp; ring)

theorem smallGrid (e : a ≤ b) (h : 0 < δ) : ∃ p : Part a b, p.fine δ := by
  rcases e.eq_or_lt with rfl|e
  · exact ⟨.point a,trivial⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have k : (0:ℝ) < n := (div_pos (sub_pos.mpr e) h).trans hn
  obtain ⟨p,w,_⟩ := grid e n (Nat.cast_pos.mp k)
  refine ⟨p,p.imp w fun x y _ _ _ t => ?_⟩
  rw [t,div_lt_iff₀ k,mul_comm]
  exact (div_lt_iff₀ h).mp hn

/-! ### Sample sums -/

def Part.tag : {a b : ℝ} → Part a b → (ℝ → ℝ) → ℝ → Prop
  | _, _, .point _, _, v => v = 0
  | x, y, .cell _, f, v => ∃ t ∈ Icc x y, v = f t * (y-x)
  | _, _, .join p q, f, v => ∃ r s, p.tag f r ∧ q.tag f s ∧ v = r+s

theorem Part.sample (p : Part a b) (f : ℝ → ℝ) : p.tag f (p.sum fun _ y => f y) := by
  induction p with
  | point => rfl
  | cell h => exact ⟨_,right_mem_Icc.mpr h.le,rfl⟩
  | join _ _ i j => exact ⟨_,_,i,j,rfl⟩

theorem Part.sandwich (p : Part a b) (h : Bd f a b) (w : p.tag f v) :
    p.L f ≤ v ∧ v ≤ p.U f := by
  induction p generalizing v with
  | point => rw [show v = 0 from w]; exact ⟨le_rfl,le_rfl⟩
  | cell e =>
    obtain ⟨t,k,rfl⟩ := w
    have B := h.localBounds t k
    exact ⟨mul_le_mul_of_nonneg_right B.1 (sub_nonneg.mpr e.le),
      mul_le_mul_of_nonneg_right B.2 (sub_nonneg.mpr e.le)⟩
  | join p q i j =>
    obtain ⟨r,s,k,l,rfl⟩ := w
    have A := i (h.sub le_rfl q.le) k
    have B := j (h.sub p.le le_rfl) l
    exact ⟨add_le_add A.1 B.1,add_le_add A.2 B.2⟩

theorem Part.extremeTags (p : Part a b) (h : Bd f a b) (e : 0 < ε) :
    ∃ r s, p.tag f r ∧ p.tag f s ∧ r < p.L f + ε ∧ p.U f - ε < s := by
  induction p generalizing ε with
  | point => exact ⟨0,0,rfl,rfl,by simpa [Part.L,Part.sum],by simpa [Part.U,Part.sum]⟩
  | @cell x y k =>
    have u := sub_pos.mpr k
    have n := (nonempty_Icc.mpr k.le).image f
    obtain ⟨_,⟨s,hs,rfl⟩,i⟩ := exists_lt_of_csInf_lt n
      (show lo f x y < lo f x y + ε/(y-x) by linarith [div_pos e u])
    obtain ⟨_,⟨t,ht,rfl⟩,j⟩ := exists_lt_of_lt_csSup n
      (show hi f x y - ε/(y-x) < hi f x y by linarith [div_pos e u])
    refine ⟨_,_,⟨s,hs,rfl⟩,⟨t,ht,rfl⟩,?_,?_⟩
    · change _ < lo f x y*(y-x)+ε
      have := mul_lt_mul_of_pos_right i u
      rwa [add_mul,div_mul_cancel₀ _ u.ne'] at this
    · change hi f x y*(y-x)-ε < _
      have := mul_lt_mul_of_pos_right j u
      rwa [sub_mul,div_mul_cancel₀ _ u.ne'] at this
  | join p q i j =>
    obtain ⟨r,s,A,B,C,D⟩ := i (h.sub le_rfl q.le) (half_pos e)
    obtain ⟨t,u,E,F,G,H⟩ := j (h.sub p.le le_rfl) (half_pos e)
    exact ⟨_,_,⟨r,t,A,E,rfl⟩,⟨s,u,B,F,rfl⟩,by simp only [joinL]; linarith,
      by simp only [joinU]; linarith⟩

theorem Part.bounded_of_tags (p : Part a b) (h : ∀ v, p.tag f v → m ≤ v ∧ v ≤ M) :
    Bd f a b := by
  induction p generalizing m M with
  | point x =>
    exact ⟨f x,f x,fun t k => by rw [le_antisymm k.2 k.1]; exact ⟨le_rfl,le_rfl⟩⟩
  | @cell x y e =>
    have u := sub_pos.mpr e
    exact ⟨m/(y-x),M/(y-x),fun t k => by
      have w := h _ ⟨t,k,rfl⟩
      exact ⟨(div_le_iff₀ u).mpr w.1,(le_div_iff₀ u).mpr w.2⟩⟩
  | join p q i j =>
    have A := p.sample f
    have B := q.sample f
    refine Bd.join (i (m := m-q.sum fun _ y => f y) (M := M-q.sum fun _ y => f y) fun v k => ?_)
      (j (m := m-p.sum fun _ y => f y) (M := M-p.sum fun _ y => f y) fun v k => ?_)
    · exact ⟨sub_le_iff_le_add.mpr (h _ ⟨_,_,k,B,rfl⟩).1,
        le_sub_iff_add_le.mpr (h _ ⟨_,_,k,B,rfl⟩).2⟩
    · exact ⟨sub_le_iff_le_add'.mpr (h _ ⟨_,_,A,k,rfl⟩).1,
        le_sub_iff_add_le'.mpr (h _ ⟨_,_,A,k,rfl⟩).2⟩

/-! ### The integral -/

def RI (f : ℝ → ℝ) (a b : ℝ) := a ≤ b ∧ Bd f a b ∧ lower f a b = upper f a b
def area (f : ℝ → ℝ) (a b : ℝ) := if a ≤ b then lower f a b else -lower f b a
def Has (f : ℝ → ℝ) (a b v : ℝ) := RI f a b ∧ area f a b = v
def TaggedLimit (f : ℝ → ℝ) (a b v : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d →
    ∀ r, p.tag f r → |r-v| < ε

theorem area_of_le (e : a ≤ b) : area f a b = lower f a b := if_pos e

theorem bothValues (h : RI f a b) : area f a b = lower f a b ∧ area f a b = upper f a b :=
  ⟨area_of_le h.1,(area_of_le h.1).trans h.2.2⟩

theorem RI.bounds (h : RI f a b) (p : Part a b) : p.L f ≤ area f a b ∧ area f a b ≤ p.U f :=
  ⟨(bothValues h).1 ▸ (h.2.1.inside p).1,(bothValues h).2 ▸ (h.2.1.inside p).2⟩

theorem RI.determine (h : RI f a b) (w : ∀ p : Part a b, p.L f ≤ v ∧ v ≤ p.U f) :
    area f a b = v :=
  le_antisymm ((bothValues h).1 ▸ lower_le h.1 fun p => (w p).1)
    ((bothValues h).2 ▸ le_upper h.1 fun p => (w p).2)

theorem smallGapIff (h : Bd f a b) :
    RI f a b ↔ ∀ ε : ℝ, 0 < ε → ∃ p : Part a b, p.U f-p.L f < ε := by
  constructor
  · intro i ε k
    obtain ⟨d,hd,H⟩ := h.mesh i.1 (half_pos k)
    obtain ⟨p,t⟩ := smallGrid i.1 hd
    exact ⟨p,by linarith [(H p t).1,(H p t).2,i.2.2]⟩
  · intro w
    have e := (w 1 one_pos).choose.le
    refine ⟨e,h,le_antisymm (h.order e) (le_of_forall_pos_le_add fun ε k => ?_)⟩
    obtain ⟨p,i⟩ := w ε k
    linarith [(h.inside p).1,(h.inside p).2]

theorem integrableOfSmallGaps (h : Bd f a b)
    (w : ∀ ε : ℝ, 0 < ε → ∃ p : Part a b, p.U f - p.L f < ε) : RI f a b :=
  (smallGapIff h).mpr w

theorem RI.tagged (h : RI f a b) : TaggedLimit f a b (area f a b) := by
  intro ε k
  obtain ⟨d,hd,H⟩ := h.2.1.mesh h.1 k
  refine ⟨d,hd,fun p t r i => ?_⟩
  have s := p.sandwich h.2.1 i
  have B := bothValues h
  rw [abs_lt]
  constructor <;> linarith [(H p t).1,(H p t).2]

theorem taggedIff (e : a ≤ b) (v : ℝ) : Has f a b v ↔ TaggedLimit f a b v := by
  refine ⟨fun h => h.2 ▸ h.1.tagged,fun h => ?_⟩
  have B : Bd f a b := by
    obtain ⟨d,hd,H⟩ := h 1 one_pos
    obtain ⟨p,t⟩ := smallGrid e hd
    exact p.bounded_of_tags (m := v-1) (M := v+1) fun r i => by
      have := abs_lt.mp (H p t r i); constructor <;> linarith
  have near (ε) (k : 0 < ε) : ∃ p : Part a b, v-ε < p.L f ∧ p.U f < v+ε := by
    obtain ⟨d,hd,H⟩ := h _ (half_pos k)
    obtain ⟨p,t⟩ := smallGrid e hd
    obtain ⟨r,s,i,j,l,u⟩ := p.extremeTags B (half_pos k)
    have R := abs_lt.mp (H p t r i)
    have S := abs_lt.mp (H p t s j)
    exact ⟨p,by linarith,by linarith⟩
  have I : RI f a b := integrableOfSmallGaps B fun ε k => by
    obtain ⟨p,l,u⟩ := near _ (half_pos k)
    exact ⟨p,by linarith⟩
  refine ⟨I,le_antisymm (le_of_forall_pos_le_add fun ε k => ?_)
    (le_of_forall_pos_le_add fun ε k => ?_)⟩ <;> obtain ⟨p,l,u⟩ := near _ k <;>
    linarith [(I.bounds p).1,(I.bounds p).2]

theorem allSums (e : a ≤ b) (w : ∀ p : Part a b, p.L f = m*(b-a) ∧ p.U f = M*(b-a)) :
    lower f a b = m*(b-a) ∧ upper f a b = M*(b-a) := by
  haveI : Nonempty (Part a b) := ⟨single e⟩
  constructor
  · simp only [lower,funext fun p => (w p).1,range_const,csSup_singleton]
  · simp only [upper,funext fun p => (w p).2,range_const,csInf_singleton]

theorem denseSums (h : Bounds f a b m M)
    (w : ∀ x y, a ≤ x → x < y → y ≤ b → m ∈ f '' Icc x y ∧ M ∈ f '' Icc x y)
    (p : Part a b) : p.L f = m*(b-a) ∧ p.U f = M*(b-a) := by
  have k (x y) (l : a ≤ x) (e : x < y) (r : y ≤ b) : lo f x y = m ∧ hi f x y = M := by
    have B := h.sub l r
    exact ⟨IsLeast.csInf_eq ⟨(w x y l e r).1,forall_mem_image.mpr fun t i => (B t i).1⟩,
      IsGreatest.csSup_eq ⟨(w x y l e r).2,forall_mem_image.mpr fun t i => (B t i).2⟩⟩
  rw [← p.level m,← p.level M]
  exact ⟨le_antisymm (p.mono (p.test fun x y l e r => (k x y l e r).1.le))
      (p.mono (p.test fun x y l e r => (k x y l e r).1.ge)),
    le_antisymm (p.mono (p.test fun x y l e r => (k x y l e r).2.le))
      (p.mono (p.test fun x y l e r => (k x y l e r).2.ge))⟩

theorem equalSumsConstant (h : Bd f a b) (p : Part a b) (w : p.L f = p.U f) :
    ∀ t ∈ Icc a b, f t = f a := by
  induction p with
  | point x => intro t k; rw [le_antisymm k.2 k.1]
  | @cell x y e =>
    have k : lo f x y = hi f x y := mul_right_cancel₀ (sub_pos.mpr e).ne' w
    have B := h.localBounds
    intro t i
    have j := B t i
    have l := B x (left_mem_Icc.mpr e.le)
    linarith [j.1,j.2,l.1,l.2]
  | @join x y z p q i j =>
    have A := h.sub le_rfl q.le
    have B := h.sub p.le le_rfl
    have s := p.mono (p.test fun u v l e r => (A.sub l r).gap e.le)
    have t := q.mono (q.test fun u v l e r => (B.sub l r).gap e.le)
    change p.L f+q.L f = p.U f+q.U f at w
    have i := i A (le_antisymm s (by change p.U f ≤ p.L f; linarith [show q.L f ≤ q.U f from t]))
    have j := j B (le_antisymm t (by change q.U f ≤ q.L f; linarith [show p.L f ≤ p.U f from s]))
    intro u k
    rcases le_total u y with n|n
    · exact i u ⟨k.1,n⟩
    · exact (j u ⟨n,k.2⟩).trans (i y (right_mem_Icc.mpr p.le))

/-! ### Knots -/

def Part.avoids (p : Part a b) (t : ℝ) := p.all fun u v => ¬ (u < t ∧ t < v)
def Part.knots (p : Part a b) := {t | t ∈ Icc a b ∧ p.avoids t}
def Refines (p q : Part a b) := p.knots ⊆ q.knots

theorem Part.outside (p : Part a b) (t : ℝ) (ht : t ≤ a ∨ b ≤ t) : p.avoids t :=
  p.test fun _ _ l _ r h => by rcases ht with k|k <;> linarith [h.1,h.2]

theorem Part.point_knots (x : ℝ) : (Part.point x).knots = {x} := by
  ext t; simp [Part.knots,Part.avoids,Part.all]

theorem Part.cell_knots (h : x < y) : (Part.cell h).knots = {x,y} := by
  ext t
  simp only [Part.knots,Part.avoids,Part.all,mem_setOf_eq,mem_Icc,mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨l,r⟩,k⟩
    by_contra! n
    exact k ⟨l.lt_of_ne n.1.symm,r.lt_of_ne n.2⟩
  · rintro (rfl|rfl)
    · exact ⟨⟨le_rfl,h.le⟩,fun k => k.1.false⟩
    · exact ⟨⟨h.le,le_rfl⟩,fun k => k.2.false⟩

theorem Part.join_knots (p : Part a b) (q : Part b c) :
    (p.join q).knots = p.knots ∪ q.knots := by
  ext t
  constructor
  · rintro ⟨k,i,j⟩
    rcases le_total t b with n|n
    · exact .inl ⟨⟨k.1,n⟩,i⟩
    · exact .inr ⟨⟨n,k.2⟩,j⟩
  · rintro (⟨k,i⟩|⟨k,i⟩)
    · exact ⟨⟨k.1,k.2.trans q.le⟩,i,q.outside t (.inl k.2)⟩
    · exact ⟨⟨p.le.trans k.1,k.2⟩,p.outside t (.inr k.1),i⟩

theorem Part.finite (p : Part a b) : p.knots.Finite := by
  induction p with
  | point => rw [point_knots]; exact finite_singleton _
  | cell => rw [cell_knots]; exact (finite_singleton _).insert _
  | join _ _ i j => rw [join_knots]; exact i.union j

private theorem Part.addKnot (p : Part a b) (k : c ∈ Icc a b) :
    ∃ r : Part a b, r.knots = insert c p.knots := by
  induction p with
  | point x => exact ⟨.point x,by rw [point_knots,le_antisymm k.2 k.1,pair_eq_singleton]⟩
  | @cell x y h =>
    rcases k.1.eq_or_lt with rfl|l
    · exact ⟨.cell h,by rw [cell_knots]; simp⟩
    rcases k.2.eq_or_lt with rfl|r
    · exact ⟨.cell h,by rw [cell_knots]; simp⟩
    exact ⟨(Part.cell l).join (.cell r),by
      simp only [join_knots,cell_knots]; ext; simp; tauto⟩
  | @join x y z p q i j =>
    rcases le_total c y with n|n
    · obtain ⟨r,w⟩ := i ⟨k.1,n⟩
      exact ⟨r.join q,by rw [join_knots,join_knots,w,insert_union]⟩
    · obtain ⟨r,w⟩ := j ⟨n,k.2⟩
      exact ⟨p.join r,by rw [join_knots,join_knots,w,union_insert]⟩

theorem Part.addKnots (p : Part a b) (s : Set ℝ) (hs : s.Finite) (k : s ⊆ Icc a b) :
    ∃ r : Part a b, r.knots = p.knots ∪ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨p,(union_empty _).symm⟩
  | insert _ _ ih =>
    obtain ⟨r,w⟩ := ih ((subset_insert _ _).trans k)
    obtain ⟨q,u⟩ := r.addKnot (k (mem_insert _ _))
    exact ⟨q,by rw [u,w,union_insert]⟩

end Trench.IntroductionToRealAnalysis.Chapter03.Darboux
