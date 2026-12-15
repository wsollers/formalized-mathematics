import Bartle.RealAnalysis.Chapter07.Circle

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Set Real

/- Integrate P(x)(1-x^p)^n by differentiating the product. The three
successive moments have integer coefficients. Eliminate upwards, keeping
the uncomputed moment between zero and a bound for the density. -/
structure Weight where
  p : ℕ
  k : ℤ
  r : ℤ
  t : ℤ

namespace Weight
variable (w : Weight)
def a (n : ℕ) : ℤ := n*w.p*(1+w.k)
def b (n : ℕ) : ℤ := w.r+w.t+n*w.p*(1+2*w.k)
def c (n : ℕ) : ℤ := w.t+n*w.p*w.k
abbrev term (f : ℝ → ℝ) (n : ℕ) (x : ℝ) := (1-x^w.p)^n*f x
abbrev M (f : ℝ → ℝ) (n : ℕ) := J (w.term f n) 0 1

structure Data (f P : ℝ → ℝ) (L : ℤ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  limits : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ L
  flux : ∀ x ∈ Icc (0:ℝ) 1, P x = x*(1+w.k*x^w.p)*f x
  slope : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt P ((w.r+w.t*x^w.p)*f x) x
  degree : 0 < w.p

variable {w} {f P : ℝ → ℝ} {L : ℤ}
theorem hasMoment (H : w.Data f P L) (n : ℕ) :
    HasR (w.term f n) 0 1 (w.M f n) :=
  value zero_lt_one (theorem_7_2_6 zero_lt_one ((show ContinuousOn
    (fun x : ℝ => (1-x^w.p)^n) (Icc 0 1) by fun_prop).mul H.cont))

theorem bounds (H : w.Data f P L) (n : ℕ) : 0 ≤ w.M f n ∧ w.M f n ≤ L := by
  have T (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) : w.term f n x ∈ Icc (0:ℝ) L := by
    have A := pow_le_one₀ i.1 i.2 (n := w.p)
    have B := (H.limits x i).1
    exact ⟨mul_nonneg (pow_nonneg (sub_nonneg.mpr A) _) B,
      (mul_le_of_le_one_left B (pow_le_one₀ (sub_nonneg.mpr A)
        (sub_le_self _ (pow_nonneg i.1 _)))).trans (H.limits x i).2⟩
  constructor
  · simpa using theorem_7_1_4_c zero_lt_one (example_7_1_3_a 0 0 1) (hasMoment H n) fun x i => (T x i).1
  simpa using theorem_7_1_4_c zero_lt_one (hasMoment H n) (example_7_1_3_a L 0 1) fun x i => (T x i).2

theorem eliminate (H : w.Data f P L) (n : ℕ) :
    w.b n*w.M f n-w.a n*w.M f (n-1)-w.c n*w.M f (n+1) =
      if n = 0 then P 1 else 0 := by
  let F (x : ℝ) := P x*(1-x^w.p)^n
  have K := ((theorem_7_1_4_a (hasMoment H n) (w.b n)).sub
    (theorem_7_1_4_a (hasMoment H (n-1)) (w.a n))).sub
    (theorem_7_1_4_a (hasMoment H (n+1)) (w.c n))
  have A (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (w.b n*w.term f n x-w.a n*w.term f (n-1) x-w.c n*w.term f (n+1) x) x := by
    have U : x^(w.p-1)*x = x^w.p := by rw [← pow_succ,Nat.sub_add_cancel H.degree]
    convert (H.slope x i).mul (((hasDerivAt_pow w.p x).const_sub 1).pow n) using 1 <;> try rfl
    rw [H.flux x i]
    cases n with
    | zero => simp [term,b,a,c]; ring
    | succ n =>
      simp only [term,b,a,c,Nat.succ_sub_one,Nat.succ_eq_add_one,Int.cast_add,Int.cast_mul,
        Int.cast_natCast,Int.cast_one,Int.cast_ofNat,Nat.cast_add,Nat.cast_one,pow_succ,Pi.mul_apply,Pi.pow_apply]
      linear_combination ((n:ℝ)+1)*w.p*(1+w.k*x^w.p)*f x*(1-x^w.p)^n*U
  have C := theorem_7_3_1 (F := F) zero_lt_one finite_empty
    (fun x i => (A x i).continuousAt.continuousWithinAt)
    (fun x i _ => (A x i).hasDerivWithinAt) ⟨_,K⟩
  rw [theorem_7_1_2 zero_lt_one K C]
  by_cases e : n = 0 <;> simp [F,H.flux 0 (by simp),e,zero_pow]

structure Row where
  X : ℤ
  Y : ℤ
  Z : ℤ
  U : ℤ
  V : ℤ

def row (w : Weight) : ℕ → Row
  | 0 => ⟨1,0,1,1,0⟩
  | n+1 =>
    let h := w.row n
    ⟨w.b n*h.X-w.a n*h.U,
     w.b n*h.Y-w.a n*h.V+(if n = 0 then h.Z else 0),
     w.c n*h.Z,w.c n*h.X,w.c n*h.Y⟩

theorem invariant (H : w.Data f P L) (n : ℕ) :
    let h := w.row n
    h.X*J f 0 1-h.Y*P 1 = h.Z*w.M f n ∧
    h.U*J f 0 1-h.V*P 1 = h.Z*w.M f (n-1) := by
  induction n with
  | zero =>
    have e : w.term f 0 = f := by funext x; simp [term]
    simp [row,M,e]
  | succ n ih =>
    dsimp only [row,Nat.succ_sub_one] at ⊢
    have E := eliminate H n
    obtain ⟨I,K⟩ := ih
    push_cast
    constructor
    · by_cases j : n = 0
      · simp only [if_pos j] at E ⊢
        linear_combination (w.b n:ℝ)*I-(w.a n:ℝ)*K+(w.row n).Z*E
      simp only [if_neg j,Int.cast_zero] at E ⊢
      linear_combination (w.b n:ℝ)*I-(w.a n:ℝ)*K+(w.row n).Z*E
    linear_combination (w.c n:ℝ)*I

def check (w : Weight) (L u d : ℤ) (n : ℕ) : Bool :=
  let h := w.row n
  decide (0 < h.X ∧ 0 ≤ h.Y ∧ 0 ≤ h.Z ∧
    h.X*(2*d-1)*10^12 < 200000000*h.Y*u ∧
    200000000*(h.Y*(u+1)+h.Z*L*10^12) < h.X*(2*d+1)*10^12)

theorem decimal (H : w.Data f P L) (u d : ℤ) (n : ℕ)
    (e : (u:ℝ) ≤ P 1*10^12 ∧ P 1*10^12 ≤ (u:ℝ)+1)
    (cert : w.check L u d n = true) :
    |J f 0 1-(d:ℝ)/100000000| < 0.000000005 := by
  let h := w.row n
  have A : 0 < (h.X:ℝ) ∧ 0 ≤ (h.Y:ℝ) ∧ 0 ≤ (h.Z:ℝ) ∧
      (h.X:ℝ)*(2*d-1)*10^12 < 200000000*(h.Y:ℝ)*u ∧
      200000000*((h.Y:ℝ)*(u+1)+(h.Z:ℝ)*L*10^12) < (h.X:ℝ)*(2*d+1)*10^12 := by
    unfold check at cert
    dsimp only at cert
    have E := of_decide_eq_true cert
    exact_mod_cast E
  obtain ⟨x,y,z,l,r⟩ := A
  have B : (h.X:ℝ)*J f 0 1-h.Y*P 1 = h.Z*w.M f n := (invariant H n).1
  rw [abs_lt]; constructor <;> apply lt_of_mul_lt_mul_left _ x.le
  · linarith [mul_nonneg z (bounds H n).1,mul_le_mul_of_nonneg_left e.1 y]
  linarith [mul_le_mul_of_nonneg_left (bounds H n).2 z,mul_le_mul_of_nonneg_left e.2 y]

end Weight
end
end Bartle.RealAnalysis.Chapter07
