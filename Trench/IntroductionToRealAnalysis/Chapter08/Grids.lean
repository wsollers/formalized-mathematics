import Trench.IntroductionToRealAnalysis.Chapter08.Families
import Mathlib.Topology.LocallyFinite
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Set Metric
open scoped Classical

def levels (p : ℕ) (d : ℝ) : Set ℝ := (fun i : ℤ => (i:ℝ)*d) '' Icc (-(p:ℤ)) p

theorem p551_l47 {p : ℕ} {d : ℝ} (hd : 0 < d) :
    (levels p d).Finite ∧ ∀ x : ℝ, |x| ≤ p*d → ∃ z ∈ levels p d, |z-x| < d := by
  refine ⟨(finite_Icc _ _).image _,fun x hx => ?_⟩
  obtain ⟨l,r⟩ := abs_le.mp hx
  let i := ⌊x/d⌋
  have u : (i : ℝ)*d ≤ x := (le_div_iff₀ hd).mp (Int.floor_le _)
  have v : x < ((i:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  refine ⟨(i:ℝ)*d,⟨i,⟨?_,?_⟩,rfl⟩,?_⟩
  · apply Int.le_floor.mpr
    rw [le_div_iff₀ hd]
    push_cast
    linarith
  · exact_mod_cast (le_of_mul_le_mul_right (u.trans r) hd)
  · rw [abs_of_nonpos (sub_nonpos.mpr u)]
    linarith
abbrev FiniteLatticeRounding := @p551_l47

variable {a b : ℝ} {n : ℕ}

structure Mesh (a b : ℝ) (n : ℕ) where
  knot : ℕ → Icc a b
  left : (knot 0 : ℝ) = a
  right : (knot n : ℝ) = b
  inc : StrictMonoOn knot (Iic n)
  cover : ∀ x : Icc a b, ∃ i : Fin n, x ∈ Icc (knot i) (knot (i.val+1))

namespace Mesh
variable (P : Mesh a b n)

def cell (i : Fin n) := Icc (P.knot i) (P.knot (i.val+1))
def blend (u : ℕ → ℝ) (i : Fin n) (x : Icc a b) :=
  let t := ((x:ℝ) - P.knot i) / ((P.knot (i.val+1):ℝ) - P.knot i)
  (1-t)*u i + t*u (i.val+1)

lemma width (i : Fin n) : 0 < (P.knot (i.val+1):ℝ) - P.knot i :=
  sub_pos.mpr (P.inc i.isLt.le i.isLt (Nat.lt_succ_self _))

lemma endpoints (u : ℕ → ℝ) (i : Fin n) :
    P.blend u i (P.knot i) = u i ∧ P.blend u i (P.knot (i.val+1)) = u (i.val+1) := by
  simp [blend,(P.width i).ne']

lemma agree (u : ℕ → ℝ) {i j : Fin n} {x : Icc a b}
    (h : x ∈ P.cell i) (k : x ∈ P.cell j) : P.blend u i x = P.blend u j x := by
  have step (i j : Fin n) (h : x ∈ P.cell i) (k : x ∈ P.cell j) (e : i < j) :
      P.blend u i x = P.blend u j x := by
    have q : i.val + 1 = j.val := le_antisymm e (le_of_not_gt fun w =>
      (P.inc i.isLt j.isLt.le w).not_ge (k.1.trans h.2))
    have r := h.2
    rw [q] at r
    rw [le_antisymm r k.1,(P.endpoints u j).1,← q,(P.endpoints u i).2]
  rcases lt_trichotomy i j with e|e|e
  · exact step i j h k e
  · rw [e]
  exact (step j i k h e).symm

def join (u : ℕ → ℝ) : C(Icc a b,ℝ) :=
  ⟨fun x => P.blend u (P.cover x).choose x, by
    apply (locallyFinite_of_finite P.cell).continuous
    · exact eq_univ_of_forall fun x => mem_iUnion.mpr (P.cover x)
    · exact fun _ => isClosed_Icc
    intro i
    have h : Continuous (P.blend u i) := by
      unfold blend
      fun_prop
    exact h.continuousOn.congr fun x hx => P.agree u (P.cover x).choose_spec hx⟩

lemma onCell (u : ℕ → ℝ) {i : Fin n} {x : Icc a b} (hx : x ∈ P.cell i) :
    P.join u x = P.blend u i x := P.agree u (P.cover x).choose_spec hx

lemma atKnot (u : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) : P.join u (P.knot i) = u i := by
  rcases lt_or_eq_of_le hi with h|h
  · let j : Fin n := ⟨i,h⟩
    exact (P.onCell u (i := j) ⟨le_rfl,(sub_pos.mp (P.width j)).le⟩).trans
      (P.endpoints u j).1
  obtain ⟨j,_⟩ := P.cover (P.knot 0)
  have hj := j.isLt
  let k : Fin n := ⟨n-1,by omega⟩
  have e : k.val+1 = i := by dsimp [k]; omega
  have w := (P.onCell u (i := k) (x := P.knot (k.val+1))
    ⟨(sub_pos.mp (P.width k)).le,le_rfl⟩).trans (P.endpoints u k).2
  rwa [e] at w
end Mesh

theorem p552_l45 (a b : ℝ) (ab : a < b) (n : ℕ) (hn : 0 < n) :
    ∃ P : Mesh a b n, ∀ i ≤ n, (P.knot i : ℝ) = a + i*((b-a)/n) := by
  let d := (b-a)/(n:ℝ)
  have h : 0 < d := div_pos (sub_pos.mpr ab) (by positivity)
  let q (i : ℕ) := a + i*d
  have l : q 0 = a := by simp [q]
  have r : q n = b := by
    have ne : (n:ℝ) ≠ 0 := by positivity
    unfold q d
    field_simp
    <;> ring
  have m : StrictMono q := by
    intro i j e
    unfold q
    linarith [mul_lt_mul_of_pos_right (show (i:ℝ) < j by exact_mod_cast e) h]
  let v (i : ℕ) := projIcc a b ab.le (q i)
  have k (i : ℕ) (hi : i ≤ n) : (v i : ℝ) = q i := by
    have u : q i ∈ Icc a b :=
      ⟨l.symm.trans_le (m.monotone (Nat.zero_le i)),(m.monotone hi).trans_eq r⟩
    rw [show v i = ⟨q i,u⟩ from projIcc_of_mem ab.le u]
  refine ⟨⟨v,(k 0 (Nat.zero_le _)).trans l,(k n le_rfl).trans r,?_,?_⟩,k⟩
  · intro i hi j hj e
    change (v i:ℝ) < (v j:ℝ)
    rw [k i hi,k j hj]
    exact m e
  intro x
  have last : ∃ i, i < n ∧ (x:ℝ) ≤ q (i+1) :=
    ⟨n-1,by omega,by rw [Nat.sub_add_cancel hn,r]; exact x.property.2⟩
  let i := Nat.find last
  obtain ⟨hi,hu⟩ := Nat.find_spec last
  refine ⟨⟨i,hi⟩,?_⟩
  change (v i:ℝ) ≤ x ∧ (x:ℝ) ≤ v (i+1)
  rw [k i hi.le,k _ hi]
  refine ⟨?_,hu⟩
  by_cases e : i = 0
  · rw [e,l]; exact x.property.1
  exact le_of_not_gt fun z => Nat.find_min last (show i-1 < i by omega)
    ⟨by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]; exact z.le⟩
abbrev EqualWidthMesh := p552_l45

def table (P : Mesh a b n) (p : ℕ) (d : ℝ) :=
  {g : C(Icc a b,ℝ) | ∃ u : ℕ → ℝ, (∀ i ≤ n, u i ∈ levels p d) ∧ g = P.join u}

theorem p553_l09 (P : Mesh a b n) {p : ℕ} {d : ℝ} (hd : 0 < d)
    (f : C(Icc a b,ℝ)) (h : ∀ x, |f x| ≤ p*d) :
    ∃ g ∈ table P p d, ∀ i ≤ n, |g (P.knot i) - f (P.knot i)| < d := by
  choose u hu ku using fun i => (p551_l47 hd).2 _ (h (P.knot i))
  exact ⟨P.join u,⟨u,fun i _ => hu i,rfl⟩,fun i hi => by rw [P.atKnot u hi]; exact ku i⟩
abbrev QuantizedKnotApproximation := @p553_l09

theorem p553_l26 (P : Mesh a b n) {p : ℕ} {d ε : ℝ} (hd : 0 < d) (e : d < ε)
    (F : Set C(Icc a b,ℝ)) (bnd : ∀ f ∈ F, ∀ x, |f x| ≤ p*d)
    (osc : ∀ f ∈ F, ∀ i : Fin n, ∀ x ∈ P.cell i, |f (P.knot i) - f x| ≤ ε) :
    (table P p d).Finite ∧ F ⊆ ⋃ g ∈ table P p d, ball g (5*ε) := by
  constructor
  · apply p553_l07 (fun i : Fin (n+1) => P.knot i) _ (p551_l47 (p := p) hd).1
    · rintro _ ⟨u,h,rfl⟩ i
      rw [P.atKnot u (Nat.le_of_lt_succ i.isLt)]
      exact h _ (Nat.le_of_lt_succ i.isLt)
    intro x
    obtain ⟨i,hi⟩ := P.cover x
    refine ⟨i.castSucc,i.succ,((x:ℝ)-P.knot i)/((P.knot (i.val+1):ℝ)-P.knot i),?_⟩
    rintro _ ⟨u,_,rfl⟩
    rw [P.onCell u (i := i) hi]
    rw [P.atKnot u (Nat.le_of_lt_succ i.castSucc.isLt),P.atKnot u (Nat.le_of_lt_succ i.succ.isLt)]
    rfl
  intro f hf
  obtain ⟨g,hg,k⟩ := p553_l09 P hd f (bnd f hf)
  refine mem_iUnion₂.mpr ⟨g,hg,mem_ball.mpr ((ContinuousMap.dist_lt_iff (by linarith)).mpr ?_)⟩
  intro x
  obtain ⟨i,hi⟩ := P.cover x
  have w := P.width i
  let t := ((x:ℝ)-P.knot i)/((P.knot (i.val+1):ℝ)-P.knot i)
  have tl : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi.1) w.le
  have tr : t ≤ 1 := (div_le_one w).mpr (sub_le_sub_right (show (x:ℝ) ≤ (P.knot (i.val+1):ℝ) from hi.2) _)
  have z : g x ∈ uIcc (g (P.knot i)) (g (P.knot (i.val+1))) := by
    obtain ⟨u,_,rfl⟩ := hg
    rw [P.onCell u (i := i) hi,P.atKnot u i.isLt.le,P.atKnot u i.isLt]
    change (1-t)*u i + t*u (i.val+1) ∈ _
    rw [mem_uIcc]
    rcases le_total (u i) (u (i.val+1)) with a|a
    · left; constructor <;> nlinarith
    right; constructor <;> nlinarith
  rw [Real.dist_eq]
  refine (p553_l15_corrected ((k _ i.isLt.le).trans e)
    (osc f hf i _ ⟨(sub_pos.mp w).le,le_rfl⟩) ?_ z (f x) ?_).2.2
  · rw [abs_sub_comm]; exact (k _ i.isLt).trans e
  rw [abs_sub_comm]; exact osc f hf i x hi
abbrev PolygonalFiveEpsilonNet := @p553_l26
end Trench.IntroductionToRealAnalysis.Chapter08
