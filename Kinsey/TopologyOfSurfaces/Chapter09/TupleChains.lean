import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-! Formal chains on ordered lists of points, and homotopies built by coning.

Subdivision of a simplex and the prism over a simplex are both obtained by
coning off a cycle, so one construction serves for both. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09.Tuples
open Finsupp
noncomputable section
variable {R : Type*} [CommRing R] {P Q P' Q' : Type*} {n : ℕ}

/-- Formal combinations of lists of `n+1` points. -/
abbrev Tup (R : Type*) [CommRing R] (n : ℕ) (P : Type*) := (Fin (n+1) → P) →₀ R

lemma ext_one {J M : Type*} [AddCommGroup M] [Module R M] {F G : (J →₀ R) →ₗ[R] M}
    (h : ∀ v, F (single v 1) = G (single v 1)) : F = G :=
  Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)

/-- A linear map given by its values on the lists. -/
abbrev lin {J M : Type*} [AddCommGroup M] [Module R M] (g : J → M) : (J →₀ R) →ₗ[R] M :=
  Finsupp.linearCombination R g
lemma lin_one {J M : Type*} [AddCommGroup M] [Module R M] (g : J → M) (v : J) :
    lin g (single v (1:R)) = g v := by rw [linearCombination_single,one_smul]

def face (v : Fin (n+2) → P) : Tup R n P :=
  ∑ i : Fin (n+2), ((-1:R)^(i:ℕ)) • single (v ∘ i.succAbove) 1
def d : Tup R (n+1) P →ₗ[R] Tup R n P := lin face
def aug : Tup R 0 P →ₗ[R] R := lin fun _ => 1
def cone (b : P) : Tup R n P →ₗ[R] Tup R (n+1) P := lin fun v => single (Fin.cons b v) 1
def push (g : P → Q) : Tup R n P →ₗ[R] Tup R n Q := lin fun v => single (g ∘ v) 1

lemma d_sub (a b : Tup R (n+1) P) : d (a-b) = d a - d b := map_sub _ _ _
lemma push_sub (g : P → Q) (a b : Tup R n P) : push g (a-b) = push g a - push g b := map_sub _ _ _
lemma d_one (v : Fin (n+2) → P) : d (single v (1:R)) = face v := lin_one _ _
lemma cone_one (b : P) (v : Fin (n+1) → P) : cone b (single v (1:R)) = single (Fin.cons b v) 1 :=
  lin_one _ _
lemma push_one (g : P → Q) (v : Fin (n+1) → P) : push g (single v (1:R)) = single (g ∘ v) 1 :=
  lin_one _ _
lemma aug_one (v : Fin 1 → P) : aug (single v (1:R)) = 1 := lin_one _ _

lemma cons_zero (b : P) (v : Fin (n+1) → P) :
    (Fin.cons b v : Fin (n+2) → P) ∘ (0 : Fin (n+2)).succAbove = v := by
  funext i; simp
lemma cons_succ (b : P) (v : Fin (n+2) → P) (i : Fin (n+2)) :
    (Fin.cons b v : Fin (n+3) → P) ∘ i.succ.succAbove = Fin.cons b (v ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_succAbove_succ]

lemma d_cone (b : P) (c : Tup R (n+1) P) : d (cone b c) = c - cone b (d c) := by
  suffices h : d ∘ₗ cone b = LinearMap.id - cone b ∘ₗ d from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,cone_one,d_one]
  unfold face
  rw [Fin.sum_univ_succ,cons_zero]
  simp only [Fin.val_zero,pow_zero,one_smul,map_sum,map_smul,cone_one,cons_succ,Fin.val_succ,
    pow_succ,mul_neg,mul_one,neg_smul,Finset.sum_neg_distrib]
  abel

lemma d_cone_zero (b : P) (c : Tup R 0 P) :
    d (cone b c) = c - aug c • single (fun _ => b) 1 := by
  suffices h : d ∘ₗ cone b = LinearMap.id - (LinearMap.toSpanSingleton R _
      (single (fun _ => b) 1)) ∘ₗ aug from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,cone_one,d_one,
    aug_one,LinearMap.toSpanSingleton_apply,one_smul]
  unfold face
  have e : (Fin.cons b v : Fin 2 → P) ∘ (1 : Fin 2).succAbove = fun _ => b := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  rw [Fin.sum_univ_two,cons_zero,e]
  simp [sub_eq_add_neg]

lemma aug_d (c : Tup R 1 P) : aug (d c) = 0 := by
  suffices h : aug ∘ₗ d = (0 : Tup R 1 P →ₗ[R] R) from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  rw [LinearMap.comp_apply,d_one,face,Fin.sum_univ_two,map_add,map_smul,map_smul,aug_one,aug_one]
  simp

lemma list_cone (v : Fin (n+2) → P) : single v (1:R) = cone (v 0) (single (Fin.tail v) 1) := by
  rw [cone_one,Fin.cons_self_tail]

theorem d_d : ∀ (n : ℕ) (c : Tup R (n+2) P), d (d c) = 0
  | 0, c => by
    suffices h : d ∘ₗ d = (0 : Tup R 2 P →ₗ[R] Tup R 0 P) from LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    rw [LinearMap.comp_apply,list_cone,d_cone,map_sub,d_cone_zero,aug_d]
    simp
  | n+1, c => by
    suffices h : d ∘ₗ d = (0 : Tup R (n+3) P →ₗ[R] Tup R (n+1) P) from LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    rw [LinearMap.comp_apply,list_cone,d_cone,map_sub,d_cone,d_d n]
    simp

lemma push_d (g : P → Q) (c : Tup R (n+1) P) : push g (d c) = d (push g c) := by
  suffices h : push g ∘ₗ d = d ∘ₗ push (R := R) (n := n+1) g from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,d_one,push_one,face,map_sum,map_smul]
  rfl
lemma push_aug (g : P → Q) (c : Tup R 0 P) : aug (push g c) = aug c := by
  suffices h : aug ∘ₗ push g = (aug : Tup R 0 P →ₗ[R] R) from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,push_one,aug_one]
lemma push_cone (g : P → Q) (b : P) (c : Tup R n P) : push g (cone b c) = cone (g b) (push g c) := by
  suffices h : push g ∘ₗ cone b = cone (g b) ∘ₗ push (R := R) g from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,cone_one,push_one,Fin.comp_cons]

/-- A family of maps commuting with boundaries and the sum of coefficients. -/
structure Chain (A : ∀ n, Tup R n P →ₗ[R] Tup R n Q) : Prop where
  step : ∀ n c, d (A (n+1) c) = A n (d c)
  sum : ∀ c, aug (A 0 c) = aug c

lemma push_chain (g : P → Q) : Chain fun n => push (R := R) (n := n) g :=
  ⟨fun _ c => (push_d g c).symm,push_aug g⟩

/-- Cone off, one list at a time, the difference of two chain maps. -/
def join (A B : ∀ n, Tup R n P →ₗ[R] Tup R n Q) (b : ∀ n, (Fin (n+1) → P) → Q) :
    ∀ n, Tup R n P →ₗ[R] Tup R (n+1) Q
  | 0 => lin fun v => cone (b 0 v) (A 0 (single v 1) - B 0 (single v 1))
  | n+1 => lin fun v => cone (b (n+1) v)
      (A (n+1) (single v 1) - B (n+1) (single v 1) - join A B b n (face v))

lemma join_one (A B : ∀ n, Tup R n P →ₗ[R] Tup R n Q) (b : ∀ n, (Fin (n+1) → P) → Q)
    (v : Fin 1 → P) : join A B b 0 (single v 1) =
      cone (b 0 v) (A 0 (single v 1) - B 0 (single v 1)) := lin_one _ _
lemma join_more (A B : ∀ n, Tup R n P →ₗ[R] Tup R n Q) (b : ∀ n, (Fin (n+1) → P) → Q)
    (v : Fin (n+2) → P) : join A B b (n+1) (single v 1) =
      cone (b (n+1) v) (A (n+1) (single v 1) - B (n+1) (single v 1) -
        join A B b n (d (single v 1))) := by
  rw [d_one]; exact lin_one _ _

theorem join_zero {A B : ∀ n, Tup R n P →ₗ[R] Tup R n Q} (hA : Chain A) (hB : Chain B)
    (b : ∀ n, (Fin (n+1) → P) → Q) (c : Tup R 0 P) : d (join A B b 0 c) = A 0 c - B 0 c := by
  suffices h : d ∘ₗ join A B b 0 = A 0 - B 0 from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  rw [LinearMap.comp_apply,join_one,d_cone_zero,map_sub,hA.sum,hB.sum]
  simp

theorem join_step {A B : ∀ n, Tup R n P →ₗ[R] Tup R n Q} (hA : Chain A) (hB : Chain B)
    (b : ∀ n, (Fin (n+1) → P) → Q) : ∀ (n : ℕ) (c : Tup R (n+1) P),
    d (join A B b (n+1) c) + join A B b n (d c) = A (n+1) c - B (n+1) c
  | 0, c => by
    suffices h : d ∘ₗ join A B b 1 + join A B b 0 ∘ₗ d = A 1 - B 1 from LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,join_more,d_cone]
    rw [d_sub,d_sub,hA.step,hB.step,join_zero hA hB]
    simp
  | n+1, c => by
    suffices h : d ∘ₗ join A B b (n+2) + join A B b (n+1) ∘ₗ d = A (n+2) - B (n+2) from
      LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    have k := join_step hA hB b n (d (single v 1))
    rw [d_d,map_zero,add_zero] at k
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,join_more,d_cone]
    rw [d_sub,d_sub,hA.step,hB.step,k]
    simp

theorem join_push {A B : ∀ n, Tup R n P →ₗ[R] Tup R n Q} {A' B' : ∀ n, Tup R n P' →ₗ[R] Tup R n Q'}
    {b : ∀ n, (Fin (n+1) → P) → Q} {b' : ∀ n, (Fin (n+1) → P') → Q'} (g : P → P') (h : Q → Q')
    (ha : ∀ n c, push h (A n c) = A' n (push g c)) (hb : ∀ n c, push h (B n c) = B' n (push g c))
    (apex : ∀ n v, h (b n v) = b' n (g ∘ v)) : ∀ (n : ℕ) (c : Tup R n P),
    push h (join A B b n c) = join A' B' b' n (push g c)
  | 0, c => by
    suffices h : push h ∘ₗ join A B b 0 = join A' B' b' 0 ∘ₗ push g from LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_one,join_one,join_one,push_cone,
      map_sub,ha,hb,push_one,apex]
  | n+1, c => by
    suffices h : push h ∘ₗ join A B b (n+1) = join A' B' b' (n+1) ∘ₗ push g from
      LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_one,join_more,join_more,push_cone,
      push_sub,push_sub,ha,hb,join_push g h ha hb apex n,push_one,apex,push_d,push_one]

/-- Subdivision: cone the subdivided faces from a centre. -/
def cut (b : ∀ n, (Fin (n+1) → P) → P) : ∀ n, Tup R n P →ₗ[R] Tup R n P
  | 0 => LinearMap.id
  | n+1 => lin fun v => cone (b (n+1) v) (cut b n (face v))

lemma cut_more (b : ∀ n, (Fin (n+1) → P) → P) (v : Fin (n+2) → P) :
    cut b (n+1) (single v (1:R)) = cone (b (n+1) v) (cut b n (d (single v 1))) := by
  rw [d_one]; exact lin_one _ _

theorem cut_step (b : ∀ n, (Fin (n+1) → P) → P) : ∀ (n : ℕ) (c : Tup R (n+1) P),
    d (cut b (n+1) c) = cut b n (d c)
  | 0, c => by
    suffices h : d ∘ₗ cut b 1 = cut b 0 ∘ₗ d from LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,cut_more,d_cone_zero]
    change d (single v 1) - aug (d (single v 1)) • _ = d (single v 1)
    rw [aug_d,zero_smul,sub_zero]
  | n+1, c => by
    suffices h : d ∘ₗ cut b (n+2) = cut b (n+1) ∘ₗ d from LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,cut_more,d_cone,cut_step b n,d_d]
    simp

lemma cut_chain (b : ∀ n, (Fin (n+1) → P) → P) : Chain (cut (R := R) b) := ⟨cut_step b,fun _ => rfl⟩

theorem cut_push {b : ∀ n, (Fin (n+1) → P) → P} {b' : ∀ n, (Fin (n+1) → Q) → Q} (g : P → Q)
    (apex : ∀ n v, g (b n v) = b' n (g ∘ v)) : ∀ (n : ℕ) (c : Tup R n P),
    push g (cut b n c) = cut b' n (push g c)
  | 0, _ => rfl
  | n+1, c => by
    suffices h : push g ∘ₗ cut b (n+1) = cut b' (n+1) ∘ₗ push g from LinearMap.congr_fun h c
    refine ext_one fun v => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_one,cut_more,cut_more,push_cone,
      cut_push g apex n,apex,push_d,push_one]

end
end Kinsey.TopologyOfSurfaces.Chapter09.Tuples
