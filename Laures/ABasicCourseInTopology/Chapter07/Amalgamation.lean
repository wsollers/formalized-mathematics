import Laures.ABasicCourseInTopology.Chapter07.Based
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Monoid.Coprod Subgroup
universe u
variable {W U V X T : Type u} [Group W] [Group U] [Group V] [Group X] [Group T]

theorem example_7_2_3_trivial [Subsingleton W] (a : W →* U) (b : W →* V) :
    GroupPushout a b (inl : U →* Monoid.Coprod U V) inr := by
  constructor
  · exact MonoidHom.ext fun w => by rw [Subsingleton.elim w 1,map_one,map_one]
  · exact fun f g _ => ⟨lift f g,⟨rfl,rfl⟩,fun _ h => lift_unique h.1 h.2⟩
abbrev FreeSumPushout := @example_7_2_3_trivial

abbrev p145_l18 (U V : Type*) [Group U] [Group V] := Monoid.Coprod U V
abbrev WordQuotient := p145_l18

theorem p145_l21 (a b : U) (c d : V) :
    (inl (a*b) : Monoid.Coprod U V) = inl a * inl b ∧
    (inr (c*d) : Monoid.Coprod U V) = inr c * inr d ∧
    (inl (1 : U) : Monoid.Coprod U V) = 1 ∧ (inr (1 : V) : Monoid.Coprod U V) = 1 :=
  ⟨map_mul _ _ _,map_mul _ _ _,map_one _,map_one _⟩
abbrev FactorContractions := @p145_l21

theorem p145_l25 (s t : FreeMonoid (U ⊕ V)) :
    mk (s*t) = mk s * mk t ∧ (mk (1 : FreeMonoid (U ⊕ V)) : Monoid.Coprod U V) = 1 :=
  ⟨map_mul _ _ _,map_one _⟩
abbrev WordMultiplication := @p145_l25

theorem p145_l31 (f : U →* T) (g : V →* T) (w : FreeMonoid (U ⊕ V)) :
    lift f g (mk w) = FreeMonoid.lift (Sum.elim f g) w := lift_apply_mk f g w
abbrev WordEvaluation := @p145_l31

def p145_l36 (a : W →* U) (b : W →* V) : Set (Monoid.Coprod U V) :=
  Set.range fun w => inl (a w) * (inr (b w))⁻¹
abbrev AmalgamationRelations (a : W →* U) (b : W →* V) := p145_l36 a b

theorem p146_l04 (a : W →* U) (b : W →* V) (f : U →* T) (g : V →* T)
    (e : f.comp a = g.comp b) : normalClosure (AmalgamationRelations a b) ≤ (lift f g).ker := by
  apply normalClosure_le_normal
  rintro _ ⟨w,rfl⟩
  rw [SetLike.mem_coe,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  exact DFunLike.congr_fun e w
abbrev KillAmalgamationRelators := @p146_l04

abbrev p146_l08 := @Subgroup.normalClosure_eq_self
abbrev ClosureOfNormalSubgroup := @p146_l08
abbrev p146_l09 := @Subgroup.normalClosure_eq_iInf
abbrev IntersectionOfNormalOvergroups := @p146_l09

abbrev amalgam (a : W →* U) (b : W →* V) :=
  QuotientGroup.mk' (normalClosure (AmalgamationRelations a b))

theorem example_7_2_3 (a : W →* U) (b : W →* V) :
    GroupPushout a b ((amalgam a b).comp inl) ((amalgam a b).comp inr) := by
  constructor
  · apply MonoidHom.ext
    intro w
    change amalgam a b (inl (a w)) = amalgam a b (inr (b w))
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_range_self w))
  · intro T _ f g e
    let d := QuotientGroup.lift _ (lift f g) (p146_l04 a b f g e)
    refine ⟨d,⟨rfl,rfl⟩,?_⟩
    rintro m ⟨l,r⟩
    apply QuotientGroup.monoidHom_ext
    exact Monoid.Coprod.hom_ext l r
abbrev AmalgamatedSum := @example_7_2_3

def GroupPushout.iso {a : W →* U} {b : W →* V} {i : U →* X} {j : V →* X}
    {s : U →* T} {t : V →* T} (p : GroupPushout a b i j) (q : GroupPushout a b s t) :
    X ≃* T := by
  let f := (p.desc s t q.comm).choose
  let g := (q.desc i j p.comm).choose
  obtain ⟨l,r⟩ := (p.desc s t q.comm).choose_spec.1
  obtain ⟨u,v⟩ := (q.desc i j p.comm).choose_spec.1
  change f.comp i = s at l
  change f.comp j = t at r
  change g.comp s = i at u
  change g.comp t = j at v
  have gf : g.comp f = MonoidHom.id _ := p.ext
    (by rw [MonoidHom.comp_assoc,l,u]; rfl) (by rw [MonoidHom.comp_assoc,r,v]; rfl)
  have fg : f.comp g = MonoidHom.id _ := q.ext
    (by rw [MonoidHom.comp_assoc,u,l]; rfl) (by rw [MonoidHom.comp_assoc,v,r]; rfl)
  exact { toFun := f, invFun := g, left_inv := DFunLike.congr_fun gf,
          right_inv := DFunLike.congr_fun fg, map_mul' := f.map_mul }

section Reduced
open Monoid.CoprodI

theorem alternating (a : U) (b : V) (ha : a ≠ 1) (hb : b ≠ 1) :
    (inl a * inr b : Monoid.Coprod U V) ≠ inr b * inl a ∧
      Function.Injective (fun n : ℕ => (inl a * inr b : Monoid.Coprod U V)^n) := by
  classical
  let M : Bool → Type u := fun i => if i then U else V
  letI : ∀ i, Group (M i) := by intro i; cases i <;> first | exact ‹Group U› | exact ‹Group V›
  let φ : Monoid.Coprod U V →* Monoid.CoprodI M :=
    Monoid.Coprod.lift (of (i := true)) (of (i := false))
  let x : M true := a
  let y : M false := b
  have hx : x ≠ 1 := ha
  have hy : y ≠ 1 := hb
  let ab := (inl a * inr b : Monoid.Coprod U V)
  have hφ : φ ab = of x * of y := map_mul φ _ _
  have unique : Function.Injective (Word.prod : Word M → Monoid.CoprodI M) :=
    (Word.equiv (M := M)).symm.injective
  have length (n : ℕ) : ∃ w : Word M, w.fstIdx ≠ some false ∧
      w.toList.length = 2*n ∧ w.prod = φ (ab^n) := by
    induction n with
    | zero => exact ⟨Word.empty,by simp [Word.fstIdx],rfl,by simp⟩
    | succ n ih =>
      obtain ⟨w,h,k,e⟩ := ih
      exact ⟨Word.cons x (Word.cons y w h hy) (by simp) hx,by simp,
        by simp [k]; omega,by simp [e,pow_succ',hφ,mul_assoc]⟩
  constructor
  · intro e
    obtain ⟨w,h,_,p⟩ := length 1
    let v : Word M := Word.cons y (Word.cons x Word.empty (by simp [Word.fstIdx]) hx) (by simp) hy
    have eq : w = v := unique (by rw [p,pow_one,show ab = _ from e,map_mul]; simp [v]; rfl)
    exact h (by rw [eq]; simp [v])
  · intro m n e
    obtain ⟨w,_,l,p⟩ := length m
    obtain ⟨v,_,k,q⟩ := length n
    have eq := unique (p.trans ((congrArg φ e).trans q.symm))
    rw [eq,k] at l
    omega

theorem exercise_7_2_118_nonabelian (U V : Type u) [Group U] [Group V]
    [Nontrivial U] [Nontrivial V] :
    ∃ a b : Monoid.Coprod U V, a * b ≠ b * a := by
  obtain ⟨a,ha⟩ := exists_ne (1 : U)
  obtain ⟨b,hb⟩ := exists_ne (1 : V)
  exact ⟨_,_,(alternating a b ha hb).1⟩
abbrev FreeSumNonabelian := exercise_7_2_118_nonabelian

theorem exercise_7_2_118_infinite (U V : Type u) [Group U] [Group V]
    [Nontrivial U] [Nontrivial V] : Infinite (Monoid.Coprod U V) := by
  obtain ⟨a,ha⟩ := exists_ne (1 : U)
  obtain ⟨b,hb⟩ := exists_ne (1 : V)
  exact Infinite.of_injective _ (alternating a b ha hb).2
abbrev FreeSumInfinite := exercise_7_2_118_infinite
end Reduced

end Laures.ABasicCourseInTopology.Chapter07
