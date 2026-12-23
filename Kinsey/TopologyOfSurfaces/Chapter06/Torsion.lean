import Kinsey.TopologyOfSurfaces.Chapter06.Balls
import Mathlib.Data.ZMod.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

def winding (n : ℕ) : ℤ →ₗ[ℤ] ℤ :=
  integral (fun x => (n : ℤ)*x) (by intros; rw [mul_add])

def residue (n : ℕ) : ℤ →ₗ[ℤ] ZMod n :=
  integral (fun x => (x : ZMod n)) (by intros; simp)

lemma cyclic (n : ℕ) (h : n ≠ 0) :
    Answer (0 : ℤ →ₗ[ℤ] ℤ) (winding n) Null (ZMod n) ℤ := by
  refine ⟨injectiveTop _ (by simp [winding,h]),?_,freeResult _ _ _⟩
  apply computation_6_15 _ _ (fun _ => rfl) (residue n)
  · intro a
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective a
    exact ⟨z,rfl,hz⟩
  · intro x _
    change (x : ZMod n) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨t,ht⟩ => ⟨t,ht.symm⟩,fun ⟨t,ht⟩ => ⟨t,ht.symm⟩⟩

theorem exercise_6_10_1 :
    Answer (0 : ℤ →ₗ[ℤ] ℤ) (winding 2) Null (ZMod 2) ℤ := cyclic 2 (by decide)
abbrev ProjectiveDiscHomology := exercise_6_10_1

theorem figure_6_30 :
    Answer (0 : ℤ →ₗ[ℤ] ℤ) (winding 3) Null (ZMod 3) ℤ := cyclic 3 (by decide)
abbrev TripleSeamHomology := figure_6_30

def klein (p : ℤ) : ℤ →ₗ[ℤ] Pair :=
  integral (fun t => (p*(2*t),2*t)) (by intros; simp [mul_add])

def readKlein (p : ℤ) : Pair →ₗ[ℤ] ℤ × ZMod 2 :=
  integral (fun x => (x.1-p*x.2,(x.2 : ZMod 2))) (by intros; simp [mul_add] <;> ring)

lemma bottleResult (p : ℤ) :
    Answer (0 : Pair →ₗ[ℤ] ℤ) (klein p) Null (ℤ × ZMod 2) ℤ := by
  refine ⟨injectiveTop _ ?_,?_,freeResult _ _ _⟩
  · intro x hx
    have : 2*x = 0 := congrArg Prod.snd hx
    omega
  apply computation_6_15 _ _ (fun _ => rfl) (readKlein p)
  · rintro ⟨a,t⟩
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective t
    exact ⟨(a+p*z,z),rfl,by simp [readKlein,hz]⟩
  · rintro ⟨a,z⟩ _
    change (a-p*z,(z : ZMod 2)) = (0,0) ↔ _
    rw [Prod.mk.injEq,sub_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (a = p*z ∧ (2 : ℤ) ∣ z) ↔ _
    constructor
    · rintro ⟨rfl,t,rfl⟩
      exact ⟨t,rfl⟩
    · rintro ⟨t,ht⟩
      change (p*(2*t),2*t) = (a,z) at ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
      exact ⟨rfl,t,rfl⟩

theorem example_6_19 :
    Answer (0 : Pair →ₗ[ℤ] ℤ) (klein 0) Null (ℤ × ZMod 2) ℤ := bottleResult 0
abbrev KleinBottleHomology := example_6_19

theorem figure_6_28 :
    Answer (0 : Pair →ₗ[ℤ] ℤ) (klein 1) Null (ℤ × ZMod 2) ℤ := bottleResult 1
abbrev TwoCrosscapsHomology := figure_6_28

def shear : Pair ≃ₗ[ℤ] Pair where
  toFun x := (x.1+x.2,x.2)
  invFun x := (x.1-x.2,x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp; omega
  map_smul' r x := by simp [mul_add]

def p144_l07 :
    (Pair ⧸ LinearMap.range (klein 0)) ≃ₗ[ℤ] (Pair ⧸ LinearMap.range (klein 1)) :=
  Submodule.Quotient.equiv _ _ shear (by
    have h (t) : shear (klein 0 t) = klein 1 t := by simp [shear,klein]
    ext x
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,(h t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨klein 0 t,⟨t,rfl⟩,h t⟩)
abbrev KleinPresentationChange := p144_l07

theorem p144_l19 (a b : ℤ) :
    shear (a,b) = (a+b,b) ∧ shear.symm (a,b) = (a-b,b) ∧
    shear.symm (klein 1 a) = klein 0 a := by
  exact ⟨rfl,rfl,by simp [shear,klein]⟩
abbrev InverseOnRepresentatives := p144_l19

/-- Label the single loop by `()`. The two empty words collapse
their entire attaching circles to the unique vertex. -/
def wedgeWords : Fin 3 → List (Unit × Bool) := ![[((),true),((),true)],[],[]]

theorem exercise_6_15 :
    let b := integral (fun x : Triple => 2*x.1) (by intros; simp [mul_add])
    (∀ i, Walk (fun _ : Unit => fun _ => ()) () (wedgeWords i) ()) ∧
    (∀ s t u : ℤ, faces wedgeWords (s • atom 0 + t • atom 1 + u • atom 2) =
      b (s,t,u) • atom ()) ∧
    Answer (0 : ℤ →ₗ[ℤ] ℤ) b Pair (ZMod 2) ℤ := by
  intro b
  refine ⟨?_,?_,?_,?_,freeResult _ _ _⟩
  · intro i
    fin_cases i <;> simp [Walk,wedgeWords]
  · intro s t u
    simp [faces,wedgeWords,rim,signed,b,smul_add,two_mul,add_smul]
  · apply computation_6_15 _ _ (by simp) (integral (fun x : Triple => x.2) (by intros; rfl))
    · exact fun x => ⟨(0,x),by simp [b],rfl⟩
    · rintro ⟨s,x⟩ h
      have hs : s = 0 := by change 2*s = 0 at h; omega
      subst s
      simp [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
  · apply computation_6_15 _ _ (fun _ => rfl) (residue 2)
    · intro t
      obtain ⟨z,hz⟩ := ZMod.intCast_surjective t
      exact ⟨z,rfl,hz⟩
    · intro z _
      change (z : ZMod 2) = 0 ↔ _
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨t,ht⟩ => ⟨(t,0,0),ht.symm⟩,fun ⟨y,hy⟩ => ⟨y.1,hy.symm⟩⟩
abbrev TwoSpheresAndProjectiveDisc := exercise_6_15

end
end Kinsey.TopologyOfSurfaces.Chapter06
