import Kinsey.TopologyOfSurfaces.Chapter07.Descent
import Mathlib.Algebra.Group.Fin.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07
noncomputable section

variable {V E : Type} [AddCommGroup V] [AddCommGroup E]

/-- Cone on an oriented graph. Coordinates are base edges and rays from
the apex; the apex coefficient is last. -/
def sectors (d : E →ₗ[ℤ] V) : E →ₗ[ℤ] E × V :=
  LinearMap.id.prod (-d)

def spokes (d : E →ₗ[ℤ] V) (a : V →ₗ[ℤ] ℤ) : E × V →ₗ[ℤ] V × ℤ :=
  integral (fun z => (d z.1 + z.2,-a z.2)) (by
    intros; ext <;> simp <;> abel)

lemma coneAnswer (d : E →ₗ[ℤ] V) (a : V →ₗ[ℤ] ℤ) (h : ∀ x, a (d x) = 0) :
    Answer (spokes d a) (sectors d) Null Null ℤ := by
  refine ⟨computation_6_15_3a _ _ (by simp) (fun x hx => congrArg Prod.fst hx),?_,?_⟩
  · apply exactResult
    · intro x
      simp [spokes,sectors,h]
    · rintro ⟨x,y⟩ he
      have hh : d x + y = 0 := congrArg Prod.fst he
      exact ⟨x,Prod.ext rfl (eq_neg_of_add_eq_zero_right hh).symm⟩
  · apply computation_6_15 _ _ (by simp)
      (integral (fun z : V × ℤ => a z.1 + z.2) (by intros; simp; abel))
    · exact fun n => ⟨(0,n),rfl,by simp⟩
    · rintro ⟨y,n⟩ _
      constructor
      · intro hy
        exact ⟨(0,y),Prod.ext (by simp [spokes]) (eq_neg_of_add_eq_zero_right hy).symm⟩
      · rintro ⟨⟨x,z⟩,he⟩
        change (d x + z,-a z) = (y,n) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        simp [h]

def side : ℤ →ₗ[ℤ] ℤ × ℤ :=
  integral (fun n => (-n,n)) (by intros; simp [add_comm])

abbrev Six := Fin 6 → ℤ

def rimSix : Six →ₗ[ℤ] Six :=
  integral (fun z i => z (i-1) - z i) (by intros; funext i; simp; abel)

def sumSix : Six →ₗ[ℤ] ℤ :=
  integral (fun z => ∑ i, z i) (by intros; simp [Finset.sum_add_distrib])

def sumTwo : ℤ × ℤ →ₗ[ℤ] ℤ :=
  integral (fun z => z.1 + z.2) (by intros; simp; abel)

theorem exercise_8_1_triangle : Answer (spokes side sumTwo) (sectors side) Null Null ℤ :=
  coneAnswer _ _ (by intro n; simp [side,sumTwo])
abbrev FilledTriangleGroups := exercise_8_1_triangle

theorem exercise_8_1_flags : Answer (spokes rimSix sumSix) (sectors rimSix) Null Null ℤ := by
  apply coneAnswer
  intro z
  change ∑ i : Fin 6, (z (i-1) - z i) = 0
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.subRight (1 : Fin 6)) z
abbrev SixSectorGroups := exercise_8_1_flags

def Iso (K L : Window) := Nonempty (K.H ≃ₗ[ℤ] L.H)

lemma Iso.symm {K L : Window} : Iso K L → Iso L K := fun ⟨e⟩ => ⟨e.symm⟩
lemma Iso.trans {K L M : Window} : Iso K L → Iso L M → Iso K M :=
  fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩

structure PlaneChain where
  F : Type
  E : Type
  V : Type
  [faces : AddCommGroup F]
  [edges : AddCommGroup E]
  [points : AddCommGroup V]
  b : F →ₗ[ℤ] E
  d : E →ₗ[ℤ] V
  sq : ∀ z, d (b z) = 0

attribute [instance] PlaneChain.faces PlaneChain.edges PlaneChain.points

def PlaneChain.top (P : PlaneChain) : Window :=
  { U := Null, C := P.F, L := P.E, d := P.b, b := 0, square := by simp }
def PlaneChain.mid (P : PlaneChain) : Window :=
  { U := P.F, C := P.E, L := P.V, d := P.d, b := P.b, square := P.sq }
def PlaneChain.base (P : PlaneChain) : Window :=
  { U := P.E, C := P.V, L := Null, d := 0, b := P.d, square := by simp }

def Same (P Q : PlaneChain) := Iso P.top Q.top ∧ Iso P.mid Q.mid ∧ Iso P.base Q.base

lemma Same.symm {P Q : PlaneChain} (h : Same P Q) : Same Q P :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
lemma Same.trans {P Q R : PlaneChain} (h : Same P Q) (k : Same Q R) : Same P R :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩

def triangle : PlaneChain :=
  { F := ℤ, E := ℤ × ℤ × ℤ, V := (ℤ × ℤ) × ℤ, b := sectors side,
    d := spokes side sumTwo, sq := exercise_8_1_triangle.2.1.1 }

def fan : PlaneChain :=
  { F := Six, E := Six × Six, V := Six × ℤ, b := sectors rimSix,
    d := spokes rimSix sumSix, sq := exercise_8_1_flags.2.1.1 }

theorem exercise_8_1 : Same triangle fan := by
  obtain ⟨⟨_,⟨a⟩⟩,⟨_,⟨b⟩⟩,_,⟨c⟩⟩ := exercise_8_1_triangle
  obtain ⟨⟨_,⟨d⟩⟩,⟨_,⟨e⟩⟩,_,⟨f⟩⟩ := exercise_8_1_flags
  exact ⟨⟨a.trans d.symm⟩,⟨b.trans e.symm⟩,⟨c.trans f.symm⟩⟩
abbrev TriangleAndFlagsAgree := exercise_8_1

end
end Kinsey.TopologyOfSurfaces.Chapter08
