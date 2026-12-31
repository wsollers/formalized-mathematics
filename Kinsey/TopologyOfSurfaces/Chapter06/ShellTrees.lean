import Kinsey.TopologyOfSurfaces.Chapter06.Unions

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section
open Chapter05

namespace ShellTrees
variable {V : Type} (parent : V → Option V)

def outward : Links (Option V) V := fun v final => if final then some v else parent v

private def point (v : Option V) : Chain V := v.elim 0 atom
private def up : Chain V →ₗ[ℤ] Chain V := definition_6_7 (fun v => point (parent v))

private lemma upPoint (v : Option V) :
    up parent (point v) = point (v.bind parent) := by
  cases v with
  | none => exact map_zero _
  | some v => exact onAtom (fun i => point (parent i)) v

def shallow : Prop :=
  ∀ v, (((parent v).bind parent).bind parent).bind parent = none

-- Each edge contributes its child minus its parent. In nonroot coordinates
-- the inverse sums the edges on the path back to the root.
private theorem paths (depth : shallow parent) :
    Function.Bijective (forgetRoot.comp (incidence (outward parent))) := by
  let P := up parent
  let d := forgetRoot.comp (incidence (outward parent))
  have formula : d = LinearMap.id - P := by
    apply cells_ext
    intro v
    simp [d,incidence,ends,outward,forgetRoot,P,up,point]
  have stops (x : Chain V) : P (P (P (P x))) = 0 := by
    refine onGenerators (P.comp (P.comp (P.comp P))) ?_ x
    intro v
    change up parent (up parent (up parent (up parent (atom v)))) = 0
    have first : up parent (atom v) = point (parent v) := onAtom (fun i => point (parent i)) v
    rw [first,upPoint,upPoint,upPoint,depth v]
    rfl
  let path (x : Chain V) := x + P x + P (P x) + P (P (P x))
  have left : Function.LeftInverse path d := by
    intro x
    rw [formula]
    simp only [path,LinearMap.sub_apply,LinearMap.id_apply,map_sub,stops]
    abel
  have right : Function.RightInverse path d := by
    intro x
    rw [formula]
    simp only [path,LinearMap.sub_apply,LinearMap.id_apply,map_add,stops]
    abel
  exact ⟨left.injective,right.surjective⟩

-- The loop has zero boundary on either component. Keep the actual tree
-- edges as generators, with a separate vertex for the other component.
def boundary : ℤ × Chain V →ₗ[ℤ] ℤ × Chain (Option V) :=
  (0 : ℤ × Chain V →ₗ[ℤ] ℤ).prod
    ((incidence (outward parent)).comp (LinearMap.snd ℤ ℤ (Chain V)))

theorem groups (depth : shallow parent) :
    Answer (boundary parent) (0 : Pair →ₗ[ℤ] ℤ × Chain V) Pair ℤ Pair := by
  let R := rootCoordinates V
  let d := incidence (outward parent)
  obtain ⟨coordinates,square⟩ := theorem_6_22_coordinates (outward parent)
  have read (x : Chain V) : R (d x) = (0,forgetRoot (d x)) :=
    LinearMap.congr_fun square x
  obtain ⟨unique,onto⟩ := paths parent depth
  refine ⟨freeResult _ _ _,?_,?_⟩
  · apply computation_6_15 _ _ (by simp) (LinearMap.fst ℤ ℤ (Chain V))
    · exact fun n => ⟨(n,0),Prod.ext rfl (map_zero d),rfl⟩
    · rintro ⟨n,x⟩ cycle
      have zero : d x = 0 := congrArg Prod.snd cycle
      have hx : x = 0 := unique (by
        change forgetRoot (d x) = forgetRoot (d 0)
        rw [zero,map_zero])
      subst x
      simp [Prod.ext_iff,eq_comm]
  · let totals : ℤ × Chain (Option V) →ₗ[ℤ] Pair :=
      (LinearMap.fst ℤ ℤ (Chain (Option V))).prod
        ((LinearMap.fst ℤ ℤ (Chain V)).comp (R.comp (LinearMap.snd ℤ ℤ (Chain (Option V)))))
    apply computation_6_15 _ _ (fun _ => rfl) totals
    · rintro ⟨n,m⟩
      obtain ⟨t,ht⟩ := coordinates.2 (m,0)
      exact ⟨(n,t),rfl,Prod.ext rfl (congrArg Prod.fst ht)⟩
    · rintro ⟨n,t⟩ _
      change (n,(R t).1) = (0,0) ↔ ∃ y : ℤ × Chain V, ((0 : ℤ),d y.2) = (n,t)
      constructor
      · intro h
        obtain ⟨x,hx⟩ := onto (R t).2
        refine ⟨(0,x),Prod.ext (congrArg Prod.fst h).symm (coordinates.1 ?_)⟩
        change R (d x) = R t
        rw [read]
        exact Prod.ext (congrArg Prod.snd h).symm hx
      · rintro ⟨⟨_,x⟩,h⟩
        have ht : d x = t := congrArg Prod.snd h
        rw [← ht,read]
        exact Prod.ext (congrArg Prod.fst h).symm rfl

-- Two horizontal edges go from the center to the shells. Vertices 2
-- and 3 start the upper and lower forks; each i from 4 to 31 has parent i / 2.
def forks (i : Fin 32) : Option (Fin 32) :=
  if i.val < 4 then none else some ⟨i.val / 2,by omega⟩

end ShellTrees

open ShellTrees

-- Figure 6.29, printed p. 140 (PDF 146:11–15). The third picture needs
-- one arc across a shell between the two different attachment points.
theorem figure_6_29 :
    Answer (0 : ℤ →ₗ[ℤ] Pair) (0 : Pair →ₗ[ℤ] ℤ) Pair ℤ Pair ∧
    Answer (boundary (fun _ : Unit => none)) (0 : Pair →ₗ[ℤ] ℤ × Chain Unit) Pair ℤ Pair ∧
    Answer (boundary forks) (0 : Pair →ₗ[ℤ] ℤ × Chain (Fin 32)) Pair ℤ Pair :=
  ⟨figure_6_29_core,groups (fun _ : Unit => none) (by unfold shallow; decide),
    groups forks (by unfold shallow; decide +kernel)⟩
abbrev TwoShellsWithAllBranches := figure_6_29

end
end Kinsey.TopologyOfSurfaces.Chapter06
