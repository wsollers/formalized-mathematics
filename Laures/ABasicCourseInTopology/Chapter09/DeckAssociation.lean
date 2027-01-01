import Laures.ABasicCourseInTopology.Chapter08.Counting
import Laures.ABasicCourseInTopology.Chapter08.Galois
import Laures.ABasicCourseInTopology.Chapter09.Associated
import Laures.ABasicCourseInTopology.Chapter09.Discrete

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open CategoryTheory Chapter05 Chapter08 Topology Bundle
universe u

namespace DeckAssociation
variable {G : Type u} [Group G]

-- Take the discrete topology only on the labels, not on the universal cover.
def Labels (M : Actions G) := M.obj (SingleObj.star G)
local instance labelSpace (M : Actions G) : TopologicalSpace (Labels M) := ⊥
local instance labelDiscrete (M : Actions G) : DiscreteTopology (Labels M) := ⟨rfl⟩
local instance labelAction (M : Actions G) : MulAction G (Labels M) where
  smul g m := M.map (X := SingleObj.star G) (Y := SingleObj.star G) g m
  one_smul m := ConcreteCategory.congr_hom (M.map_id (SingleObj.star G)) m
  mul_smul g k m := ConcreteCategory.congr_hom (M.map_comp (X := SingleObj.star G)
    (Y := SingleObj.star G) (Z := SingleObj.star G) k g) m

variable {B : Type u} [TopologicalSpace B] [ConnectedSpace B] [LocallyPathConnectedSpace B]
  (P : Cover.{u,u} B) (sc : SimplyConnectedSpace P.total)

def associated (M : Actions (Deck P.p)) : Cover.{u,u} B := by
  letI : TopologicalSpace (Deck P.p) := ⊥
  letI : DiscreteTopology (Deck P.p) := ⟨rfl⟩
  letI : ContinuousSMul (Deck P.p) P.total := ⟨(p167_l19 P.p).2.1⟩
  letI : ContinuousSMul (Deck P.p) (Labels M) := ⟨continuous_of_discreteTopology⟩
  have principal : Principal (Deck P.p) P.p := p200_l11 (p := P.p) ⟨P.covering,sc⟩
  exact { total := AssociatedSpace (Deck P.p) P.total (Labels M)
          p := AssociatedProjection principal (Labels M)
          covering := IsFiberBundle.isCoveringMap (p199_l16 (F := Labels M) principal) }

def send {M N : Actions (Deck P.p)} (f : M ⟶ N) :
    OverMap (associated P sc M) (associated P sc N) := by
  let relabel : Labels M → Labels N := f.app (SingleObj.star (Deck P.p))
  have equivariant (g : Deck P.p) (m : Labels M) : relabel (g • m) = g • relabel m :=
    ConcreteCategory.congr_hom (f.naturality (X := SingleObj.star _) (Y := SingleObj.star _) g) m
  let changeLabel : P.total × Labels M → P.total × Labels N := Prod.map id relabel
  have cont : Continuous changeLabel := continuous_fst.prodMk
    ((show Continuous relabel from continuous_of_discreteTopology).comp continuous_snd)
  let paired : GMaps (Deck P.p) (P.total × Labels M) (P.total × Labels N) :=
    ⟨⟨changeLabel,cont⟩,fun g x => Prod.ext rfl (equivariant g x.2)⟩
  exact ⟨exercise_5_1_86 (Deck P.p) paired,by rintro ⟨⟨u,m⟩⟩; rfl⟩

def assemble : Actions (Deck P.p) ⥤ Cover.{u,u} B where
  obj := associated P sc
  map f := send P sc f
  map_id M := by
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨⟨u,m⟩⟩
    rfl
  map_comp f g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨⟨u,m⟩⟩
    rfl

def arrow (M : Actions (Deck P.p)) (m : Labels M) : OverMap P (associated P sc M) :=
  ⟨⟨fun u => project (Deck P.p) (u,m),
    (p096_l26 (Deck P.p) (X := P.total × Labels M)).continuous.comp
      (continuous_id.prodMk continuous_const)⟩,fun _ => rfl⟩

-- A label is uniquely determined over one marked point. Conversely a
-- representative over that point can be moved to it by a deck motion.
def recover (M : Actions (Deck P.p)) : Labels M ≃ (P ⟶ associated P sc M) := by
  letI := sc
  let x := Classical.arbitrary P.total
  apply Equiv.ofBijective (arrow P sc M)
  constructor
  · intro m n same
    have eq := congrArg (fun f : OverMap P (associated P sc M) => f.val x) same
    change project (Deck P.p) (x,m) = project (Deck P.p) (x,n) at eq
    obtain ⟨g,move⟩ := Quotient.exact eq
    have fixed : g.val x = x := congrArg Prod.fst move
    have label : g • n = m := congrArg Prod.snd move
    have identity : g = 1 := deckDeterminedAt P.covering x (e := g) (f := 1) fixed
    rw [identity,one_smul] at label
    exact label.symm
  intro f
  obtain ⟨⟨u,m⟩,rep⟩ := (p096_l26 (Deck P.p) (X := P.total × Labels M)).surjective (f.val x)
  have same : P.p u = P.p x :=
    (congrArg (associated P sc M).p rep).trans (f.property x)
  obtain ⟨g,hg⟩ := (deckQuotient (p := P.p) ⟨P.covering,sc⟩).apply_eq_iff_mem_orbit.mp same
  refine ⟨g⁻¹ • m,(theorem_8_5_13 P (associated P sc M) sc (b := P.p x) ⟨x,rfl⟩).injective ?_⟩
  apply Subtype.ext
  change project (Deck P.p) (x,g⁻¹ • m) = f.val x
  rw [← rep]
  symm
  exact Quotient.sound ⟨g,Prod.ext hg (smul_inv_smul g m)⟩

def recoverAction (M : Actions (Deck P.p)) : M ≅ (homAction P).obj (associated P sc M) := by
  refine NatIso.ofComponents (fun _ => (recover P sc M).toIso) ?_
  intro i j g
  refine ConcreteCategory.hom_ext _ _ fun m => ?_
  apply Subtype.ext
  apply ContinuousMap.ext
  intro u
  let d : Deck P.p := g
  let label : Labels M := m
  change project (Deck P.p) (X := P.total × Labels M) (u,d • label) =
    project (Deck P.p) (X := P.total × Labels M) (d⁻¹ • u,label)
  exact Quotient.sound ⟨d,Prod.ext (smul_inv_smul d u) rfl⟩

def recoverNaturally : 𝟭 (Actions (Deck P.p)) ≅ assemble P sc ⋙ homAction P :=
  NatIso.ofComponents (recoverAction P sc) (fun {_ _} _ =>
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

end DeckAssociation

-- Supplied proof on p. 193. Transport the existing equivalence along
-- the natural comparison, so that its inverse is the actual quotient.
def p200_l09 {B : Type u} [TopologicalSpace B] [ConnectedSpace B] [LocallyPathConnectedSpace B]
    (P : Cover.{u,u} B) (sc : SimplyConnectedSpace P.total) :
    {e : Cover.{u,u} B ≌ Actions (Deck P.p) //
      e.functor = homAction P ∧ e.inverse = DeckAssociation.assemble P sc} := by
  have semilocal := universalImpliesSemilocal (p := P.p) ⟨P.covering,sc⟩
    (deckQuotient (p := P.p) ⟨P.covering,sc⟩).surjective
  letI := corollary_8_5_14 P semilocal sc
  let e := (homAction P).asEquivalence
  let comparison : e.inverse ≅ DeckAssociation.assemble P sc :=
    e.inverse.leftUnitor.symm ≪≫ Iso.compInverseIso (H := e)
      (G := DeckAssociation.assemble P sc) (DeckAssociation.recoverNaturally P sc)
  exact ⟨e.changeInverse comparison,rfl,rfl⟩
abbrev AssociatedInverseToDeckSets := @p200_l09

end Laures.ABasicCourseInTopology.Chapter09
