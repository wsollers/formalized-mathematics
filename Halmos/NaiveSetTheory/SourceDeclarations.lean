import Halmos.NaiveSetTheory.Foundation.RemainingAxioms

/-! Source axioms are registered formula data, not global Lean assumptions. -/

namespace Halmos.NaiveSetTheory.Section01
open Foundation

def axiom_P010L035 : Formula := ExtensionSentence
abbrev Extension := @axiom_P010L035

theorem ExtensionRegistered : SourceInstance Extension := .early .extension

end Halmos.NaiveSetTheory.Section01

namespace Halmos.NaiveSetTheory.Section02
open Foundation

def axiom_P014L013 (p : Formula) : Formula := SpecificationInstance p
abbrev Specification := @axiom_P014L013

theorem SpecificationRegistered (p : Formula) (h : FreeOccurs 0 p) : SourceInstance (Specification p) :=
  .early (.specification p h)

end Halmos.NaiveSetTheory.Section02

namespace Halmos.NaiveSetTheory.Section03
open Foundation

def axiom_P017L013 : Formula := PairingSentence
abbrev Pairing := @axiom_P017L013

theorem PairingRegistered : SourceInstance Pairing := .early .pairing

end Halmos.NaiveSetTheory.Section03

namespace Halmos.NaiveSetTheory.Section04
open Foundation

def axiom_P020L008 : Formula := UnionsSentence
abbrev Unions := @axiom_P020L008

theorem UnionsRegistered : SourceInstance Unions := .early .unions

end Halmos.NaiveSetTheory.Section04

namespace Halmos.NaiveSetTheory.Section05
open Foundation

def axiom_P027L030 : Formula := PowersSentence
abbrev Powers := @axiom_P027L030

theorem PowersRegistered : SourceInstance Powers := .early .powers

end Halmos.NaiveSetTheory.Section05

namespace Halmos.NaiveSetTheory.Section11
open Foundation

def axiom_P052L026 : Formula := InfinitySentence
abbrev Infinity := @axiom_P052L026

theorem InfinityRegistered : SourceInstance Infinity := .infinity

end Halmos.NaiveSetTheory.Section11

namespace Halmos.NaiveSetTheory.Section15
open Foundation

def axiom_P067L020 : Formula := ChoiceSentence
abbrev Choice := @axiom_P067L020

theorem ChoiceRegistered : SourceInstance Choice := .choice

end Halmos.NaiveSetTheory.Section15

namespace Halmos.NaiveSetTheory.Section19
open Foundation

def axiom_P083L014 (p : Formula) : Formula := SubstitutionInstance p
abbrev Substitution := @axiom_P083L014

theorem SubstitutionRegistered (p : Formula) : SourceInstance (Substitution p) := .substitution p

end Halmos.NaiveSetTheory.Section19

namespace Halmos.NaiveSetTheory.Section03
open Foundation

def axiom_P016L004 : Formula := Existential (.equal 0 0)
abbrev ThereExistsASet := @axiom_P016L004

def TemporaryExistenceDerivation : Derivation [] [] ThereExistsASet :=
  .implicationIntro (.implicationElim (.universalElim 0
    (.assumption (List.mem_cons_self ..))) (.equalityRefl 0))

theorem TemporaryExistenceMeaning {D : Type u} (mem : D → D → Prop) (v : Nat → D) :
    Interpret mem v ThereExistsASet ↔ ∃ x : D, x = x := by
  simp only [ThereExistsASet, axiom_P016L004, InterpretExistential, Interpret, Extend]

theorem TemporaryExistenceUsesNoSource : UsedSources TemporaryExistenceDerivation = [] := rfl

end Halmos.NaiveSetTheory.Section03
