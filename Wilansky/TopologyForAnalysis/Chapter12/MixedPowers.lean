import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology

-- The two occurrences of a sequence space have the same group but different topologies.
def Frozen (n : ℕ) := ℕ → ZMod n
instance (n : ℕ) : AddCommGroup (Frozen n) := inferInstanceAs (AddCommGroup (ℕ → ZMod n))
instance (n : ℕ) : TopologicalSpace (Frozen n) := ⊥
instance (n : ℕ) : DiscreteTopology (Frozen n) := ⟨rfl⟩

abbrev FrozenBinaryProduct := Frozen 2 × (ℕ → ZMod 3)
abbrev FrozenTernaryProduct := (ℕ → ZMod 2) × Frozen 3

private def firstBlock (x : ℕ → ZMod 2) : ZMod 3 :=
  if x 0 = 0 then 0 else if x 1 = 0 then 1 else 2

private def remainingBits (x : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  if x 0 = 0 then fun k => x (k+1) else fun k => x (k+2)

private def prependBit (bit : ZMod 2) (x : ℕ → ZMod 2) : ℕ → ZMod 2
  | 0 => bit
  | k+1 => x k

private def parseBits (x : ℕ → ZMod 2) : ℕ → ZMod 3
  | 0 => firstBlock x
  | n+1 => parseBits (remainingBits x) n

private theorem boundaryEmpty (i : ℕ) :
    frontier {x : ℕ → ZMod 2 | x i = 0} = ∅ :=
  ((isClopen_discrete {(0 : ZMod 2)}).preimage
    (continuous_apply i : Continuous fun x : ℕ → ZMod 2 => x i)).frontier_eq

private theorem parseContinuous : Continuous parseBits := by
  have nextContinuous : Continuous remainingBits := by
    unfold remainingBits
    exact Continuous.if (by rw [boundaryEmpty]; simp)
      (continuous_pi fun _ => continuous_apply _) (continuous_pi fun _ => continuous_apply _)
  apply continuous_pi
  intro n
  induction n with
  | zero =>
    simp only [parseBits,firstBlock]
    exact Continuous.if (by rw [boundaryEmpty]; simp) continuous_const
      (Continuous.if (by rw [boundaryEmpty]; simp) continuous_const continuous_const)
  | succ n previous => exact previous.comp nextContinuous

private theorem parseInjective : Function.Injective parseBits := by
  have bit (n : ℕ) (x y : ℕ → ZMod 2) (equal : parseBits x = parseBits y) : x n = y n := by
    induction n using Nat.strong_induction_on generalizing x y with
    | h n previous =>
      have first : firstBlock x = firstBlock y := congrFun equal 0
      have tailEqual : parseBits (remainingBits x) = parseBits (remainingBits y) :=
        funext fun i => congrFun equal (i+1)
      have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases binary (x 0) with xzero | xone <;> rcases binary (y 0) with yzero | yone
      · cases n with
        | zero => exact xzero.trans yzero.symm
        | succ k => simpa [remainingBits,xzero,yzero] using previous k (by omega) _ _ tailEqual
      · simp [firstBlock,xzero,yone] at first
        split at first <;> exact absurd first (by decide)
      · simp [firstBlock,xone,yzero] at first
        split at first <;> exact absurd first (by decide)
      cases n with
      | zero => exact xone.trans yone.symm
      | succ k =>
        cases k with
        | zero =>
          rcases binary (x 1) with hx|hx <;> rcases binary (y 1) with hy|hy <;>
            simp [firstBlock,xone,yone,hx,hy] at first ⊢ <;> exact absurd first (by decide)
        | succ j => simpa [remainingBits,xone,yone] using previous j (by omega) _ _ tailEqual
  exact fun x y equal => funext fun n => bit n x y equal

private theorem parseSurjective : Function.Surjective parseBits := by
  have prependBlock (a : ZMod 3) (x : ℕ → ZMod 2) :
      ∃ y, firstBlock y = a ∧ remainingBits y = x := by
    have ternary : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases ternary a with rfl|rfl|rfl
    · exact ⟨prependBit 0 x,by simp [firstBlock,prependBit],by simp [remainingBits,prependBit]⟩
    · exact ⟨prependBit 1 (prependBit 0 x),by simp [firstBlock,prependBit],
        by simp [remainingBits,prependBit]⟩
    exact ⟨prependBit 1 (prependBit 1 x),by simp [firstBlock,prependBit],
      by simp [remainingBits,prependBit]⟩
  intro target
  let agrees (n : ℕ) (t : ℕ → ZMod 3) := {x | ∀ i < n, parseBits x i = t i}
  have partialSolution (n : ℕ) (t : ℕ → ZMod 3) : (agrees n t).Nonempty := by
    induction n generalizing t with
    | zero => exact ⟨0,by simp [agrees]⟩
    | succ n previous =>
      obtain ⟨x,tailMatches⟩ := previous (fun k => t (k+1))
      obtain ⟨y,first,tail⟩ := prependBlock (t 0) x
      refine ⟨y,?_⟩
      rintro (_|i) smaller
      · exact first
      rw [parseBits,tail]
      exact tailMatches i (Nat.lt_of_succ_lt_succ smaller)
  have closed (n : ℕ) : IsClosed (agrees n target) := by
    simp only [agrees,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp parseContinuous) continuous_const
  obtain ⟨x,all⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => agrees n target) (fun _ _ member i less => member i (by omega))
    (fun n => partialSolution n target) (closed 0).isCompact closed
  exact ⟨x,funext fun i => mem_iInter.mp all (i+1) i (Nat.lt_succ_self i)⟩

theorem problem_12_1_202_space : Nonempty (FrozenBinaryProduct ≃ₜ FrozenTernaryProduct) := by
  let code := Equiv.ofBijective parseBits ⟨parseInjective,parseSurjective⟩
  let cantor := Continuous.homeoOfEquivCompactToT2 (f := code) parseContinuous
  let frozen := Homeomorph.ofDiscrete (show Frozen 2 ≃ Frozen 3 from code)
  exact ⟨(Homeomorph.prodCongr frozen cantor.symm).trans (Homeomorph.prodComm _ _)⟩
abbrev MixedFinitePowersHomeomorphic := problem_12_1_202_space -- 271:13-19

def problem_12_1_202_group : FrozenBinaryProduct ≃+ FrozenTernaryProduct where
  toFun := fun p => p
  invFun := fun p => p
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
abbrev MixedFinitePowersAlgebraicallyIsomorphic := problem_12_1_202_group -- 271:13-19

theorem problem_12_1_202_incompatible :
    ¬ ∃ f : FrozenTernaryProduct ≃+ FrozenBinaryProduct, Continuous f := by
  rintro ⟨f,regular⟩
  let includeBits (x : ℕ → ZMod 2) : FrozenTernaryProduct := (x,0)
  have regularBits : Continuous includeBits := continuous_id.prodMk continuous_const
  have kernel : (fun x => (f (includeBits x)).1) ⁻¹' {(0 : Frozen 2)} = {0} := by
    ext x
    change (f (includeBits x)).1 = 0 ↔ x = 0
    have atZero : (f (includeBits 0)).1 = 0 := congrArg Prod.fst (map_zero f)
    refine ⟨fun first => ?_,by rintro rfl; exact atZero⟩
    have doubles : ∀ a : ZMod 2, a + a = 0 := by decide
    have noDouble : ∀ a : ZMod 3, a + a = 0 → a = 0 := by decide
    have twice : includeBits x + includeBits x = 0 := Prod.ext (funext fun i => doubles (x i))
      (zero_add _)
    have mapped := congrArg (fun z => (f z).2) twice
    simp only [map_add,map_zero,Prod.snd_add,Prod.snd_zero] at mapped
    have second : (f (includeBits x)).2 = 0 := funext fun i => noDouble _ (congrFun mapped i)
    have trivial : includeBits x = 0 := f.injective ((Prod.ext first second).trans (map_zero f).symm)
    exact congrArg Prod.fst trivial
  have opened := (isOpen_discrete {(0 : Frozen 2)}).preimage
    (continuous_fst.comp (regular.comp regularBits))
  exact Chapter06.singletonNotOpen (0 : ℕ → ZMod 2) (kernel ▸ opened)
abbrev MixedFinitePowersNotTopologicallyIsomorphic := problem_12_1_202_incompatible -- 271:19-22

end Wilansky.TopologyForAnalysis.Chapter12
