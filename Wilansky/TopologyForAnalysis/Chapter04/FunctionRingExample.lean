import Wilansky.TopologyForAnalysis.Chapter04.RealFunctions
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.SetTheory.Cardinal.Continuum

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Cardinal
open scoped Cardinal

namespace FunctionRingExample

-- Retain just the limits of sequences along a fixed free ultrafilter.
-- Constant sequences supply the principal points of the compact space.
abbrev Index := Finset (Set ℕ)
def tailFilter : Ultrafilter ℕ := Ultrafilter.of atTop
def selected : Set (Ultrafilter Index) :=
  range fun sequence : ℕ → Index => tailFilter.map sequence

theorem principalSelected (a : Index) : (pure a : Ultrafilter Index) ∈ selected := by
  refine ⟨fun _ => a,Ultrafilter.coe_injective ?_⟩
  change Filter.map (fun _ : ℕ => a) (tailFilter : Filter ℕ) = pure a
  exact Filter.map_const

def principalPoint (a : Index) : selected := ⟨pure a,principalSelected a⟩

theorem principalLimit (x : selected) :
    Tendsto principalPoint (x.val : Filter Index) (𝓝 x) :=
  tendsto_subtype_rng.2 (Ultrafilter.tendsto_pure_self x.val)

theorem boundedAtPrincipal (f : C(selected,ℝ)) : ∃ B : ℝ, ∀ a, |f (principalPoint a)| ≤ B := by
  by_contra! unbounded
  choose sequence grows using fun n : ℕ => unbounded (n : ℝ)
  let x : selected := ⟨tailFilter.map sequence,mem_range_self sequence⟩
  have limit : Tendsto (principalPoint ∘ sequence) (tailFilter : Filter ℕ) (𝓝 x) :=
    (principalLimit x).comp tendsto_map
  have small := ((f.continuous.abs.tendsto x).comp limit).eventually
    (eventually_lt_nhds (lt_add_one |f x|))
  obtain ⟨n,large⟩ := exists_nat_gt (|f x| + 1)
  have late : ∀ᶠ i in (tailFilter : Filter ℕ), n ≤ i :=
    Ultrafilter.of_le atTop (eventually_ge_atTop n)
  obtain ⟨i,upper,lower⟩ := (small.and late).exists
  exact upper.not_ge ((large.le.trans (Nat.cast_le.2 lower)).trans (grows i).le)

theorem sameRing : Nonempty (C(Ultrafilter Index,ℝ) ≃+* C(selected,ℝ)) := by
  let inclusion : C(selected,Ultrafilter Index) := ⟨Subtype.val,continuous_subtype_val⟩
  let restrict := ContinuousMap.compRightAlgHom ℝ ℝ inclusion
  refine ⟨RingEquiv.ofBijective restrict ⟨?_,?_⟩⟩
  · intro f g agree
    apply DFunLike.coe_injective
    apply denseRange_pure.equalizer f.continuous g.continuous
    exact funext fun a => DFunLike.congr_fun agree (principalPoint a)
  · intro f
    obtain ⟨B,bound⟩ := boundedAtPrincipal f
    let values : Index → Icc (-B) B := fun a => ⟨f (principalPoint a),abs_le.1 (bound a)⟩
    let extension : C(Ultrafilter Index,ℝ) :=
      ⟨fun u => (Ultrafilter.extend values u).val,
        continuous_subtype_val.comp (continuous_ultrafilter_extend values)⟩
    refine ⟨extension,ContinuousMap.ext fun x => ?_⟩
    have agree : extension ∘ (pure : Index → Ultrafilter Index) = f ∘ principalPoint := by
      funext a
      change (Ultrafilter.extend values (pure a)).val = f (principalPoint a)
      rw [ultrafilter_extend_pure]
    have limit := (extension.continuous.tendsto x.val).comp (Ultrafilter.tendsto_pure_self x.val)
    rw [agree] at limit
    exact tendsto_nhds_unique limit ((f.continuous.tendsto x).comp (principalLimit x))

-- The ultrafilter remembers exactly which coordinates survive finite truncation.
def coordinates (u : Ultrafilter Index) : Set (Set ℕ) := {a | {s : Index | a ∈ s} ∈ u}

theorem allCoordinates : Function.Surjective coordinates := by
  classical
  intro A
  let truncate := fun s : Index => s.filter (· ∈ A)
  let large : Ultrafilter Index := Ultrafilter.of atTop
  refine ⟨large.map truncate,?_⟩
  ext a
  change {s : Index | a ∈ truncate s} ∈ (large : Filter Index) ↔ a ∈ A
  constructor
  · intro present
    obtain ⟨s,inside⟩ := Filter.nonempty_of_mem present
    exact (Finset.mem_filter.1 inside).2
  · intro member
    apply Ultrafilter.of_le (atTop : Filter Index)
    filter_upwards [eventually_ge_atTop ({a} : Index)] with s contains
    exact Finset.mem_filter.2 ⟨contains (Finset.mem_singleton_self a),member⟩

theorem differentSizes : #selected < #(Ultrafilter Index) := by
  have small : #(ℕ → Index) = 𝔠 := by
    rw [mk_arrow,lift_id,lift_id,mk_nat,mk_finset_of_infinite,mk_set_nat,continuum_power_aleph0]
  have large : 𝔠 < #(Set (Set ℕ)) := by
    rw [mk_set,mk_set_nat]
    exact cantor _
  exact (mk_range_le.trans_eq small).trans_lt
    (large.trans_le (mk_le_of_surjective allCoordinates))

end FunctionRingExample
open FunctionRingExample

theorem p075_l30 : T3Space selected ∧ T3Space (Ultrafilter Index) ∧
    #selected < #(Ultrafilter Index) ∧ Nonempty (C(Ultrafilter Index,ℝ) ≃+* C(selected,ℝ)) :=
  ⟨inferInstance,inferInstance,differentSizes,sameRing⟩
abbrev RegularHausdorffFunctionRingDoesNotRecoverCardinality := p075_l30

end Wilansky.TopologyForAnalysis.Chapter04
