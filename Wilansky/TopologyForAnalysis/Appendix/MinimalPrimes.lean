import Wilansky.TopologyForAnalysis.Chapter02.ClopenBases
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter02

abbrev MinimalPrimeSpace (R : Type*) [CommRing R] :=
  {p : PrimeSpectrum R // IsMinimalPrime p.asIdeal}

variable {R : Type*} [CommRing R]

-- In the localization at a minimal prime every element of that prime
-- is nilpotent. Clearing the denominator need not kill the first power.
private theorem annihilatePower (p : MinimalPrimeSpace R) {a : R}
    (member : a ∈ p.val.asIdeal) : ∃ b ∉ p.val.asIdeal, ∃ n : ℕ, b * a ^ n = 0 := by
  let P := p.val.asIdeal
  haveI : P.IsPrime := p.val.isPrime
  let L := Localization.AtPrime P
  have nil : algebraMap R L a ∈ (⊥ : Ideal L).radical := by
    have radical := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L P ⊥ p.property
    rw [Ideal.map_bot] at radical
    rw [radical]
    exact Ideal.mem_map_of_mem _ member
  obtain ⟨n,power⟩ := nil
  rw [Ideal.mem_bot,← map_pow] at power
  obtain ⟨b,zero⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl L _).mp power
  exact ⟨b.val,b.property,n,zero⟩

private def basicTrace (a : R) : Set (MinimalPrimeSpace R) :=
  Subtype.val ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R))

private theorem openTrace (a : R) : IsOpen (basicTrace a) :=
  PrimeSpectrum.isOpen_basicOpen.preimage continuous_subtype_val

private theorem clopenTrace (a : R) : IsClopen (basicTrace a) := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),openTrace a⟩
  intro p outside
  have member : a ∈ p.val.asIdeal := not_not.mp outside
  obtain ⟨b,avoids,n,zero⟩ := annihilatePower p member
  refine Filter.mem_of_superset ((openTrace b).mem_nhds (show p ∈ basicTrace b from avoids)) ?_
  intro q hit missing
  have product : b * a ^ n ∈ q.val.asIdeal := zero.symm ▸ q.val.asIdeal.zero_mem
  exact missing (q.val.isPrime.mem_of_pow_mem n ((q.val.isPrime.mem_or_mem product).resolve_left hit))

-- Supplied proof of the hull-kernel assertion in Table 42.
theorem p385_l63 (R : Type*) [CommRing R] : ZeroDimensional (MinimalPrimeSpace R) := by
  apply clopenLocalTest.mpr
  intro p U hit opened
  obtain ⟨V,ambient,rfl⟩ := isOpen_induced_iff.mp opened
  obtain ⟨_,⟨a,rfl⟩,contains,smaller⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p.val ∈ V from hit) ambient
  exact ⟨basicTrace a,clopenTrace a,contains,preimage_mono smaller⟩
abbrev MinimalPrimeSpectrumHasClopenBasis := @p385_l63

end Wilansky.TopologyForAnalysis.Appendix
