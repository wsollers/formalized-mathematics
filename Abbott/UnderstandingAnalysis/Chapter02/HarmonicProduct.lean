import Abbott.UnderstandingAnalysis.Chapter02.ConditionalProducts
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def HarmonicPartial (n : ℕ) : ℝ := ∑ k ∈ Finset.range n,1/(k+1:ℝ)

theorem HarmonicPartialNonnegative (n : ℕ) : 0≤HarmonicPartial n := Finset.sum_nonneg (fun _ _ => by positivity)

theorem HarmonicPartialAtLeastOne (n : ℕ) (hn : 1≤n) : 1≤HarmonicPartial n := by
  have hh : HarmonicPartial 1≤HarmonicPartial n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => by positivity)
  simpa [HarmonicPartial] using hh

noncomputable def HarmonicProductMagnitude (n : ℕ+) : ℝ := 2*HarmonicPartial n/(n+1:ℝ)

theorem HarmonicProductMagnitudeAntitone : Antitone HarmonicProductMagnitude := by
  apply Abbott.UnderstandingAnalysis.Chapter01.PositiveAntitoneOfSucc
  intro n
  have hH := HarmonicPartialAtLeastOne n n.pos
  have hs : HarmonicPartial ((n:ℕ)+1)=HarmonicPartial n+1/(n+1:ℝ) := Finset.sum_range_succ _ _
  simp only [HarmonicProductMagnitude,PNat.add_coe,PNat.val_ofNat,Nat.cast_add,Nat.cast_one]
  rw [hs]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hd : (1/(n+1:ℝ))*((n:ℝ)+1)=1 := div_mul_cancel₀ _ (by positivity)
  nlinarith

theorem HarmonicProductMagnitudeZero : Tendsto HarmonicProductMagnitude atTop (𝓝 0) := by
  have hrec : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) := by
    convert PositiveReciprocalTendstoZero.comp PositiveSuccTendsto using 1
    funext n
    simp only [Function.comp_def,PNat.mk_coe,Nat.cast_add,Nat.cast_one]
  have hc := hrec.cesaro.comp PositiveValTendsto
  have hupper : Tendsto (fun n : ℕ+ => 2*(HarmonicPartial n/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_comm,HarmonicPartial,mul_zero,zero_mul] using hc.const_mul 2
  apply squeeze_zero _ _ hupper
  · intro n
    exact div_nonneg (mul_nonneg (by norm_num) (HarmonicPartialNonnegative n)) (by positivity)
  · intro n
    change 2*HarmonicPartial n/(n+1:ℝ)≤2*(HarmonicPartial n/(n:ℝ))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (HarmonicPartialNonnegative n))
      (by positivity) (by linarith)

theorem HarmonicConvolutionMagnitude (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),1/((k+1:ℝ)*(n-k+1:ℕ)))=2*HarmonicPartial (n+1)/(n+2:ℝ) := by
  have hterm (k : ℕ) (hk : k∈Finset.range (n+1)) :
      1/((k+1:ℝ)*(n-k+1:ℕ))=(1/(k+1:ℝ)+(1:ℝ)/(n-k+1:ℕ))/(n+2:ℝ) := by
    have hk' : k≤n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
    have he : (k+1:ℝ)+(n-k+1:ℕ)=(n+2:ℝ) := by exact_mod_cast (show k+1+(n-k+1)=n+2 by omega)
    rw [← he]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  have hs : (∑ k ∈ Finset.range (n+1),(1/(k+1:ℝ)+(1:ℝ)/(n-k+1:ℕ))/(n+2:ℝ))=
      ((∑ k ∈ Finset.range (n+1),1/(k+1:ℝ))+(∑ k ∈ Finset.range (n+1),(1:ℝ)/(n-k+1:ℕ)))/(n+2:ℝ) := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
  rw [hs]
  have hr : (∑ k ∈ Finset.range (n+1),(1:ℝ)/(n-k+1:ℕ))=HarmonicPartial (n+1) := by
    have hh := Finset.sum_range_reflect (fun k : ℕ => 1/(k+1:ℝ)) (n+1)
    simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,HarmonicPartial] using hh
  rw [hr]
  change (HarmonicPartial (n+1)+HarmonicPartial (n+1))/(n+2:ℝ)=_
  ring

theorem AlternatingHarmonicProductFormula (n : ℕ) :
    CauchyProduct (AlternatingTerm (fun k : ℕ+ => 1/(k:ℝ)))
      (AlternatingTerm (fun k : ℕ+ => 1/(k:ℝ))) n=
      (-1:ℝ)^n*(2*HarmonicPartial (n+1)/(n+2:ℝ)) := by
  rw [CauchyProductTermFormula,← HarmonicConvolutionMagnitude,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
  simp only [AlternatingTerm,Nat.succPNat_coe,Nat.cast_succ,Nat.succ_eq_add_one]
  have he : k+1+1+(n-k+1+1)=n+4 := by omega
  calc
    _ = ((-1:ℝ)^(k+1+1)*(-1:ℝ)^(n-k+1+1))*
        (1/((k+1:ℝ)*(((n-k:ℕ):ℝ)+1))) := by simp only [one_div,mul_inv_rev]; ring
    _ = _ := by rw [← pow_add,he,pow_add]; norm_num

theorem theorem_P096L019 : ∃ a b : ℕ+ → ℝ,
    ConditionallyConvergentSeries a ∧ ConditionallyConvergentSeries b ∧
    ∃ L,Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,CauchyProduct a b k) atTop (𝓝 L) := by
  let a := AlternatingTerm (fun k : ℕ+ => 1/(k:ℝ))
  refine ⟨a,a,theorem_P086L087,theorem_P086L087,?_⟩
  obtain ⟨L,hL⟩ := theorem_2_7_7 HarmonicProductMagnitude HarmonicProductMagnitudeAntitone HarmonicProductMagnitudeZero
  refine ⟨L,?_⟩
  have ht := OrderedSumNatBridge _ L hL
  have he : (fun k : ℕ => AlternatingTerm HarmonicProductMagnitude k.succPNat)=CauchyProduct a a := by
    funext k
    rw [AlternatingHarmonicProductFormula]
    simp [AlternatingTerm,HarmonicProductMagnitude,Nat.succPNat_coe,pow_add]
    ring
  simpa only [he] using ht
abbrev TwoConditionalSeriesCanHaveConvergentCauchyProduct := theorem_P096L019

end Abbott.UnderstandingAnalysis.Chapter02
