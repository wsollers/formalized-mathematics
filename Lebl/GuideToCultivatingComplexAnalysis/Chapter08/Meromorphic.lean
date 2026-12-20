import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Cancellation
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Divisors
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Extensions

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Complex Chapter01 Chapter02 Chapter05
open scoped Topology OnePoint
variable {U S T : Set ℂ} {f g : ℂ → ℂ} {μ ν : ℂ → ℕ}

lemma sparseOpen (o : IsOpen U) (h : sparse U S) : IsOpen (U \ S) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  filter_upwards [o.eventually_mem hp.1,eventually_nhdsWithin_iff.mp (h p hp.1)] with z hz t
  exact ⟨hz,by by_cases l : z = p; exact l.symm ▸ hp.2; exact t l⟩

lemma sparsePoles (o : IsOpen U) (h : WithPoles f U S) : sparse U S := by
  intro p hp
  by_cases b : p ∈ S
  · exact h.2.2.1 p b
  exact ((h.2.1.eventually_mem ⟨hp,b⟩).mono fun z hz => hz.2).filter_mono nhdsWithin_le_nhds

def poleSet (U : Set ℂ) (g : ℂ → ℂ) := {z ∈ U | g z = 0}

lemma ratioPole {p : ℂ} {k : ℕ} (a : AnalyticAt ℂ f p) (v : f p ≠ 0)
    (b : ZeroOfOrder g p k) : PoleOfOrder (f / g) p k := by
  have j := a.inv v
  have c : ZeroOfOrder (g*f⁻¹) p k := by
    refine ⟨b.1,b.2.1.mul j,?_⟩
    rw [analyticOrderAt_mul b.2.1 j,j.analyticOrderAt_eq_zero.mpr (inv_ne_zero v),add_zero,b.2.2]
  simpa [div_eq_mul_inv,mul_comm] using p126_l37 c

theorem p206_l108_corrected (o : IsOpen U) (d : Holomorphic f U) (e : Holomorphic g U)
    (v : ∀ z ∈ U, g z = 0 → f z ≠ 0) (s : sparse U (poleSet U g)) :
    WithPoles (f / g) U (poleSet U g) ∧
    ∀ z ∈ U, ∀ k, ZeroOfOrder g z k → PoleOfOrder (f / g) z k := by
  have t (z) (hz : z ∈ U) k (b : ZeroOfOrder g z k) :=
    ratioPole (analytic o d z hz) (v z hz (zeroValue b)) b
  refine ⟨⟨fun z hz => hz.1,sparseOpen o s,fun z hz => s z hz.1,
    fun z hz => (d z hz.1).div (e z hz.1) (fun l => hz.2 ⟨hz.1,l⟩),?_⟩,t⟩
  intro z hz
  obtain ⟨k,l⟩ := isolatedOrder (analytic o e z hz.1) hz.2 (by
    filter_upwards [s z hz.1,(o.eventually_mem hz.1).filter_mono nhdsWithin_le_nhds] with x n hx
    exact fun q => n ⟨hx,q⟩)
  exact (t z hz.1 k l).1
abbrev QuotientWithIsolatedPoles := @p206_l108_corrected

theorem p206_l108_counterexample :
    (∀ z : ℂ, (fun _ : ℂ => (1 : ℂ)) z ≠ 0) ∧
    ¬ WithPoles ((fun _ => 1) / (fun _ => 0)) univ univ := by
  refine ⟨fun _ => one_ne_zero,fun h => ?_⟩
  obtain ⟨z,hz⟩ := (h.2.2.1 0 trivial).exists
  exact hz trivial
abbrev IdenticallyZeroDenominator := p206_l108_counterexample

abbrev p207_l03 := @p126_l34
abbrev PoleIsLocalQuotient := @p207_l03

theorem corollary_8_2_8 (o : IsOpen U) (h : WithPoles f U S) :
    ∃ G H, Holomorphic G U ∧ Holomorphic H U ∧
      (∀ z ∈ U, H z = 0 ↔ z ∈ S) ∧ (∀ z ∈ S, G z ≠ 0) ∧
      EqOn (SphereExtension f S) (SphereExtension (G / H) S) U ∧
      ∀ z ∈ S, ∀ k, PoleOfOrder f z k → ZeroOfOrder H z k := by
  classical
  choose k v t _ using fun z (hz : z ∈ S) => corollary_5_2_3_i (h.2.2.2.2 z hz)
  let μ := fun z => if l : z ∈ S then k z l else 0
  have e z : μ z ≠ 0 ↔ z ∈ S := by
    by_cases b : z ∈ S
    · simp [μ,b,(v z b).ne']
    simp [μ,b]
  have A : divisorData U μ := fun z hz =>
    (sparsePoles o h z hz).mono fun w b l => b ((e w).mp l)
  obtain ⟨H,D⟩ := theorem_8_2_7 o A
  let G := filled (f*H)
  have B z (hz : z ∈ S) : ZeroOfOrder H z (k z hz) :=
    ⟨v z hz,analytic o D.1 z (h.1 hz),by simpa [μ,hz] using D.2 z (h.1 hz)⟩
  have C z (hz : z ∈ S) : DifferentiableAt ℂ G z ∧ G z ≠ 0 := by
    obtain ⟨u,d,n,w⟩ := p126_l34 (t z hz)
    obtain ⟨r,a,b,y⟩ := (B z hz).2.1.analyticOrderAt_eq_natCast.mp (B z hz).2.2
    have q : G =ᶠ[𝓝 z] u*r := by
      apply filledGerm (d.mul a)
      filter_upwards [w,y.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x l m j
      have c := sub_ne_zero.mpr (show x ≠ z from j)
      rw [Pi.mul_apply,Pi.mul_apply,l,m,smul_eq_mul]; field_simp
    exact ⟨(d.mul a).differentiableAt.congr_of_eventuallyEq q,
      by rw [q.eq_of_nhds]; exact mul_ne_zero n b⟩
  have Q z (hz : z ∈ U \ S) : G =ᶠ[𝓝 z] f*H :=
    filledGerm ((analytic h.2.1 h.2.2.2.1 z hz).mul (analytic o D.1 z hz.1)) .rfl
  have E z hz := (D.zero o (z := z) hz).trans (e z)
  refine ⟨G,H,?_,D.1,E,fun z hz => (C z hz).2,?_,?_⟩
  · intro z hz
    by_cases l : z ∈ S
    · exact (C z l).1
    exact ((h.2.2.2.1 z ⟨hz,l⟩).mul (D.1 z hz)).congr_of_eventuallyEq (Q z ⟨hz,l⟩)
  · intro z hz
    by_cases l : z ∈ S
    · simp [SphereExtension,p130_l36,l]
    have b : H z ≠ 0 := mt (E z hz).mp l
    simp [SphereExtension,p130_l36,l,(Q z ⟨hz,l⟩).eq_of_nhds,b]
  intro z hz j q
  rw [q.2.unique (t z hz).2]; exact B z hz
abbrev MeromorphicGlobalQuotient := @corollary_8_2_8

theorem exercise_8_2_4 (d : divisorData univ μ) (e : divisorData univ ν)
    (s : ∀ z, ν z ≠ 0 → μ z = 0) :
    ∃ f, WithPoles f univ {z | ν z ≠ 0} ∧
      (∀ z, ν z ≠ 0 → PoleOfOrder f z (ν z)) ∧
      (∀ z, ν z = 0 → AnalyticAt ℂ f z ∧ analyticOrderAt f z = μ z) := by
  obtain ⟨G,a⟩ := theorem_8_2_7 isOpen_univ d
  obtain ⟨H,b⟩ := theorem_8_2_7 isOpen_univ e
  have V (z) : H z = 0 ↔ ν z ≠ 0 := b.zero isOpen_univ trivial
  have W : poleSet univ H = {z | ν z ≠ 0} := by ext z; simp [poleSet,V]
  have T := p206_l108_corrected isOpen_univ a.1 b.1 (fun z _ l =>
    fun n => (a.zero isOpen_univ (mem_univ z)).mp n (s z ((V z).mp l))) (by rwa [W])
  refine ⟨G/H,W ▸ T.1,fun z hz => T.2 z trivial _
    ⟨Nat.pos_of_ne_zero hz,analytic isOpen_univ b.1 _ trivial,b.2 _ trivial⟩,fun z hz => ?_⟩
  have u := analytic isOpen_univ a.1 z trivial
  have v : H z ≠ 0 := mt (V z).mp (not_not.mpr hz)
  have j := (analytic isOpen_univ b.1 z trivial).inv v
  rw [div_eq_mul_inv]
  exact ⟨u.mul j,by rw [analyticOrderAt_mul u j,j.analyticOrderAt_eq_zero.mpr (inv_ne_zero v),
    add_zero,a.2 z trivial]⟩
abbrev PrescribeZerosAndPoles := @exercise_8_2_4

theorem exercise_8_2_12 (o : IsOpen U) (s : S ⊆ U) (h : sparse U S) :
    ∃ f, Holomorphic f (U \ S) ∧ ∀ z ∈ S, Essential f z := by
  classical
  let μ := fun z => if z ∈ S then 1 else 0
  have t : divisorData U μ := fun p hp => (h p hp).mono fun z hz => by simp [μ,hz]
  obtain ⟨H,b⟩ := theorem_8_2_7 o t
  refine ⟨fun z => exp (H z)⁻¹,fun z hz => ((b.1 z hz.1).inv ?_).cexp,fun z hz => ?_⟩
  · rw [Ne,b.zero o hz.1]; simp [μ,hz.2]
  have v : SimpleZero H z :=
    ⟨one_pos,analytic o b.1 z (s hz),by simpa [μ,hz] using b.2 z (s hz)⟩
  exact exercise_5_2_17 (p126_l37 v).1
abbrev EssentialAtEveryDeletedPoint := @exercise_8_2_12

theorem remark_8_2_9 (o : IsOpen U) (n : ¬ IsPreconnected U) :
    ∃ f g, Holomorphic f U ∧ Holomorphic g U ∧ ¬ EqOn f 0 U ∧ ¬ EqOn g 0 U ∧ EqOn (f*g) 0 U := by
  classical
  unfold IsPreconnected at n
  push Not at n
  obtain ⟨V,W,a,b,s,⟨x,hx,v⟩,⟨y,hy,w⟩,t⟩ := n
  let F := V.indicator (fun _ => (1 : ℂ))
  let G := W.indicator (fun _ => (1 : ℂ))
  have X z (hz : z ∈ U) (i : z ∈ V) : z ∉ W := fun j => Set.not_nonempty_iff_eq_empty.mpr t ⟨z,hz,i,j⟩
  have d z (hz : z ∈ U) : DifferentiableAt ℂ F z ∧ DifferentiableAt ℂ G z := by
    rcases s hz with l|l
    · have q := (o.eventually_mem hz).and (a.eventually_mem l)
      exact ⟨(differentiableAt_const (1:ℂ)).congr_of_eventuallyEq
        (q.mono fun _ h => indicator_of_mem h.2 _),
        (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
        (q.mono fun _ h => indicator_of_notMem (X _ h.1 h.2) _)⟩
    have q := (o.eventually_mem hz).and (b.eventually_mem l)
    exact ⟨(differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
      (q.mono fun z h => indicator_of_notMem (fun j => X z h.1 j h.2) _),
      (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq
      (q.mono fun _ h => indicator_of_mem h.2 _)⟩
  refine ⟨F,G,fun z hz => (d z hz).1,fun z hz => (d z hz).2,
    fun e => by simpa [F,v] using e hx,fun e => by simpa [G,w] using e hy,fun z hz => ?_⟩
  by_cases l : z ∈ V
  · simp [G,X z hz l]
  simp [F,l]
abbrev DisconnectedZeroDivisors := @remark_8_2_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
