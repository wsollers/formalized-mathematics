import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Exhaustion
import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Meromorphic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter Chapter01 Chapter02 Chapter03 Chapter05 Chapter08
open scoped Topology
variable {U S K : Set ℂ} {P : ℂ → ℂ → ℂ} {E : ℕ → Set ℂ} {T : ℕ → Finset ℂ}

structure Shells (E : ℕ → Set ℂ) (S : Set ℂ) (T : ℕ → Finset ℂ) : Prop where
  mem : ∀ n p, p ∈ T n ↔ p ∈ E n ∧ p ∈ S ∧ ∀ i < n, p ∉ E i
  unique : ∀ p ∈ S, ∃! n, p ∈ T n

theorem p218_l03 (e : Exhausts U E) (s : S ⊆ U) (h : sparse U S) :
    ∃ T, Shells E S T := by
  classical
  have b (n) : {p ∈ E n | p ∈ S ∧ ∀ i < n, p ∉ E i}.Finite :=
    (finiteCompact h (e.sub n) (e.compact n)).subset fun _ j => ⟨j.1,j.2.1⟩
  let T := fun n => (b n).toFinset
  have m (n p) : p ∈ T n ↔ p ∈ E n ∧ p ∈ S ∧ ∀ i < n, p ∉ E i := by simp [T]
  refine ⟨T,m,fun p hp => ?_⟩
  have v : ∃ n, p ∈ E n := mem_iUnion.mp (e.cover.symm ▸ s hp)
  refine ⟨Nat.find v,(m _ _).mpr ⟨Nat.find_spec v,hp,fun i l => Nat.find_min v l⟩,?_⟩
  intro n hn
  have j := (m n p).mp hn
  exact le_antisymm (le_of_not_gt fun a => j.2.2 _ a (Nat.find_spec v)) (Nat.find_min' v j.1)
abbrev FiniteDisjointShells := @p218_l03

def blockSum (P : ℂ → ℂ → ℂ) (T : ℕ → Finset ℂ) (n : ℕ) (z : ℂ) :=
  ∑ p ∈ T n, P p z

def regularOff (S : Set ℂ) (P : ℂ → ℂ → ℂ) :=
  ∀ p ∈ S, ∀ z ≠ p, DifferentiableAt ℂ (P p) z

def budget (n : ℕ) := (1/2:ℝ)^(n+1)

lemma budgetSum : Summable budget := by
  simpa [budget,pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_right (1/2)

theorem p218_l09 (e : Exhausts U E) (b : Shells E S T) (d : regularOff S P) :
    ∃ R : ℕ → ℂ → ℂ, R 0 = 0 ∧ (∀ n, Rat (outside U) (R n)) ∧
      ∀ n z, z ∈ E n → ‖blockSum P T (n+1) z-R (n+1) z‖ < budget (n+1) := by
  have h (n) : ∃ g, Rat (outside U) g ∧
      ∀ z ∈ E n, ‖blockSum P T (n+1) z - g z‖ < budget (n+1) := by
    let L := (↑(T (n+1)) : Set ℂ)
    have s : E n ⊆ Lᶜ := fun z hz j => ((b.mem _ _).mp j).2.2 n (by omega) hz
    have a : DifferentiableOn ℂ (blockSum P T (n+1)) Lᶜ :=
      DifferentiableOn.fun_sum fun p hp z hz =>
        (d p ((b.mem _ _).mp hp).2.1 z (fun i => hz (i.symm ▸ hp))).differentiableWithinAt
    simpa only [dist_eq_norm] using theorem_9_2_3
      (T (n+1)).finite_toSet.isClosed.isOpen_compl (e.compact n) s a
      (outsideAnti (e.sub n)) (e.hits n) (budget (n+1)) (by unfold budget; positivity)
  choose g j v using h
  exact ⟨fun n => Nat.casesOn n 0 g,rfl,by rintro (_|n); exact .const _; exact j n,v⟩
abbrev RationalShellCorrections := @p218_l09

def controlled (U : Set ℂ) (G : ℕ → ℂ → ℂ) :=
  ∀ K ⊆ U, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K, ‖G n z‖ ≤ budget n

variable {G : ℕ → ℂ → ℂ}

theorem p218_l42 (e : Exhausts U E)
    (h : ∀ n z, z ∈ E n → ‖G (n+1) z‖ < budget (n+1)) : controlled U G := by
  intro L l k
  obtain ⟨j,v⟩ := e.capture L l k
  filter_upwards [eventually_gt_atTop j] with n hn
  cases n with
  | zero => omega
  | succ n => exact fun _ m => (h n _ (e.mono (by omega : j ≤ n) (v m))).le
abbrev UniformTailMajorant := @p218_l42

theorem p218_l56 (h : controlled U G) :
    CompactLimit (fun n z => ∑ i ∈ Finset.range n, G i z) (fun z => ∑' i, G i z) U ∧
    ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn (fun n z => ∑ i ∈ Finset.range n, ‖G i z‖)
      (fun z => ∑' i, ‖G i z‖) atTop K :=
  ⟨fun K s k => tendstoUniformlyOn_tsum_nat_eventually budgetSum (h K s k),
    fun K s k => tendstoUniformlyOn_tsum_nat_eventually budgetSum
      ((h K s k).mono fun n hn z hz => by simpa using hn z hz)⟩
abbrev NormallyConvergentCorrections := @p218_l56

lemma analyticSum (h : controlled U G) (o : IsOpen K) (s : K ⊆ U)
    (d : ∀ n, DifferentiableOn ℂ (G n) K) :
    AnalyticOnNhd ℂ (fun z => ∑' i, G i z) K :=
  (theorem_3_4_5 o (fun L l k => (p218_l56 h).1 L (l.trans s) k)
    (fun n => DifferentiableOn.fun_sum fun i _ => d i)).1.analyticOnNhd o

theorem p218_l60 (o : IsOpen U) (s : S ⊆ U) (h : sparse U S) (d : regularOff S P)
    (e : Exhausts U E) (b : Shells E S T) {R : ℕ → ℂ → ℂ}
    (a : ∀ n, DifferentiableOn ℂ (R n) U)
    (j : controlled U (fun n z => blockSum P T n z - R n z)) :
    let F := fun z => ∑' n, (blockSum P T n z-R n z)
    Holomorphic F (U \ S) ∧ ∀ p ∈ S, AnalyticAt ℂ (fun z => F z-P p z) p := by
  classical
  intro F
  constructor
  · have v : ∀ n, DifferentiableOn ℂ (fun z => blockSum P T n z-R n z) (U \ S) := by
      intro n
      refine DifferentiableOn.sub (DifferentiableOn.fun_sum fun p hp z hz => ?_)
        ((a n).mono sdiff_subset)
      have t := ((b.mem _ _).mp hp).2.1
      exact (d p t z (fun l => hz.2 (l.symm ▸ t))).differentiableWithinAt
    exact fun z hz => (analyticSum j (sparseOpen o h) sdiff_subset v z hz).differentiableAt
  intro p hp
  obtain ⟨i,hi,q⟩ := b.unique p hp
  let H := fun n z => (∑ w ∈ (T n).erase p, P w z)-R n z
  have t (n) (l : n ≠ i) : H n = fun z => blockSum P T n z-R n z := by
    have y : p ∉ T n := fun m => l (q _ m)
    simp [H,Finset.erase_eq_of_notMem y,blockSum]
  have J : controlled U H := by
    intro L r k
    filter_upwards [j L r k,eventually_gt_atTop i] with n v l
    rw [t n l.ne']; exact v
  let V := U \ (S \ {p})
  have v : IsOpen V := sparseOpen o fun z hz =>
    (h z hz).mono fun _ l u => l u.1
  have D (n) : DifferentiableOn ℂ (H n) V := by
    refine DifferentiableOn.sub (DifferentiableOn.fun_sum fun w hw z hz => ?_)
      ((a n).mono sdiff_subset)
    obtain ⟨l,r⟩ := Finset.mem_erase.mp hw
    have m := ((b.mem n w).mp r).2.1
    exact (d w m z (fun y => hz.2 (y.symm ▸ (show w ∈ S \ {p} from ⟨m,l⟩)))).differentiableWithinAt
  have B := analyticSum J v sdiff_subset D p (show p ∈ V by simp [V,s hp])
  apply B.congr
  filter_upwards [o.eventually_mem (s hp)] with z hz
  have A := (p218_l56 j).1 {z} (singleton_subset_iff.mpr hz) isCompact_singleton
  have C := (p218_l56 J).1 {z} (singleton_subset_iff.mpr hz) isCompact_singleton
  apply tendsto_nhds_unique (C.tendsto_at (mem_singleton z))
  apply ((A.tendsto_at (mem_singleton z)).sub_const (P p z)).congr'
  filter_upwards [eventually_gt_atTop i] with n l
  have y := Finset.mem_range.mpr l
  rw [← Finset.sum_erase_add _ _ y,← Finset.sum_erase_add (Finset.range n) (fun m => H m z) y]
  have Q : ∑ m ∈ (Finset.range n).erase i, H m z =
      ∑ m ∈ (Finset.range n).erase i, (blockSum P T m z-R m z) :=
    Finset.sum_congr rfl fun m hm => congrFun (t m (Finset.mem_erase.mp hm).1) z
  rw [Q,show blockSum P T i z = (∑ w ∈ (T i).erase p, P w z)+P p z from
    (Finset.sum_erase_add _ (fun w => P w z) hi).symm]
  unfold H; ring
abbrev EraseOneSingularity := @p218_l60

lemma synthesize (o : IsOpen U) (s : S ⊆ U) (h : sparse U S) (d : regularOff S P) :
    ∃ F, Holomorphic F (U \ S) ∧ ∀ p ∈ S, AnalyticAt ℂ (fun z => F z-P p z) p := by
  obtain ⟨E,e⟩ := lemma_9_2_5 o
  obtain ⟨T,b⟩ := p218_l03 e s h
  obtain ⟨R,_,a,t⟩ := p218_l09 e b d
  exact ⟨_,p218_l60 o s h d e b (fun n => ratDiff Subset.rfl (a n))
    (p218_l42 e (G := fun n z => blockSum P T n z-R n z) t)⟩

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
