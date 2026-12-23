import Wilansky.TopologyForAnalysis.Chapter05.Connectedness
import Wilansky.TopologyForAnalysis.Chapter02.Bases
import Mathlib.NumberTheory.LSeries.PrimesInAP

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set TopologicalSpace

def p092_l43 (start : ℕ+) (step : ℕ) : Set ℕ+ :=
  {point | ∃ n : ℕ, point.val = start.val + step * n}
abbrev Progression := p092_l43

def progressions : Set (Set ℕ+) :=
  {U | ∃ a : ℕ+, ∃ b : ℕ, 0 < b ∧ a.val.Coprime b ∧ U = Progression a b}

def p092_l46 : TopologicalSpace ℕ+ := generateFrom progressions
abbrev ProgressionTopology := p092_l46
local instance : TopologicalSpace ℕ+ := ProgressionTopology

private theorem startsInside (a : ℕ+) (b : ℕ) : a ∈ Progression a b :=
  ⟨0,by simp⟩

private theorem atPoint {a x : ℕ+} {b : ℕ} (allowed : a.val.Coprime b)
    (member : x ∈ Progression a b) : x.val.Coprime b := by
  obtain ⟨n,equal⟩ := member
  rw [equal,Nat.coprime_add_mul_left_left]
  exact allowed

private theorem refineStep {a x : ℕ+} {b d : ℕ} (inside : x ∈ Progression a b)
    (multiple : b ∣ d) : Progression x d ⊆ Progression a b := by
  obtain ⟨n,first⟩ := inside
  obtain ⟨factor,rfl⟩ := multiple
  rintro y ⟨m,second⟩
  exact ⟨n + factor * m,by rw [second,first]; ring⟩

theorem p092_l48 : IsTopologicalBasis progressions := by
  refine ⟨?_,?_,rfl⟩
  · rintro _ ⟨a,b,positive,allowed,rfl⟩ _ ⟨c,d,other,valid,rfl⟩ x ⟨left,right⟩
    exact ⟨Progression x (b*d),⟨x,b*d,mul_pos positive other,
      (atPoint allowed left).mul_right (atPoint valid right),rfl⟩,startsInside _ _,
      subset_inter (refineStep left (dvd_mul_right _ _)) (refineStep right (dvd_mul_left _ _))⟩
  · exact eq_univ_of_forall fun x =>
      ⟨Progression x 1,⟨x,1,one_pos,Nat.coprime_one_right _,rfl⟩,startsInside x 1⟩
abbrev CoprimeProgressionBasis := p092_l48

theorem p092_l49 : (7 : ℕ+) ∈ Progression 7 15 ∧
    Progression 7 15 ⊆ Progression 1 3 ∩ Progression 2 5 :=
  ⟨startsInside _ _,subset_inter (refineStep ⟨2,rfl⟩ (by decide))
    (refineStep ⟨1,rfl⟩ (by decide))⟩
abbrev RefinementAtSeven := p092_l49

private theorem residue {a x : ℕ+} {b : ℕ} (member : x ∈ Progression a b) :
    x.val ≡ a.val [MOD b] := by
  obtain ⟨n,equal⟩ := member
  simp [Nat.ModEq,equal]

theorem p092_l52 : T2Space ℕ+ := by
  constructor
  intro x y different
  let step := x.val*y.val+1
  have first : x.val.Coprime step := by
    simp [step,Nat.coprime_mul_left_add_right]
  have second : y.val.Coprime step := by
    simp [step,Nat.coprime_mul_right_add_right]
  refine ⟨Progression x step,Progression y step,
    p092_l48.isOpen ⟨x,step,Nat.succ_pos _,first,rfl⟩,
    p092_l48.isOpen ⟨y,step,Nat.succ_pos _,second,rfl⟩,
    startsInside _ _,startsInside _ _,disjoint_left.2 ?_⟩
  intro z left right
  apply different
  apply Subtype.ext
  exact ((residue left).symm.trans (residue right)).eq_of_lt_of_lt
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ y.2))
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ x.2))
abbrev ProgressionsSeparateDistinctIntegers := p092_l52

private theorem eventuallyInside {x a : ℕ+} {b : ℕ} (large : a.val ≤ x.val)
    (same : x.val ≡ a.val [MOD b]) : x ∈ Progression a b := by
  obtain ⟨n,equal⟩ := (Nat.modEq_iff_dvd' large).1 same.symm
  exact ⟨n,by omega⟩

theorem p093_l06 (a c : ℕ+) {b d : ℕ} (positive : 0 < b) (other : 0 < d)
    (coprime : b.Coprime d) : (Progression a b ∩ Progression c d).Nonempty := by
  obtain ⟨base,first,second⟩ := Nat.chineseRemainder coprime a.val c.val
  let offset := a.val + c.val
  let value := base + b * d * offset
  have large : offset ≤ value := le_trans (Nat.le_mul_of_pos_left _ (mul_pos positive other))
    (Nat.le_add_left _ _)
  have left : a.val ≤ value := (Nat.le_add_right _ _).trans large
  have right : c.val ≤ value := (Nat.le_add_left _ _).trans large
  refine ⟨⟨value,a.2.trans_le left⟩,eventuallyInside left (Nat.ModEq.trans ?_ first),
    eventuallyInside right (Nat.ModEq.trans ?_ second)⟩
  · change value ≡ base [MOD b]
    simp [value,Nat.ModEq,mul_assoc]
  · change value ≡ base [MOD d]
    simp [value,Nat.ModEq,mul_assoc,mul_left_comm b d]
abbrev CoprimeStepsAlwaysMeet := @p093_l06

private theorem containsMultiples {U : Set ℕ+} (closed : IsClosed U) {a : ℕ+} {b : ℕ}
    (positive : 0 < b) (inside : Progression a b ⊆ U) {x : ℕ+} (multiple : b ∣ x.val) :
    x ∈ U := by
  by_contra outside
  obtain ⟨_,⟨c,d,other,allowed,rfl⟩,member,subset⟩ :=
    p092_l48.exists_subset_of_mem_open (show x ∈ Uᶜ from outside) closed.isOpen_compl
  obtain ⟨z,left,right⟩ := p093_l06 a c positive other
    ((atPoint allowed member).of_dvd_left multiple)
  exact subset right (inside left)

theorem example_5_2_8 : PreconnectedSpace ℕ+ := by
  apply preconnectedSpace_iff_clopen.2
  intro U clopen
  by_contra split
  obtain ⟨notEmpty,notFull⟩ := not_or.mp split
  obtain ⟨x,left⟩ := nonempty_iff_ne_empty.2 notEmpty
  obtain ⟨y,right⟩ := nonempty_compl.2 notFull
  obtain ⟨_,⟨a,b,positive,_,rfl⟩,_,first⟩ := p092_l48.exists_subset_of_mem_open left clopen.2
  obtain ⟨_,⟨c,d,other,_,rfl⟩,_,second⟩ := p092_l48.exists_subset_of_mem_open right clopen.compl.2
  let product : ℕ+ := ⟨b*d,mul_pos positive other⟩
  exact containsMultiples clopen.compl.1 other second (x := product) (dvd_mul_left d b)
    (containsMultiples clopen.1 positive first (x := product) (dvd_mul_right b d))
abbrev ConnectedProgressionSpace := example_5_2_8

theorem p092_l28 : ∃ topology : TopologicalSpace ℕ+, @T2Space ℕ+ topology ∧
    @PreconnectedSpace ℕ+ topology ∧ Infinite ℕ+ ∧ Countable ℕ+ :=
  ⟨ProgressionTopology,p092_l52,example_5_2_8,inferInstance,inferInstance⟩
abbrev CountablyInfiniteConnectedHausdorffExample := p092_l28

theorem p094_l32 (a : ℕ+) {b : ℕ} (positive : 0 < b) (allowed : a.val.Coprime b) :
    ∃ n ∈ Progression a b, n.val.Prime := by
  obtain ⟨prime,large,property,same⟩ :=
    Nat.forall_exists_prime_gt_and_modEq a.val positive.ne' allowed
  exact ⟨⟨prime,property.pos⟩,eventuallyInside large.le same,property⟩
abbrev PrimeInCoprimeProgression := @p094_l32

theorem problem_5_2_104_a : Dense {n : ℕ+ | n.val.Prime} := by
  intro x
  apply mem_closure_iff.2
  intro U opened member
  obtain ⟨_,⟨a,b,positive,allowed,rfl⟩,_,inside⟩ :=
    p092_l48.exists_subset_of_mem_open member opened
  obtain ⟨prime,belongs,property⟩ := p094_l32 a positive allowed
  exact ⟨prime,inside belongs,property⟩
abbrev PrimesDenseInProgressionSpace := problem_5_2_104_a

theorem problem_5_2_104_b : interior {n : ℕ+ | n.val.Prime} = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro x member
  obtain ⟨_,⟨a,b,positive,_,rfl⟩,_,inside⟩ :=
    p092_l48.exists_subset_of_mem_open member isOpen_interior
  have primes : Progression a b ⊆ {n : ℕ+ | n.val.Prime} := inside.trans interior_subset
  have prime : a.val.Prime := primes (startsInside a b)
  let composite : ℕ+ := ⟨a.val+b*a.val,a.2.trans_le (Nat.le_add_right _ _)⟩
  have impossible : composite.val.Prime := primes (show composite ∈ Progression a b from ⟨a.val,rfl⟩)
  have divides : a.val ∣ composite.val := dvd_add dvd_rfl (dvd_mul_left _ _)
  have equal := (Nat.prime_dvd_prime_iff_eq prime impossible).1 divides
  exact (Nat.lt_add_of_pos_right (mul_pos positive a.2)).ne equal
abbrev PrimesHaveEmptyInterior := problem_5_2_104_b

theorem problem_5_2_113 : SecondCountableTopology ℕ+ := by
  apply p092_l48.secondCountableTopology
  apply (countable_range (fun index : ℕ+ × ℕ => Progression index.1 index.2)).mono
  rintro _ ⟨a,b,_,_,rfl⟩
  exact ⟨(a,b),rfl⟩
abbrev CountableProgressionBasis := problem_5_2_113

end Wilansky.TopologyForAnalysis.Chapter05
