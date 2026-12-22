import Kinsey.TopologyOfSurfaces.Chapter03.Products

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Topology Cardinal
noncomputable section

def lowerPlane : TopologicalSpace (ℝ × ℝ) :=
  letI : TopologicalSpace ℝ := lowerLine
  inferInstance

private lemma rightInterval {U : Set ℝ} (ho : IsOpen[lowerLine] U) {x : ℝ} (hx : x ∈ U) :
    ∃ b > x, Ico x b ⊆ U := by
  letI : TopologicalSpace ℝ := lowerLine
  obtain ⟨_,⟨a,b,_,rfl⟩,h,k⟩ := p046_l22_basis.isOpen_iff.mp ho x hx
  exact ⟨b,h.2,fun _ hy => k ⟨h.1.trans hy.1,hy.2⟩⟩

private def avoid (A B : Set ℝ) := {x | ∃ a ∈ A, ∃ b, x ∈ Ico a b ∧ Ico a b ⊆ Bᶜ}

private lemma avoid_spec (A B : Set ℝ) (hb : IsClosed[lowerLine] B) (hd : Disjoint A B) :
    IsOpen[lowerLine] (avoid A B) ∧ A ⊆ avoid A B := by
  letI : TopologicalSpace ℝ := lowerLine
  constructor
  · apply p046_l22_basis.isOpen_iff.mpr
    rintro x ⟨a,ha,b,hx,hs⟩
    exact ⟨_,⟨a,b,lt_of_le_of_lt hx.1 hx.2,rfl⟩,hx,fun y hy => ⟨a,ha,b,hy,hs⟩⟩
  · intro x hx
    obtain ⟨b,hb',hs⟩ := rightInterval hb.isOpen_compl
      (show x ∈ Bᶜ from fun h => disjoint_left.mp hd hx h)
    exact ⟨x,hx,b,⟨le_rfl,hb'⟩,hs⟩

theorem p054_l26_line : @T4Space ℝ lowerLine := by
  letI : TopologicalSpace ℝ := lowerLine
  haveI : T1Space ℝ := by
    apply t1Space_iff_exists_open.mpr
    intro x y h
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨Ico x y,lower_open h,⟨le_rfl,h⟩,fun e => lt_irrefl _ e.2⟩
    · have h1 : x < x + 1 := by linarith
      exact ⟨Ico x (x+1),lower_open h1,⟨le_rfl,h1⟩,fun e => h.not_ge e.1⟩
  haveI : NormalSpace ℝ := by
    constructor
    intro A B ha hb hd
    have f := avoid_spec A B hb hd
    have g := avoid_spec B A ha hd.symm
    refine ⟨_,_,f.1,g.1,f.2,g.2,disjoint_left.mpr ?_⟩
    rintro z ⟨x,hx,b,hz,k⟩ ⟨y,hy,c,hz',l⟩
    rcases le_total x y with h | h
    · exact k ⟨h,lt_of_le_of_lt hz'.1 hz.2⟩ hy
    · exact l ⟨h,lt_of_le_of_lt hz.1 hz'.2⟩ hx
  infer_instance
abbrev LowerLimitLineNormal := p054_l26_line

private def anti (x : ℝ) := (x,-x)

private lemma anti_closed (A : Set ℝ) : IsClosed[lowerPlane] (anti '' A) := by
  letI : TopologicalSpace ℝ := lowerLine
  apply isOpen_compl_iff.mp
  apply (definition_3_28 ℝ ℝ).isOpen_iff.mpr
  rintro ⟨x,y⟩ h
  by_cases e : x + y < 0
  · let r := -(x+y)/2
    have h1 : x < x+r := by dsimp [r]; linarith
    have h2 : y < y+r := by dsimp [r]; linarith
    refine ⟨_,⟨_,lower_open h1,_,lower_open h2,rfl⟩,⟨⟨le_rfl,h1⟩,le_rfl,h2⟩,?_⟩
    rintro _ ⟨⟨_,ha⟩,⟨_,hb⟩⟩ ⟨z,_,rfl⟩
    change z < x+r at ha
    change -z < y+r at hb
    dsimp [r] at ha hb
    linarith
  · have h1 : x < x+1 := by linarith
    have h2 : y < y+1 := by linarith
    refine ⟨_,⟨_,lower_open h1,_,lower_open h2,rfl⟩,⟨⟨le_rfl,h1⟩,le_rfl,h2⟩,?_⟩
    rintro _ ⟨⟨ha,_⟩,⟨hb,_⟩⟩ ⟨z,hz,rfl⟩
    change x ≤ z at ha
    change y ≤ -z at hb
    exact h ⟨z,hz,Prod.ext (by change z = x; linarith) (by change -z = y; linarith)⟩

private def ratPair (p : ℚ × ℚ) : ℝ × ℝ := (p.1,p.2)

private lemma rat_meets {U : Set (ℝ × ℝ)} (ho : IsOpen[lowerPlane] U) {p} (hp : p ∈ U) :
    ∃ q, ratPair q ∈ U := by
  letI : TopologicalSpace ℝ := lowerLine
  obtain ⟨_,⟨S,hs,T,ht,rfl⟩,h,k⟩ := (definition_3_28 ℝ ℝ).isOpen_iff.mp ho p hp
  obtain ⟨b,hb,h1⟩ := rightInterval hs h.1
  obtain ⟨c,hc,h2⟩ := rightInterval ht h.2
  obtain ⟨x,lx,ux⟩ := exists_rat_btwn hb
  obtain ⟨y,ly,uy⟩ := exists_rat_btwn hc
  exact ⟨(x,y),k ⟨h1 ⟨lx.le,ux⟩,h2 ⟨ly.le,uy⟩⟩⟩

/-- Separation of arbitrary complementary portions of the antidiagonal
would encode every set of reals by its separating open's rational trace. -/
theorem p054_l26 : @T4Space ℝ lowerLine ∧ ¬ @NormalSpace (ℝ × ℝ) lowerPlane := by
  classical
  refine ⟨p054_l26_line,fun h => ?_⟩
  letI : TopologicalSpace (ℝ × ℝ) := lowerPlane
  have sep (A : Set ℝ) : SeparatedNhds (anti '' A) (anti '' Aᶜ) := by
    apply h.normal _ _ (anti_closed A) (anti_closed Aᶜ)
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy ((show y = x from congrArg Prod.fst e).symm ▸ hx)
  unfold SeparatedNhds at sep
  choose U V hu hv hA hB hd using sep
  let trace (A : Set ℝ) := ratPair ⁻¹' U A
  have sub (A B : Set ℝ) (he : trace A = trace B) : A ⊆ B := by
    intro x hx
    by_contra hn
    obtain ⟨q,hq,kq⟩ := rat_meets ((hu A).inter (hv B))
      (show anti x ∈ U A ∩ V B from ⟨hA A ⟨x,hx,rfl⟩,hB B ⟨x,hn,rfl⟩⟩)
    have hq' : q ∈ trace B := he ▸ (show q ∈ trace A from hq)
    exact disjoint_left.mp (hd B) hq' kq
  have hi : Function.Injective trace := fun A B e => Subset.antisymm (sub A B e) (sub B A e.symm)
  have bound := Cardinal.mk_le_of_injective hi
  rw [Cardinal.mk_set,Cardinal.mk_set,Cardinal.mk_eq_aleph0 (ℚ × ℚ),Cardinal.mk_real] at bound
  exact (Cardinal.cantor 𝔠).not_ge bound
abbrev NormalFactorsNonnormalSquare := p054_l26

end
end Kinsey.TopologyOfSurfaces.Chapter03
