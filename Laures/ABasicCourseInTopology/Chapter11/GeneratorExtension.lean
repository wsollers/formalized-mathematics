import Laures.ABasicCourseInTopology.Chapter11.NormalForm
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial
universe u v

namespace Presentation
open SimplexCategoryGenRel

-- The two image words in Theorem 11.1.3 lift every ordinal map.
private lemma liftFaces {m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} {L : List ℕ} (word : Insertions f L) :
    ∃ p : mk m ⟶ mk n, toSimplexCategory.map p = f := by
  induction word with
  | empty => exact ⟨𝟙 _, toSimplexCategory.map_id _⟩
  | skip i _ _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p ≫ δ i, by rw [Functor.map_comp, hp, toSimplexCategory_map_δ]⟩

private lemma liftFolds {m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} {L : List ℕ} (word : Identifications f L) :
    ∃ p : mk m ⟶ mk n, toSimplexCategory.map p = f := by
  induction word with
  | empty => exact ⟨𝟙 _, toSimplexCategory.map_id _⟩
  | fold i _ _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨σ i ≫ p, by rw [Functor.map_comp, hp, toSimplexCategory_map_σ]⟩

private theorem liftArrow {a b : SimplexCategory} (f : a ⟶ b) :
    ∃ p : mk a.len ⟶ mk b.len, toSimplexCategory.map p = f := by
  obtain ⟨_, ⟨faces, folds⟩, _⟩ := theorem_11_1_3 (m := a.len) (n := b.len) f
  obtain ⟨p, hp⟩ := liftFolds folds
  obtain ⟨q, hq⟩ := liftFaces faces
  exact ⟨p ≫ q, by rw [Functor.map_comp, hp, hq]; exact CategoryTheory.Limits.image.fac f⟩

variable {x y : SimplexCategoryGenRel}

private lemma foldWord (p : x ⟶ y) (pure : P_σ p) :
    ∃ L : List ℕ, ∃ h : y.len + L.length = x.len,
      IsAdmissible y.len L ∧ p = standardσ L h := by
  obtain ⟨L, m, b, rfl, rfl, length, sorted, equal⟩ := exists_normal_form_P_σ p pure
  exact ⟨L, by simp [length], sorted, equal⟩

-- Two fold words present the same map only if they collapse the same edges.
private lemma equalFolds {p q : x ⟶ y} (hp : P_σ p) (hq : P_σ q)
    (same : toSimplexCategory.map p = toSimplexCategory.map q) : p = q := by
  obtain ⟨L, hl, left, first⟩ := foldWord p hp
  obtain ⟨R, hr, right, second⟩ := foldWord q hq
  have agree (j : ℕ) (bound : j < x.len + 1) : simplicialEvalσ L j = simplicialEvalσ R j := by
    rw [← simplicialEvalσ_of_isAdmissible L x.len y.len left hl j bound,
      ← simplicialEvalσ_of_isAdmissible R x.len y.len right hr j bound, ← first, ← second, same]
  have eq : L = R := by
    apply (isAdmissible_iff_pairwise_and_le.mp left).1.eq_of_mem_iff
      (isAdmissible_iff_pairwise_and_le.mp right).1
    intro j
    rw [mem_isAdmissible_iff L left, mem_isAdmissible_iff R right, hl, hr]
    by_cases h : j < x.len
    · rw [agree j (by omega), agree (j+1) (by omega)]
    · simp [h]
  subst R
  exact first.trans second.symm

private lemma foldsOfOnto (p : x ⟶ y)
    (onto : Function.Surjective (toSimplexCategory.map p).toOrderHom) : P_σ p := by
  obtain ⟨z, e, m, he, hm, rfl⟩ := exists_P_σ_P_δ_factorization p
  rcases eq_or_len_le_of_P_δ hm with ⟨rfl, rfl⟩ | lt
  · simpa using he
  rw [Functor.map_comp] at onto
  haveI : Epi (toSimplexCategory.map m) := SimplexCategory.epi_iff_surjective.mpr (by
    intro j
    obtain ⟨i, hit⟩ := onto j
    exact ⟨(toSimplexCategory.map e).toOrderHom i, hit⟩)
  exact (lt.not_ge (SimplexCategory.len_le_of_epi (toSimplexCategory.map m))).elim

private lemma lastFace {n : ℕ} (p : x ⟶ mk (n+1)) (pure : P_δ p) (i : Fin (n+2))
    (miss : ∀ k, (toSimplexCategory.map p).toOrderHom k ≠ i) :
    ∃ (j : Fin (n+2)) (q : x ⟶ mk n), P_δ q ∧ p = q ≫ δ j := by
  cases pure with
  | id => exact (miss i (by rw [Functor.map_id] <;> rfl)).elim
  | of _ h =>
    obtain ⟨j⟩ := h
    exact ⟨j, 𝟙 _, P_δ.id_mem _, (Category.id_comp _).symm⟩
  | comp_of q _ hq h =>
    obtain ⟨j⟩ := h
    exact ⟨j, q, hq, rfl⟩

-- Commute a specified missing vertex to the outside, not necessarily
-- the largest one. This gives a common last face for two presentations.
private lemma peel {n : ℕ} (p : x ⟶ mk (n+1)) (pure : P_δ p) (i : Fin (n+2))
    (miss : ∀ k, (toSimplexCategory.map p).toOrderHom k ≠ i) :
    ∃ q : x ⟶ mk n, p = q ≫ δ i := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    obtain ⟨j, q, hq, rfl⟩ := lastFace p pure i miss
    by_cases equal : i = j
    · exact ⟨q, by rw [equal]⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq equal
    have smaller : ∀ a, (toSimplexCategory.map q).toOrderHom a ≠ k := by
      intro a hit
      apply miss a
      rw [Functor.map_comp, toSimplexCategory_map_δ]
      exact congrArg j.succAbove hit
    cases n with
    | zero => exact (smaller 0 (Subsingleton.elim (α := Fin 1) _ _)).elim
    | succ n =>
      obtain ⟨r, rfl⟩ := ih n (Nat.lt_succ_self _) q hq k smaller
      rcases lt_or_ge k.castSucc j with lt | le
      · rw [Fin.succAbove_of_castSucc_lt _ _ lt]
        obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt lt)
        have order : k ≤ l := by omega
        exact ⟨r ≫ δ l, by rw [Category.assoc, δ_comp_δ order, Category.assoc]⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ le]
        obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last
          (Fin.ne_last_of_lt (le.trans_lt Fin.castSucc_lt_succ))
        have order : l ≤ k := by omega
        exact ⟨r ≫ δ l, by rw [Category.assoc, ← δ_comp_δ order, Category.assoc]⟩

private lemma removeFace {n : ℕ} (p : x ⟶ mk (n+1)) (i : Fin (n+2))
    (miss : ∀ k, (toSimplexCategory.map p).toOrderHom k ≠ i) :
    ∃ q : x ⟶ mk n, p = q ≫ δ i := by
  obtain ⟨z, e, m, he, hm, rfl⟩ := exists_P_σ_P_δ_factorization p
  haveI := isSplitEpi_toSimplexCategory_map_of_P_σ he
  have onto := SimplexCategory.epi_iff_surjective.mp (inferInstanceAs (Epi (toSimplexCategory.map e)))
  rw [Functor.map_comp] at miss
  obtain ⟨q, rfl⟩ := peel m hm i (by
    intro j
    obtain ⟨k, rfl⟩ := onto j
    exact miss k)
  exact ⟨e ≫ q, (Category.assoc _ _ _).symm⟩

private theorem faithful {n : ℕ} {p q : x ⟶ mk n}
    (same : toSimplexCategory.map p = toSimplexCategory.map q) : p = q := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases onto : Function.Surjective (toSimplexCategory.map p).toOrderHom
    · exact equalFolds (foldsOfOnto p onto) (foldsOfOnto q (by rwa [← same])) same
    unfold Function.Surjective at onto
    push Not at onto
    obtain ⟨i, miss⟩ := onto
    cases n with
    | zero => exact (miss 0 (Subsingleton.elim (α := Fin 1) _ _)).elim
    | succ n =>
      obtain ⟨a, rfl⟩ := removeFace p i miss
      obtain ⟨b, rfl⟩ := removeFace q i (by rwa [← same])
      rw [Functor.map_comp, Functor.map_comp, toSimplexCategory_map_δ] at same
      have equal : a = b := ih n (Nat.lt_succ_self _) ((cancel_mono (SimplexCategory.δ i)).mp same)
      rw [equal]

private def sectionFunctor : SimplexCategory ⥤ SimplexCategoryGenRel where
  obj a := mk a.len
  map f := (liftArrow f).choose
  map_id a := by
    apply faithful
    rw [(liftArrow _).choose_spec, Functor.map_id]
  map_comp f g := by
    apply faithful
    rw [(liftArrow _).choose_spec, Functor.map_comp, (liftArrow _).choose_spec,
      (liftArrow _).choose_spec]

private lemma sectionFace {n : ℕ} (i : Fin (n+2)) :
    sectionFunctor.map (SimplexCategory.δ i) = δ i :=
  faithful (n := n+1) (liftArrow (SimplexCategory.δ i)).choose_spec

private lemma sectionFold {n : ℕ} (i : Fin (n+1)) :
    sectionFunctor.map (SimplexCategory.σ i) = σ i :=
  faithful (n := n) (liftArrow (SimplexCategory.σ i)).choose_spec

end Presentation

variable {C : Type u} [Category.{v} C]

structure GeneratorData (C : Type u) [Category.{v} C] where
  obj : ℕ → C
  face : ∀ {n : ℕ}, Fin (n+2) → (obj n ⟶ obj (n+1))
  fold : ∀ {n : ℕ}, Fin (n+1) → (obj (n+1) ⟶ obj n)
  faces : ∀ {n : ℕ} {i j : Fin (n+2)}, i ≤ j → face i ≫ face j.succ = face j ≫ face i.castSucc
  folds : ∀ {n : ℕ} {i j : Fin (n+1)}, i ≤ j → fold i.castSucc ≫ fold j = fold j.succ ≫ fold i
  before : ∀ {n : ℕ} {i : Fin (n+2)} {j : Fin (n+1)}, i ≤ j.castSucc →
    face i.castSucc ≫ fold j.succ = fold j ≫ face i
  cancelLeft : ∀ {n : ℕ} (i : Fin (n+1)), face i.castSucc ≫ fold i = 𝟙 _
  cancelRight : ∀ {n : ℕ} (i : Fin (n+1)), face i.succ ≫ fold i = 𝟙 _
  after : ∀ {n : ℕ} {i : Fin (n+2)} {j : Fin (n+1)}, j.castSucc < i →
    face i.succ ≫ fold j.castSucc = fold j ≫ face i

private def GeneratorData.evaluate (D : GeneratorData C) : SimplexCategoryGenRel ⥤ C :=
  CategoryTheory.Quotient.lift FreeSimplexQuiver.homRel
    (Paths.lift
      { obj := fun n => D.obj n.len
        map f := match f with
          | FreeSimplexQuiver.Hom.δ i => D.face i
          | FreeSimplexQuiver.Hom.σ i => D.fold i })
    (fun _ _ _ _ relation => match relation with
      | .δ_comp_δ h => D.faces h
      | .σ_comp_σ h => D.folds h
      | .δ_comp_σ_of_le h => D.before h
      | .δ_comp_σ_self => D.cancelLeft _
      | .δ_comp_σ_succ => D.cancelRight _
      | .δ_comp_σ_of_gt h => D.after h)

open Presentation in
theorem corollary_11_1_4_exists (D : GeneratorData C) :
    ∃ F : SimplexCategory ⥤ C, ∃ e : ∀ n : ℕ, F.obj ⦋n⦌ = D.obj n,
      (∀ {n : ℕ} (i : Fin (n+2)), F.map (SimplexCategory.δ i) ≫ eqToHom (e _) =
        eqToHom (e _) ≫ D.face i) ∧
      (∀ {n : ℕ} (i : Fin (n+1)), F.map (SimplexCategory.σ i) ≫ eqToHom (e _) =
        eqToHom (e _) ≫ D.fold i) := by
  refine ⟨sectionFunctor ⋙ D.evaluate, fun _ => rfl, ?_, ?_⟩
  · intro n i
    simp only [Functor.comp_map, sectionFace, eqToHom_refl, Category.comp_id, Category.id_comp] <;> rfl
  · intro n i
    simp only [Functor.comp_map, sectionFold, eqToHom_refl, Category.comp_id, Category.id_comp] <;> rfl
abbrev FunctorFromCosimplicialRelations := @corollary_11_1_4_exists

end Laures.ABasicCourseInTopology.Chapter11
