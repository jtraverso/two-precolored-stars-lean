/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Matching
public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
variable (K : Pole A B E)

/-- A matching off the two indicated vertices, encoded by adjoining the
formal assignment between the deleted vertices. It need not be an edge. -/
def DeletedMatching (i j : I) : Prop :=
  ∃ f : A → B, Function.Injective f ∧ f (K.l i) = K.r j ∧
    ∀ x, x ≠ K.l i → ∃ e, K.left e = x ∧ K.right e = f x

/-- S has no ordinary exit outside T, which contains the deleted right
endpoint. Deleting that endpoint makes the neighborhood too small. -/
def Block (i j : I) : Prop :=
  ∃ (s : Finset A) (t : Finset B), K.l i ∉ s ∧ K.r j ∈ t ∧
    t.card ≤ s.card ∧ ∀ e, K.left e ∈ s → K.right e ∈ t

omit [Fintype A] in
theorem hall_block (i j : I) : ¬ K.DeletedMatching i j ↔ K.Block i j := by
  classical
  constructor
  · intro hn
    let R := fun x y => (x = K.l i ∧ y = K.r j) ∨
      (x ≠ K.l i ∧ ∃ e, K.left e = x ∧ K.right e = y)
    have hbad : ¬ ∀ u : Finset A, u.card ≤
        (univ.filter (fun y => ∃ x ∈ u, R x y)).card := by
      intro h
      obtain ⟨f,hf,hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp h
      apply hn
      refine ⟨f,hf,?_,?_⟩
      · exact ((hr _).resolve_right (fun h => h.1 rfl)).2
      · exact fun x hx => ((hr x).resolve_left (fun he => hx he.1)).2
    obtain ⟨u,hu⟩ := not_forall.mp hbad
    let v := univ.filter (fun y => ∃ x ∈ u, R x y)
    have lt : v.card < u.card := lt_of_not_ge hu
    refine ⟨u.erase (K.l i),insert (K.r j) v,notMem_erase _ _,mem_insert_self _ _,?_,?_⟩
    · by_cases hm : K.l i ∈ u
      · have hmem : K.r j ∈ v := mem_filter.mpr ⟨mem_univ _,K.l i,hm,.inl ⟨rfl,rfl⟩⟩
        rw [insert_eq_of_mem hmem,card_erase_of_mem hm]
        omega
      · rw [erase_eq_of_notMem hm]
        exact (card_insert_le _ _).trans lt
    · intro e he
      obtain ⟨hne,hm⟩ := mem_erase.mp he
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,K.left e,hm,
        .inr ⟨hne,e,rfl,rfl⟩⟩)
  · rintro ⟨s,t,ha,hb,hcard,hst⟩ ⟨f,hf,he,hm⟩
    have sub : s.image f ⊆ t.erase (K.r j) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have ne : x ≠ K.l i := by rintro rfl; contradiction
      obtain ⟨e,hl,hr⟩ := hm x ne
      apply mem_erase.mpr
      exact ⟨fun h => ne (hf (h.trans he.symm)),hr ▸ hst e (hl.symm ▸ hx)⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ hf,card_erase_of_mem hb] at le
    have := card_pos.mpr ⟨_,hb⟩
    omega

omit [Fintype E] in
/-- Restore the two selected spokes and form a perfect matching of the cap. -/
theorem restore_factor (i j : I) (size : Fintype.card A = Fintype.card B)
    (h : K.DeletedMatching i j) :
    ∃ M : Edges E → Prop, Covers K.a M ∧ Covers K.b M ∧
      M (lStar (some i)) ∧ M (rStar (some j)) := by
  classical
  obtain ⟨f,hi,hf,hf'⟩ := h
  let g : Option A → Option B := fun x =>
    Equiv.swap none (some (K.r j)) (Option.map f x)
  have ginj : Function.Injective g :=
    (Equiv.swap none (some (K.r j))).injective.comp (Option.map_injective hi)
  have gsurj : Function.Surjective g :=
    (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by simp [size]))).mp ginj
  have pick (x : Option A) : ∃ e, K.a e = x ∧ K.b e = g x ∧
      (x = none → e = rStar (some j)) ∧ (x = some (K.l i) → e = lStar (some i)) := by
    cases x with
    | none => exact ⟨rStar (some j),rfl,by simp [b,rStar,g],by simp,by simp⟩
    | some x =>
      by_cases hx : x = K.l i
      · subst x
        exact ⟨lStar (some i),rfl,by simp [b,lStar,g,hf],by simp,by simp⟩
      · obtain ⟨e,hl,hr⟩ := hf' x hx
        have ne : some (f x) ≠ some (K.r j) :=
          fun h => hx (hi ((Option.some.inj h).trans hf.symm))
        exact ⟨.inl e,congrArg some hl,by
          change some (K.right e) = Equiv.swap _ _ (some (f x))
          rw [hr,Equiv.swap_apply_of_ne_of_ne (by simp) ne],by simp,by simp [hx]⟩
  choose e he using pick
  refine ⟨Set.range e,?_,?_,⟨_,(he _).2.2.2 rfl⟩,⟨_,(he _).2.2.1 rfl⟩⟩
  · intro x
    refine ⟨e x,⟨⟨x,rfl⟩,(he x).1⟩,?_⟩
    rintro _ ⟨⟨z,rfl⟩,hz⟩
    exact congrArg e ((he z).1.symm.trans hz)
  · intro y
    obtain ⟨x,rfl⟩ := gsurj y
    refine ⟨e x,⟨⟨x,rfl⟩,(he x).2.1⟩,?_⟩
    rintro _ ⟨⟨z,rfl⟩,hz⟩
    exact congrArg e (ginj ((he z).2.1.symm.trans hz))

omit [Fintype A] [Fintype B] [Fintype E] in
theorem restrict_factor (i j : I) (M : Edges E → Prop)
    (hA : Covers K.a M) (hB : Covers K.b M)
    (hl : M (lStar (some i))) (hr : M (rStar (some j))) :
    K.DeletedMatching i j := by
  classical
  have choose_edge (x : A) : ∃ y : B,
      (x = K.l i → y = K.r j) ∧
      (x ≠ K.l i → y ≠ K.r j ∧ ∃ e, M (.inl e) ∧ K.left e = x ∧ K.right e = y) := by
    by_cases h : x = K.l i
    · exact ⟨K.r j,fun _ => rfl,fun ne => (ne h).elim⟩
    obtain ⟨e,⟨hm,he⟩,_⟩ := hA (some x)
    cases e with
    | inl e =>
      have ne : K.right e ≠ K.r j := by
        intro eq
        have bad : (Sum.inl e : Edges E) = rStar (some j) :=
          (hB (some (K.r j))).unique ⟨hm,congrArg some eq⟩ ⟨hr,rfl⟩
        contradiction
      exact ⟨K.right e,fun hx => (h hx).elim,fun _ =>
        ⟨ne,e,hm,Option.some.inj he,rfl⟩⟩
    | inr p =>
      cases p with
      | inl z =>
        have eq : (Sum.inr (Sum.inl z) : Edges E) = lStar (some i) :=
          (hB none).unique ⟨hm,rfl⟩ ⟨hl,rfl⟩
        rw [eq] at he
        exact (h (Option.some.inj he.symm)).elim
      | inr z => contradiction
  choose f hf using choose_edge
  refine ⟨f,?_,(hf _).1 rfl,?_⟩
  · intro x y eq
    by_cases hx : x = K.l i
    · by_cases hy : y = K.l i
      · exact hx.trans hy.symm
      · exact (((hf y).2 hy).1 (eq.symm.trans ((hf x).1 hx))).elim
    by_cases hy : y = K.l i
    · exact (((hf x).2 hx).1 (eq.trans ((hf y).1 hy))).elim
    obtain ⟨e,hm,he,her⟩ := ((hf x).2 hx).2
    obtain ⟨d,hn,hd,hdr⟩ := ((hf y).2 hy).2
    have same : (Sum.inl e : Edges E) = Sum.inl d :=
      (hB (some (f y))).unique ⟨hm,congrArg some (her.trans eq)⟩ ⟨hn,congrArg some hdr⟩
    exact he.symm.trans ((congrArg K.left (Sum.inl.inj same)).trans hd)
  · intro x hx
    obtain ⟨e,_,he,hr'⟩ := ((hf x).2 hx).2
    exact ⟨e,he,hr'⟩

end TwoStars.Pole
