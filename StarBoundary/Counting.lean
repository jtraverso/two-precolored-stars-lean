/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Orders
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace TwoStars
open Finset

theorem order_count (S : Finset Order) (h : Avoid (· ∈ S)) :
    4 ≤ S.card ∧
    (S.card = 4 ↔ ∃ i j, ∀ p ∈ S, act p i ≠ j) ∧
    ((¬∃ i j, ∀ p ∈ S, act p i ≠ j) → 5 ≤ S.card) := by
  have sum : Sᶜ.card + S.card = 6 := by
    rw [Finset.card_compl_add_card]
    simp [Order,I]
  have le : Sᶜ.card ≤ 2 := by
    have inj : Set.InjOn Prod.fst (↑Sᶜ : Set Order) := by
      intro p hp q hq e
      exact misses_at_most_one (· ∈ S) h p q (mem_compl.mp hp) (mem_compl.mp hq) e
    have w := Finset.card_le_univ (Sᶜ.image Prod.fst)
    rw [card_image_of_injOn inj] at w
    simpa using w
  have iff' : 1 < Sᶜ.card ↔ ∃ i j, ∀ p ∈ S, act p i ≠ j := by
    rw [Finset.one_lt_card, ← two_missing_iff_forbidden _ h]
    simp only [mem_compl]
    constructor
    · rintro ⟨p,hp,q,hq,e⟩
      exact ⟨p,q,e,hp,hq⟩
    · rintro ⟨p,q,e,hp,hq⟩
      exact ⟨p,hp,q,hq,e⟩
  rw [← iff']
  omega

/-- Any family with four orders omits precisely the two hitting one cell. -/
theorem four_form (S : Finset Order) (h : Avoid (· ∈ S)) (h4 : S.card = 4) :
    ∃ i j, ∀ p, p ∈ S ↔ act p i ≠ j := by
  have ha : 1 < Sᶜ.card := by
    rw [Finset.card_compl,h4]
    simp [Order,I]
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp ha
  have np := mem_compl.mp hp
  have nq := mem_compl.mp hq
  have d : p.1 ≠ q.1 := fun e => hne (misses_at_most_one _ h p q np nq e)
  obtain ⟨i,cell⟩ := common_entry p q d
  refine ⟨i,act p i,fun r => ?_⟩
  constructor
  · intro hr e
    rcases (cell r).mp e with rfl|rfl
    · exact np hr
    · exact nq hr
  · intro e
    by_contra hr
    apply e
    apply (cell r).mpr
    have t : ∀ a b c : Bool, a ≠ b → c = a ∨ c = b := by decide
    exact (t _ _ r.1 d).imp (misses_at_most_one _ h r p hr np)
      (misses_at_most_one _ h r q hr nq)

end TwoStars
