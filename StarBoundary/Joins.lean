/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Counting

@[expose] public section

namespace TwoStars
open Finset

/-- Section 3.2. A bijective requirement sends the first order to the
unique order needed on the second piece. Counts intermediate orders. -/
theorem join_bound (F G : Finset Order) (requirement : Order ≃ Order) :
    F.card + G.card ≤ 6 + (F ∩ G.image requirement.symm).card := by
  have h := card_union_add_card_inter F (G.image requirement.symm)
  rw [card_image_of_injective _ requirement.symm.injective] at h
  have bound := card_le_univ (F ∪ G.image requirement.symm)
  have c : Fintype.card Order = 6 := by simp [Order,I]
  omega

theorem two_choices (F G : Finset Order) (a : Avoid (· ∈ F)) (b : Avoid (· ∈ G))
    (requirement : Order ≃ Order) :
    ∃ x y, x ≠ y ∧ x ∈ F ∧ y ∈ F ∧ requirement x ∈ G ∧ requirement y ∈ G := by
  have h := join_bound F G requirement
  have f := (order_count _ a).1
  have g := (order_count _ b).1
  have bound : 1 < (F ∩ G.image requirement.symm).card := by omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp bound
  have lift (z : Order) (hz : z ∈ F ∩ G.image requirement.symm) : requirement z ∈ G := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_inter.mp hz).2
    simpa using ht
  exact ⟨x,y,ne,(mem_inter.mp hx).1,(mem_inter.mp hy).1,lift x hx,lift y hy⟩

end TwoStars
