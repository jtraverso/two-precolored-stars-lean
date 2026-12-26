/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Split

@[expose] public section

namespace TwoStars.Pole
open Finset
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
variable (K : Pole A B E)

set_option maxHeartbeats 2500000

/-- In the board with one forbidden cell, each admissible permutation
has a cell in another row which singles it out. -/
private theorem singles_out : ∀ i j : I, ∀ p : Order, act p i ≠ j →
    ∃ k : I, k ≠ i ∧ ∀ q : Order, act q k = act p k → act q i ≠ j → q = p := by
  decide

theorem mixed_orders (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    {i j : I} (h : K.MixedAt i j) (p : Order) : p ∈ K.orders ↔ act p i ≠ j := by
  have missing := (K.forbidden_iff_mixed ha hb hc i j).mpr h
  refine ⟨missing p, fun hp => ?_⟩
  obtain ⟨k,ne,point⟩ := singles_out i j p hp
  by_contra absence
  have blocked : ∀ q ∈ K.orders, act q k ≠ act p k := by
    intro q hq e
    exact absence ((point q e (missing q hq)) ▸ hq)
  exact ne (K.mixed_unique hc ((K.forbidden_iff_mixed ha hb hc _ _).mp blocked) h).1

/-- Lemma 1.2 on the entire mixed-bridge branch, with no avoidance hypothesis. -/
theorem mixed_avoidance (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    {i j : I} (h : K.MixedAt i j) : K.PairAvoidance := by
  have pick : ∀ u v : I, ∀ p : Order, ∃ q : Order, act q u ≠ v ∧ ∀ x, act p x ≠ act q x := by
    decide
  intro p
  obtain ⟨q,hq,avoid⟩ := pick i j p
  obtain ⟨c,proper,ord⟩ := (K.mem_orders q).mp ((K.mixed_orders ha hb hc h q).mpr hq)
  refine ⟨c,proper,?_⟩
  intro x e
  exact avoid x (Option.some.inj ((K.stars proper).2.1 (e.symm.trans (ord x))))

theorem mixed_exactly_four (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    {i j : I} (h : K.MixedAt i j) : K.orders.card = 4 :=
  (K.classification_of_avoidance ha hb hc (K.mixed_avoidance ha hb hc h)).2.1.mpr ⟨i,j,h⟩

end TwoStars.Pole
