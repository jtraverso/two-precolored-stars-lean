/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import GalvinMultigraph.Gadget

@[expose] public section

/-!
The inward implication in §3.1. Each edge has its own replacement,
including when two original edges have identical endpoints.
-/
namespace TwoStars
open GalvinMultigraph.Gadget

variable {A B E : Type*}

/-- No list hypothesis is needed when exactly four colors are available. -/
theorem transmission (a : E → A) (b : E → B)
    (c : (graph (k := 4) a b).lineGraph.Coloring (Fin 4)) :
    (∀ e, c (aEdge a b e) = c (bEdge a b e)) ∧
    (∀ e f, e ≠ f → a e = a f ∨ b e = b f → c (aEdge a b e) ≠ c (aEdge a b f)) := by
  let P : E → Finset (Fin 4) := fun _ => Finset.univ
  have hp : ∀ e, (P e).card = 4 := by simp [P]
  have hm : ∀ f, c f ∈ lists a b P f := by
    intro f
    have he : lists (k := 4) a b P f = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using lists_card (k := 4) a b P hp f
    rw [he]
    exact Finset.mem_univ _
  have agree := fun e => terminal_agreement a b P c hm e (hp e)
  exact ⟨agree,terminal_proper a b c agree⟩

end TwoStars
