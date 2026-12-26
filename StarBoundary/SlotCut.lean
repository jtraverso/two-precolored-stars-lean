/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.OrientSlots

@[expose] public section

namespace TwoStars.Palette
open Finset Pole
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]

def Linked (a b : E → V) : Prop :=
  ∀ s : Finset V, (∀ e, a e ∈ s ↔ b e ∈ s) → ∀ x y, x ∈ s → y ∈ s

noncomputable def incident (a b : E → V) (s : Finset E) (v : V) :=
  s.filter fun e => a e = v ∨ b e = v

omit [Fintype V] in
theorem mass (a b : E → V) (n : ∀ e, a e ≠ b e) (v : V) :
    (incident a b univ v).card = (fiber a v).card + (fiber b v).card := by
  have eq : incident a b univ v = fiber a v ∪ fiber b v := by ext; simp [incident,fiber]
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun i hi hj => n i ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

/-- At most one extra slot is requested in any cut. A proper cut has strictly
more incident edges than half the degree sum, hence at least one extra. -/
theorem split_slots (a b : E → V) (n : ∀ e, a e ≠ b e) (conn : Linked a b)
    (w : V → ℕ) (x y : V) (deg : ∀ v,
      2 * w v + 2 * (if v = y then 1 else 0) =
      (incident a b univ v).card + 2 * (if v = x then 1 else 0)) :
    ∃ g : E → V, (∀ i, g i = a i ∨ g i = b i) ∧ ∀ v, (fiber g v).card = w v := by
  have identity (s : Finset V) :
      2 * (∑ i ∈ s, w i) + 2 * (if y ∈ s then 1 else 0) =
      (hit a s).card + (hit b s).card + 2 * (if x ∈ s then 1 else 0) := by
    have h := Finset.sum_congr (show s = s from rfl) (fun i _ => deg i)
    simp only [mass a b n,sum_add_distrib,← Finset.mul_sum,fiber_sum] at h
    simpa using h
  apply orient a b w
  · have h := identity univ
    simp [hit] at h
    omega
  intro s
  have h := identity s
  have l := card_le_card (show hit a s ⊆ hit a s ∪ hit b s from subset_union_left)
  have r := card_le_card (show hit b s ⊆ hit a s ∪ hit b s from subset_union_right)
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · simp [hx,hy] at h; omega
    have lt : (hit a s).card + (hit b s).card < 2 * (hit a s ∪ hit b s).card := by
      by_contra! bad
      have eq : hit a s = hit b s :=
        (eq_of_subset_of_card_le subset_union_left (show (hit a s ∪ hit b s).card ≤ (hit a s).card by omega)).trans
          (eq_of_subset_of_card_le subset_union_right (by omega)).symm
      exact hy (conn s (fun e => by rw [← mem_hit,eq,mem_hit]) x y hx)
    simp [hx,hy] at h
    omega
  · simp [hx] at h; split at h <;> omega

end TwoStars.Palette
