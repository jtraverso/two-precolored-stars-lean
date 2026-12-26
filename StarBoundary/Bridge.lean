/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Balance
public import StarBoundary.Deleted

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
variable (K : Pole A B E)

private theorem erased_size (i : I) : (univ.erase i).card = 2 := by
  rw [card_erase_of_mem (mem_univ _)]
  simp [I]

omit [Fintype A] [Fintype B] in
theorem block_iff_mixed (ha : Four K.a) (hb : Four K.b)
    (hc : K.Connected) (i j : I) : K.Block i j ↔ K.MixedAt i j := by
  classical
  constructor
  · rintro ⟨s,t,hi,hj,le,closed⟩
    have hL : hit K.l s ⊆ univ.erase i := by
      intro k hk
      exact mem_erase.mpr ⟨fun e => hi (e ▸ mem_hit.mp hk),mem_univ _⟩
    have hR : {j} ⊆ hit K.r t := singleton_subset_iff.mpr (mem_hit.mpr hj)
    have bl := (card_le_card hL).trans_eq (erased_size i)
    have br : 1 ≤ (hit K.r t).card := by simpa only [card_singleton] using card_le_card hR
    have sub : hit K.left s ⊆ hit K.right t :=
      fun e he => mem_hit.mpr (closed e (mem_hit.mp he))
    have zero : (hit K.left s \ hit K.right t).card = 0 :=
      card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr sub)
    have pos : 0 < (hit K.right t \ hit K.left s).card := by
      by_contra! bad
      have back := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero bad))
      have eq (e : E) : K.left e ∈ s ↔ K.right e ∈ t :=
        ⟨closed e,fun hy => mem_hit.mp (back (mem_hit.mpr hy))⟩
      exact hi ((hc s t eq _ _).mpr hj)
    have bal := K.cut_balance ha hb s t
    have el := eq_of_subset_of_card_le hL (by rw [erased_size]; omega)
    have er := eq_of_subset_of_card_le hR (by rw [card_singleton]; omega)
    refine ⟨s,t,?_,?_,by omega⟩
    · intro k
      rw [← mem_hit,el]
      simp
    · intro k
      rw [← mem_hit,← er]
      simp
  · rintro ⟨s,t,hl,hr,one⟩
    have el : hit K.l s = univ.erase i := by ext; simp [hl]
    have er : hit K.r t = {j} := by ext; simp [hr]
    have bal := K.cut_balance ha hb s t
    rw [el,er,erased_size,card_singleton] at bal
    have sub : hit K.left s ⊆ hit K.right t :=
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact ⟨s,t,fun h => (hl i).mp h rfl,(hr j).mpr rfl,by omega,
      fun e h => mem_hit.mp (sub (mem_hit.mpr h))⟩

/-- Lemma 2.1 in the deleted-interior formulation. -/
theorem entry_iff_deleted (ha : Four K.a) (hb : Four K.b) (i j : I) :
    (∃ p ∈ K.orders, act p i = j) ↔ K.DeletedMatching i j := by
  simp only [mem_orders]
  rw [K.single_entry ha hb]
  constructor
  · rintro ⟨M,hl,hr,h1,h2⟩
    exact K.restrict_factor i j M hl hr h1 h2
  · exact K.restore_factor i j (K.side_sizes ha hb)

/-- Lemma 2.2. No avoidance assumption is used for the entry criterion. -/
theorem forbidden_iff_mixed (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    (i j : I) : (∀ p ∈ K.orders, act p i ≠ j) ↔ K.MixedAt i j := by
  rw [← K.block_iff_mixed ha hb hc, ← K.hall_block, ← K.entry_iff_deleted ha hb]
  simp

/-- The sole additional hypothesis in this assembly is Lemma 1.2. -/
theorem classification_of_avoidance (ha : Four K.a) (hb : Four K.b)
    (hc : K.Connected) (h : K.PairAvoidance) :
    4 ≤ K.orders.card ∧ (K.orders.card = 4 ↔ ∃ i j, K.MixedAt i j) ∧
    ((¬∃ i j, K.MixedAt i j) → 5 ≤ K.orders.card) := by
  simpa only [K.forbidden_iff_mixed ha hb hc] using K.count_of_avoidance h

end TwoStars.Pole
