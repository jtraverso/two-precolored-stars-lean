/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Labels
public import StarBoundary.Sharp

@[expose] public section

namespace TwoStars.Pole
open Finset Examples

def omitting (z : I × I) : Finset Order := univ.filter fun p => act p z.1 ≠ z.2
def catalog : Finset (Finset Order) :=
  insert univ ((univ.image omitting) ∪ (univ.image fun p : Order => univ.erase p))

set_option maxHeartbeats 1600000 in
theorem catalog_size : catalog.card = 16 := by decide +kernel

theorem in_catalog {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] (K : Pole A B E)
    (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) : K.orders ∈ catalog := by
  have le := (K.classification ha hb hc).2.1
  have tot : K.ordersᶜ.card + K.orders.card = 6 := by
    rw [card_compl_add_card]; simp [Order,I]
  by_cases four : K.orders.card = 4
  · have av : Avoid (· ∈ K.orders) := by
      simp only [Avoid,mem_orders]
      exact K.to_avoid (K.avoidance ha hb hc)
    obtain ⟨i,j,h⟩ := four_form _ av four
    refine mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,?_⟩))
    ext p; simp [omitting,h]
  by_cases five : K.orders.card = 5
  · obtain ⟨p,h⟩ := card_eq_one.mp (show K.ordersᶜ.card = 1 by omega)
    refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨p,mem_univ _,?_⟩))
    ext q
    have d : q ∉ K.orders ↔ q = p := by rw [← mem_compl,h,mem_singleton]
    simp [← d]
  · have eq : K.orders = univ := eq_univ_of_card _ (by simp [Order,I]; omega)
    rw [eq]
    exact mem_insert_self _ _

theorem realize_catalog (F : Finset Order) (n : ℕ) : F ∈ catalog ↔ Large n F := by
  constructor
  · intro m
    rcases mem_insert.mp m with rfl|m
    · have e : six.orders = univ := by ext p; simp [six_exact.2]
      rw [← e]
      exact arbitrarily_large _ degrees.2.2.1 degrees.2.2.2 connected.2.2 n
    rcases mem_union.mp m with h|h
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
      let u := Equiv.swap i (2 : I)
      let v := Equiv.swap j (0 : I)
      have e : (four.relabel u v).orders = omitting (i,j) := by
        ext p
        let g := (u.symm.trans (orderEquiv p)).trans v
        have eq (k) : act (code g) (u k) = v (act p k) := by
          rw [code_spec]; simp [g,orderEquiv]; rfl
        rw [mem_orders,four.relabel_order u v p _ eq,four_exact.2]
        have a := eq i
        rw [show u i = 2 from Equiv.swap_apply_left _ _] at a
        have b : v j = 0 := Equiv.swap_apply_left _ _
        rw [a,← b]
        simp [omitting]
      obtain ⟨a,b⟩ := four.relabel_four degrees.1.1 degrees.1.2 u v
      rw [← e]
      exact arbitrarily_large _ a b connected.1 n
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      let u := orderEquiv p
      let v := Equiv.refl I
      have e : (five.relabel u v).orders = univ.erase p := by
        ext q
        let g := u.symm.trans (orderEquiv q)
        have eq (k) : act (code g) (u k) = v (act q k) := by
          rw [code_spec]; simp [g,v,orderEquiv]; rfl
        have ident : ∀ i : I, act (false,0) i = i := by decide
        have iff : code g = (false,0) ↔ q = p := by
          constructor
          · intro w
            apply codes_unique
            intro k
            have h := eq k
            rw [w,ident] at h
            exact h.symm
          · intro w
            apply codes_unique
            intro k
            obtain ⟨i,rfl⟩ := u.surjective k
            rw [eq,ident,w]; rfl
        rw [mem_orders,five.relabel_order u v q _ eq,five_exact.2]
        simp [ne_eq,iff]
      obtain ⟨a,b⟩ := five.relabel_four degrees.2.1.1 degrees.2.1.2 u v
      rw [← e]
      exact arbitrarily_large _ a b connected.2.1 n
  · rintro ⟨X,Y,D,a,b,c,K,ha,hb,hc,_,_,_,_,_,rfl⟩
    exact in_catalog K ha hb hc
end TwoStars.Pole
