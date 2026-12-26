/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.CutData

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*} [Fintype E] (K : Pole A B E)

structure Choice (order : Order) where
  x : A
  y : B
  p : Nat
  t : Nat
  hp : p = 0 ∨ p = 1
  ht : t = 2 ∨ t = 3
  σ : Equiv.Perm I
  τ : Equiv.Perm I
  paired : ∀ i, τ i = act order (σ i)
  moved : ∀ i, K.l (σ i) = x ↔ i.val < p
  bare : ∀ i, K.r (τ i) ≠ y
  lc : (hit K.right {y} \ hit K.left {x}).card = t
  rc : (hit K.left {x} \ hit K.right {y}).card = t-p
  xy : (K.bundle x y).card = 4-t

omit [Fintype E] in
theorem first_label (inj : Function.Injective K.l) (x : A) :
    ∃ σ : Equiv.Perm I, ∀ i, K.l (σ i) = x ↔ i.val < (hit K.l {x}).card := by
  by_cases h : ∃ j, K.l j = x
  · obtain ⟨j,rfl⟩ := h
    have one : hit K.l {K.l j} = {j} := by ext; simp [inj.eq_iff]
    refine ⟨Equiv.swap 0 j,fun i => ?_⟩
    rw [one,card_singleton,inj.eq_iff]
    have eq : Equiv.swap (0:I) j i = j ↔ i = 0 := by
      exact ⟨fun h => (Equiv.swap 0 j).injective (h.trans (Equiv.swap_apply_left 0 j).symm),fun e => e.symm ▸ Equiv.swap_apply_left 0 j⟩
    rw [eq]
    change i = 0 ↔ i.val < 1
    rw [Fin.ext_iff]
    change i.val = 0 ↔ i.val < 1
    omega
  · have zero : hit K.l {x} = ∅ := by ext i; simp [not_exists.mp h i]
    exact ⟨Equiv.refl _,fun i => by simp [zero,not_exists.mp h i]⟩

theorem select [Fintype A] [Fintype B] (ha : Four K.a) (hb : Four K.b)
    (h : K.Cut3) (n : 6 < Fintype.card A + Fintype.card B) (o : Order) :
    Nonempty (K.Choice o) := by
  have sz := K.side_sizes ha hb
  have miss : ¬ Function.Surjective K.r := by
    intro on
    have := Fintype.card_le_of_surjective _ on
    simp [I] at this
    omega
  unfold Function.Surjective at miss
  have miss := not_forall.mp miss
  obtain ⟨y,hy⟩ := miss
  have bare := not_exists.mp hy
  have no : hit K.r {y} = ∅ := by ext i; simp [bare]
  have b := K.degree_right hb {y}
  rw [no,card_empty,card_singleton] at b
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (hit K.right {y}).card by omega)
  let x := K.left e
  have pos : 0 < (K.bundle x y).card :=
    card_pos.mpr ⟨e,mem_inter.mpr ⟨by simp [x],he⟩⟩
  have pair := K.pair_count ha hb h x y
  have a := K.degree_left ha {x}
  rw [card_singleton] at a
  have lp := (K.port_counts ha hb h).1 x
  obtain ⟨σ,hσ⟩ := K.first_label (K.distinct_ports ha hb h).1 x
  let π := Equiv.ofBijective (act o) ⟨fun _ _ => (acts_bijectively o).1 _ _,(acts_bijectively o).2⟩
  have l := card_sdiff_add_card_inter (hit K.right {y}) (hit K.left {x})
  rw [inter_comm] at l
  have r := card_sdiff_add_card_inter (hit K.left {x}) (hit K.right {y})
  unfold bundle at pos pair
  exact ⟨⟨x,y,(hit K.l {x}).card,4-(K.bundle x y).card,by omega,
    by unfold bundle; omega,σ,σ.trans π,fun _ => rfl,hσ,fun i => bare _,
    by unfold bundle; omega,by unfold bundle; omega,by unfold bundle; omega⟩⟩
end TwoStars.Pole
