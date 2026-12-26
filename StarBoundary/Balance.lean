/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Matching
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]

noncomputable def hit {X Y : Type*} [Fintype X] (f : X → Y) (s : Finset Y) :=
  univ.filter (fun e => f e ∈ s)

@[simp] theorem mem_hit {X Y : Type*} [Fintype X] {f : X → Y} {s : Finset Y} {x : X} :
    x ∈ hit f s ↔ f x ∈ s := by simp [hit]

theorem four_hits {X Y : Type*} [Fintype X] (f : X → Y) (h : Four f) (s : Finset Y) :
    (hit f s).card = s.card * 4 := by
  unfold hit
  rw [← sum_card_fiberwise_eq_card_filter]
  apply sum_const_nat
  intro y _
  simpa [Nat.card_eq_fintype_card,Fintype.card_subtype] using h y

theorem side_sizes (K : Pole A B E) (ha : Four K.a) (hb : Four K.b) :
    Fintype.card A = Fintype.card B := by
  have a := four_hits K.a ha univ
  have b := four_hits K.b hb univ
  simp only [hit, mem_univ, filter_true, card_univ, Fintype.card_option] at a b
  omega

omit [Fintype A] [Fintype B] in
theorem degree_left (K : Pole A B E) (ha : Four K.a) (s : Finset A) :
    (hit K.left s).card + (hit K.l s).card = s.card * 4 := by
  have h := four_hits K.a ha (s.image some)
  rw [card_image_of_injective _ (Option.some_injective _)] at h
  rw [← h]
  simp only [hit,card_filter,Fintype.sum_sum_type,Fintype.sum_option]
  simp [a]

omit [Fintype A] [Fintype B] in
theorem degree_right (K : Pole A B E) (hb : Four K.b) (t : Finset B) :
    (hit K.right t).card + (hit K.r t).card = t.card * 4 := by
  have h := four_hits K.b hb (t.image some)
  rw [card_image_of_injective _ (Option.some_injective _)] at h
  rw [← h]
  simp only [hit,card_filter,Fintype.sum_sum_type,Fintype.sum_option]
  simp [b]

/-- Ordinary connectivity in cut form. A cut with no crossing edge is constant. -/
def Connected (K : Pole A B E) : Prop :=
  ∀ (s : Finset A) (t : Finset B), (∀ e, K.left e ∈ s ↔ K.right e ∈ t) →
    ∀ x y, x ∈ s ↔ y ∈ t

/-- The unique crossing edge is an ordinary edge identifier. Its orientation
is not assumed. Both pieces are nonempty by the port requirements. -/
def MixedAt (K : Pole A B E) (i j : I) : Prop :=
  ∃ (s : Finset A) (t : Finset B),
    (∀ k, K.l k ∈ s ↔ k ≠ i) ∧ (∀ k, K.r k ∈ t ↔ k = j) ∧
    (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 1

omit [Fintype A] [Fintype B] in
theorem cut_balance (K : Pole A B E) (ha : Four K.a) (hb : Four K.b)
    (s : Finset A) (t : Finset B) :
    s.card * 4 + (hit K.r t).card + (hit K.right t \ hit K.left s).card =
    t.card * 4 + (hit K.l s).card + (hit K.left s \ hit K.right t).card := by
  have a := K.degree_left ha s
  have b := K.degree_right hb t
  have l := card_sdiff_add_card (hit K.left s) (hit K.right t)
  have r := card_sdiff_add_card (hit K.right t) (hit K.left s)
  rw [union_comm] at r
  omega

end TwoStars.Pole
