/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Balance
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*} [Fintype E] (K : Pole A B E)

/-- The cut conclusion of Section 4, stated only for ordinary edges. -/
def Cut3 : Prop :=
  ∀ (s : Finset A) (t : Finset B), (∃ x y, ¬ (x ∈ s ↔ y ∈ t)) →
    3 ≤ (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card

theorem port_counts (ha : Four K.a) (hb : Four K.b) (h : K.Cut3) :
    (∀ x, (hit K.l {x}).card ≤ 1) ∧ (∀ y, (hit K.r {y}).card ≤ 1) := by
  constructor
  · intro x
    have a := K.degree_left ha {x}
    have b := h {x} ∅ ⟨x,K.r 0,by simp⟩
    have e : hit K.right ∅ = ∅ := by ext; simp
    rw [e] at b
    simp only [sdiff_empty,empty_sdiff,card_empty,card_singleton] at a b
    omega
  · intro y
    have a := K.degree_right hb {y}
    have b := h ∅ {y} ⟨K.l 0,y,by simp⟩
    have e : hit K.left ∅ = ∅ := by ext; simp
    rw [e] at b
    simp only [sdiff_empty,empty_sdiff,card_empty,card_singleton] at a b
    omega

omit [Fintype E] in
theorem rare_inj {V : Type*} (f : I → V) (d : ∀ x, (hit f {x}).card ≤ 1) :
    Function.Injective f := by
  intro i j e
  exact card_le_one_iff.mp (d (f j)) (show i ∈ hit f {f j} by simp [e]) (show j ∈ hit f {f j} by simp)

theorem distinct_ports (ha : Four K.a) (hb : Four K.b) (h : K.Cut3) :
    Function.Injective K.l ∧ Function.Injective K.r :=
  ⟨rare_inj _ (K.port_counts ha hb h).1, rare_inj _ (K.port_counts ha hb h).2⟩

noncomputable def bundle (x : A) (y : B) := hit K.left {x} ∩ hit K.right {y}

theorem pair_count (ha : Four K.a) (hb : Four K.b) (h : K.Cut3) (x : A) (y : B) :
    3 + (hit K.l {x}).card + (hit K.r {y}).card + 2 * (K.bundle x y).card ≤ 8 := by
  have other : ∃ z, z ≠ x := by
    by_contra! bad
    exact (show (0:I) ≠ 1 by decide) ((K.distinct_ports ha hb h).1 ((bad _).trans (bad _).symm))
  obtain ⟨z,hz⟩ := other
  have c := h {x} {y} ⟨z,y,by simp [hz]⟩
  have a := K.degree_left ha {x}
  have b := K.degree_right hb {y}
  simp only [card_singleton] at a b
  have u := card_sdiff_add_card_inter (hit K.left {x}) (hit K.right {y})
  have v := card_sdiff_add_card_inter (hit K.right {y}) (hit K.left {x})
  rw [inter_comm] at v
  unfold bundle
  omega

theorem flip_cut (h : K.Cut3) : (Pole.mk K.right K.left K.r K.l).Cut3 := by
  rintro s t ⟨y,x,e⟩
  have u := h t s ⟨x,y,fun v => e v.symm⟩
  rw [Nat.add_comm] at u
  exact u
end TwoStars.Pole
