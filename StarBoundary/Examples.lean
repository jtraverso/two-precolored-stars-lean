/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Classification
public import StarBoundary.Hexagon

@[expose] public section

namespace TwoStars.Examples
open Pole GalvinMultigraph Hexagon Finset

def four : Pole (Fin 2) (Fin 2) (Fin 5) :=
  ⟨![0,0,1,1,1],![0,0,0,1,1],![0,0,1],![0,1,1]⟩
def five : Pole I I (Fin 9) :=
  ⟨![0,0,0,1,1,1,2,2,2],![0,1,1,1,2,2,0,0,2],id,id⟩
def six : Pole (Fin 1) (Fin 1) (Fin 1) :=
  ⟨id,id,fun _ => 0,fun _ => 0⟩

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

theorem degrees :
    (Four four.a ∧ Four four.b) ∧ (Four five.a ∧ Four five.b) ∧ (Four six.a ∧ Four six.b) := by
  simp only [Four,Nat.card_eq_fintype_card,Fintype.card_subtype]
  decide +kernel

theorem connected : four.Connected ∧ five.Connected ∧ six.Connected := by
  unfold Connected
  decide +kernel

theorem bridge : four.MixedAt 2 0 := by
  refine ⟨{0},{0},by decide,by decide,?_⟩
  refine Eq.trans (congrArg₂ Nat.add (show _ = 0 from ?_) (show _ = 1 from ?_)) rfl
  · apply Finset.card_eq_zero.mpr
    apply Finset.ext
    simp only [mem_sdiff,mem_hit]
    decide
  · apply Finset.card_eq_one.mpr
    refine ⟨2,?_⟩
    apply Finset.ext
    simp only [mem_sdiff,mem_hit]
    decide

theorem four_exact : four.orders.card = 4 ∧ (∀ p, four.Realizes p ↔ act p 2 ≠ 0) := by
  obtain ⟨a,b⟩ := degrees.1
  exact ⟨four.mixed_exactly_four a b connected.1 bridge,fun p =>
    (four.mem_orders p).symm.trans (four.mixed_orders a b connected.1 bridge p)⟩

theorem six_exact : six.orders.card = 6 ∧ ∀ p, six.Realizes p := by
  have h : ∀ p, six.Realizes p := by
    intro p
    apply six.pure_all degrees.2.2.1 degrees.2.2.2 univ ∅ (fun _ => mem_univ _) (fun _ => notMem_empty _)
    refine Eq.trans (congrArg₂ Nat.add (show _ = 1 from ?_) (show _ = 0 from ?_)) rfl
    · apply Finset.card_eq_one.mpr
      refine ⟨0,?_⟩
      apply Finset.ext
      simp only [mem_sdiff,mem_hit]
      decide
    · apply Finset.card_eq_zero.mpr
      apply Finset.ext
      simp only [mem_sdiff,mem_hit]
      decide
  have eq : six.orders = univ := by ext p; simp [h]
  exact ⟨by rw [eq,card_univ]; simp [Order,I],h⟩

def inv (p : Order) (i : I) : I :=
  if p.1 then act p i else ⟨(i.val + 3 - p.2.val) % 3,by omega⟩
def paint (p : Order) : Edges (Fin 9) → C
  | .inl e => witness p e
  | .inr (.inl none) => 3
  | .inr (.inl (some i)) => i.castSucc
  | .inr (.inr j) => (inv p j).castSucc

theorem five_lower (p : Order) (h : p ≠ (false,0)) : five.Realizes p := by
  have cert : ∀ b : Bool, ∀ i : I, (b,i) ≠ ((false,0) : Order) →
      Proper five.a five.b (paint (b,i)) ∧
      ∀ j, paint (b,i) (lStar (some j)) = paint (b,i) (rStar (some (act (b,i) j))) := by
    unfold Proper
    decide +kernel
  exact ⟨paint p,cert p.1 p.2 h⟩

theorem five_upper : ¬ five.Realizes (false,0) := by
  intro h
  obtain ⟨c,ok,L,R⟩ := five.prescribe _ h normal
  have left (i : I) : c (lStar (some i)) = i.castSucc := L _
  have right (i : I) : c (rStar (some i)) = i.castSucc := by
    have e : ∀ i, act (false,0) i = i := by decide
    have g := R i
    rw [e] at g
    exact g
  refine (exact_orders (false,0)).mp ?_ rfl
  refine ⟨fun i => c (.inl i),?_,?_,?_,?_⟩
  · rw [show (0:C) = c (lStar (some 0)) from (left 0).symm]
    unfold rainbow
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ok <;> decide
  · rw [show (1:C) = c (lStar (some 1)) from (left 1).symm]
    unfold rainbow
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ok <;> decide
  · rw [show (2:C) = c (lStar (some 2)) from (left 2).symm]
    unfold rainbow
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ok <;> decide
  · intro i
    have cases3 : ∀ i : I, i=0 ∨ i=1 ∨ i=2 := by decide
    rcases cases3 i with rfl|rfl|rfl
    · change rainbow (0:C) (c (.inl 0)) (c (.inl 6)) (c (.inl 7))
      rw [show (0:C) = c (rStar (some 0)) from (right 0).symm]
      unfold rainbow
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ok <;> decide
    · change rainbow (1:C) (c (.inl 3)) (c (.inl 1)) (c (.inl 2))
      rw [show (1:C) = c (rStar (some 1)) from (right 1).symm]
      unfold rainbow
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ok <;> decide
    · change rainbow (2:C) (c (.inl 8)) (c (.inl 4)) (c (.inl 5))
      rw [show (2:C) = c (rStar (some 2)) from (right 2).symm]
      unfold rainbow
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply ok <;> decide

theorem five_exact : five.orders.card = 5 ∧ (∀ p, five.Realizes p ↔ p ≠ (false,0)) := by
  have iff (p : Order) : five.Realizes p ↔ p ≠ (false,0) :=
    ⟨fun h e => five_upper (e ▸ h),five_lower p⟩
  have eq : five.orders = univ.erase (false,0) := by ext p; simp [iff]
  exact ⟨by rw [eq,card_erase_of_mem (mem_univ _),card_univ]; simp [Order,I],iff⟩
end TwoStars.Examples
