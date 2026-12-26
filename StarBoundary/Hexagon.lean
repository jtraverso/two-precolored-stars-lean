/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Orders
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace TwoStars.Hexagon
open TwoStars

abbrev C := Fin 4
abbrev Assignment := Fin 9 → C

def rainbow (u v w z : C) : Prop :=
  u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z

instance (u v w z : C) : Decidable (rainbow u v w z) := by
  unfold rainbow; infer_instance

/-- The six incidence conditions in row-major edge order for A5.
Left port colors are normalized to 0,1,2. -/
def works (p : Order) (c : Assignment) : Prop :=
  rainbow 0 (c 0) (c 1) (c 2) ∧
  rainbow 1 (c 3) (c 4) (c 5) ∧
  rainbow 2 (c 8) (c 6) (c 7) ∧
  ∀ i : I, let t : C := ⟨i.val, by omega⟩
           let j := act p i
           if j = 0 then rainbow t (c 0) (c 6) (c 7)
           else if j = 1 then rainbow t (c 3) (c 1) (c 2)
           else rainbow t (c 8) (c 4) (c 5)

instance (p : Order) (c : Assignment) : Decidable (works p c) := by
  unfold works; infer_instance

def witness : Order → Assignment
  | (false, 0) => ![0, 0, 0, 0, 0, 0, 0, 0, 0]
  | (true, 0) => ![2, 1, 3, 0, 2, 3, 1, 3, 0]
  | (true, 1) => ![2, 1, 3, 2, 0, 3, 0, 3, 1]
  | (false, 1) => ![3, 1, 2, 3, 0, 2, 0, 1, 3]
  | (false, 2) => ![2, 1, 3, 0, 2, 3, 0, 3, 1]
  | (true, 2) => ![1, 2, 3, 0, 2, 3, 0, 3, 1]

set_option maxHeartbeats 2000000

private theorem forced : ∀ u v x y a b : C, u ≠ v →
    rainbow u x a b → rainbow v y a b → x = v ∧ y = u := by decide

theorem exact_orders (p : Order) :
    (∃ c, works p c) ↔ p ≠ (false,0) := by
  constructor
  · rintro ⟨c,l0,l1,l2,r⟩ rfl
    have h1 := (forced 0 1 (c 0) (c 3) (c 1) (c 2) (by decide) l0 (r 1)).1
    have h2 := (forced 2 0 (c 8) (c 0) (c 6) (c 7) (by decide) l2 (r 0)).2
    exact absurd (h1.symm.trans h2) (by decide)
  · intro h
    have good : ∀ b : Bool, ∀ i : I, (b,i) ≠ ((false,0) : Order) →
        works (b,i) (witness (b,i)) := by decide
    exact ⟨witness p,good p.1 p.2 h⟩

end TwoStars.Hexagon
