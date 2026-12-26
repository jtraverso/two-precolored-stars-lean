/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace GalvinMultigraph
variable {A B E Color : Type*}

def Proper (a : E → A) (b : E → B) (c : E → Color) : Prop :=
  ∀ e f, e ≠ f → a e = a f ∨ b e = b f → c e ≠ c f

end GalvinMultigraph

namespace TwoStars
open GalvinMultigraph
variable {A B E : Type*}

abbrev I := Fin 3

abbrev Order := Bool × I

def act (p : Order) (i : I) : I :=
  if p.1 then ⟨(p.2.val + 3 - i.val) % 3, Nat.mod_lt _ (Nat.succ_pos 2)⟩
  else ⟨(i.val + p.2.val) % 3, Nat.mod_lt _ (Nat.succ_pos 2)⟩

def Four (f : E → A) : Prop := ∀ x, Nat.card {e // f e = x} = 4

structure Pole (A B E : Type*) where
  left : E → A
  right : E → B
  l : I → A
  r : I → B

namespace Pole
abbrev Edges (E : Type*) := E ⊕ (Option I ⊕ I)

def a (K : Pole A B E) : Edges E → Option A
  | .inl e => some (K.left e)
  | .inr (.inl none) => none
  | .inr (.inl (some i)) => some (K.l i)
  | .inr (.inr _) => none

def b (K : Pole A B E) : Edges E → Option B
  | .inl e => some (K.right e)
  | .inr (.inl _) => none
  | .inr (.inr j) => some (K.r j)

def lStar (i : Option I) : Edges E := .inr (.inl i)

def rStar : Option I → Edges E
  | none => .inr (.inl none)
  | some i => .inr (.inr i)


variable (K : Pole A B E)
open Finset
open scoped Classical

def Realizes (p : Order) : Prop :=
  ∃ c : Edges E → Fin 4, Proper K.a K.b c ∧
    ∀ i : I, c (lStar (some i)) = c (rStar (some (act p i)))

noncomputable def orders : Finset Order := Finset.univ.filter K.Realizes

def Connected (K : Pole A B E) : Prop :=
  ∀ (s : Finset A) (t : Finset B), (∀ e, K.left e ∈ s ↔ K.right e ∈ t) →
    ∀ x y, x ∈ s ↔ y ∈ t

noncomputable def hit {X Y : Type*} [Fintype X] (f : X → Y) (s : Finset Y) :=
  univ.filter (fun e => f e ∈ s)

variable [Fintype E]
def MixedAt (K : Pole A B E) (i j : I) : Prop :=
  ∃ (s : Finset A) (t : Finset B),
    (∀ k, K.l k ∈ s ↔ k ≠ i) ∧ (∀ k, K.r k ∈ t ↔ k = j) ∧
    (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 1

def DeletedMatching (i j : I) : Prop :=
  ∃ f : A → B, Function.Injective f ∧ f (K.l i) = K.r j ∧
    ∀ x, x ≠ K.l i → ∃ e, K.left e = x ∧ K.right e = f x

def Large (n : ℕ) (F : Finset Order) : Prop :=
  ∃ (X Y D : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype D) (H : Pole X Y D),
    Four H.a ∧ Four H.b ∧ H.Connected ∧
    Function.Injective (fun e => (H.left e,H.right e)) ∧
    Function.Injective H.l ∧ Function.Injective H.r ∧
    n ≤ Fintype.card X ∧ n ≤ Fintype.card Y ∧ H.orders = F

def omitting (z : I × I) : Finset Order := univ.filter fun p => act p z.1 ≠ z.2

def catalog : Finset (Finset Order) :=
  insert univ ((univ.image omitting) ∪ (univ.image fun p : Order => univ.erase p))

end Pole

namespace Pole
variable {X Y D : Type*} (K : Pole A B E) (J : Pole X Y D)
def Joined (h : Equiv.Perm I) (π f : Order) : Prop :=
  ∃ (c : Edges E → Fin 4) (d : Edges D → Fin 4),
    Proper K.a K.b c ∧ Proper J.a J.b d ∧
    (∀ i, c (lStar (some i)) = c (rStar (some (act f i)))) ∧
    (∀ i, c (rStar (some i)) = d (lStar (some (h i)))) ∧
    (∀ i, c (lStar (some i)) = d (rStar (some (act π i)))) ∧
    Function.Injective (fun i => c (rStar (some i)))

end Pole
end TwoStars

namespace TwoStars.Five
open Finset Pole GalvinMultigraph
open scoped Classical

structure Piece (X Y E : Type*) where
  left : E → X
  right : E → Y
  port : Fin 5 → X
  b : Y

variable {X Y E : Type*} (G : Piece X Y E)
abbrev Edge (E : Type*) := E ⊕ Fin 5

def a : Edge E → X := Sum.elim G.left G.port

def Connected : Prop :=
  ∀ (s : Finset X) (t : Finset Y), (∀ e, G.left e ∈ s ↔ G.right e ∈ t) →
    ∀ x y, x ∈ s ↔ y ∈ t

def RightDegrees : Prop :=
  ∀ y, Nat.card {e // G.right e = y} + (if y = G.b then 1 else 0) = 4

def Feasible (i j : Fin 5) : Prop :=
  ∃ (c : Edge E → Fin 4) (h : Fin 4),
    (∀ e f, e ≠ f → a G e = a G f → c e ≠ c f) ∧
    (∀ e f, e ≠ f → G.right e = G.right f → c (.inl e) ≠ c (.inl f)) ∧
    (∀ e, G.right e = G.b → c (.inl e) ≠ h) ∧
    (∀ k, c (.inr k) = h ↔ k = i ∨ k = j) ∧
    (∀ k l, k ≠ i → l ≠ i → c (.inr k) = c (.inr l) → k = l)

end TwoStars.Five

namespace TwoStars.Palette
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]
def Linked (a b : E → V) : Prop :=
  ∀ s : Finset V, (∀ e, a e ∈ s ↔ b e ∈ s) → ∀ x y, x ∈ s → y ∈ s

noncomputable def incident (a b : E → V) (s : Finset E) (v : V) :=
  s.filter fun e => a e = v ∨ b e = v

abbrev Bit := Fin 2

abbrev Paint := Bit ⊕ Bit

variable (a b : E → V)
def Profile (W : Finset V) : Prop :=
  ∀ v, (incident a b univ v).card = if v ∈ W then 2 else 4

noncomputable def pal (c : E → Paint) (v : V) := (incident a b univ v).image c

end TwoStars.Palette

/-! The eight numbered statements of *Extending Two Precolored Stars*.
An order is coded by its parity (false for even) and an index modulo three.
Edges are identifiers. In particular parallel edges remain distinct. -/
namespace TwoStars.Paper
open Pole GalvinMultigraph

section
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
variable (K : Pole A B E)

/-- Theorem 1.1. Parity, classification at four and arbitrary-size simple examples. -/
theorem theorem_1_1 (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) :
    (∀ parity : Bool, ∃ i j : I, i ≠ j ∧ (parity,i) ∈ K.orders ∧ (parity,j) ∈ K.orders) ∧
    4 ≤ K.orders.card ∧
    (K.orders.card = 4 ↔ ∃ i j, K.MixedAt i j) ∧
    ((¬∃ i j, K.MixedAt i j) → 5 ≤ K.orders.card) ∧
    (∀ n k : ℕ, k = 4 ∨ k = 5 ∨ k = 6 → ∃ F : Finset Order, F.card = k ∧ Large n F) := by sorry

/-- Lemma 1.2. Avoid an arbitrary bijection of the port labels. -/
theorem lemma_1_2 (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    (σ : Equiv.Perm I) :
    ∃ c : Edges E → Fin 4, Proper K.a K.b c ∧
      ∀ i, c (lStar (some i)) ≠ c (rStar (some (σ i))) := by sorry

/-- Lemma 2.1. The matching after deletion of the two endpoints. -/
theorem lemma_2_1 (ha : Four K.a) (hb : Four K.b) (i j : I) :
    (∃ p ∈ K.orders, act p i = j) ↔ K.DeletedMatching i j := by sorry

/-- Lemma 2.2. A missing entry is equivalent to the specified mixed split. -/
theorem lemma_2_2 (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) (i j : I) :
    (∀ p ∈ K.orders, act p i ≠ j) ↔ K.MixedAt i j := by sorry

/-- Corollary 3.1. Exhaustion and realization of the sixteen labeled families. -/
theorem corollary_3_1 (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) :
    catalog.card = 16 ∧ K.orders ∈ catalog ∧
    (∀ F n, F ∈ catalog ↔ Large n F) := by sorry

/-- Corollary 3.2. Count distinct intermediate orders with agreeing colors. -/
theorem corollary_3_2 {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]
    (J : Pole X Y D) (ka : Four K.a) (kb : Four K.b) (kc : K.Connected)
    (ja : Four J.a) (jb : Four J.b) (jc : J.Connected) (h : Equiv.Perm I) (π : Order) :
    ∃ S : Finset Order, (∀ f ∈ S, K.Joined J h π f) ∧
      K.orders.card + J.orders.card ≤ 6 + S.card ∧ 2 ≤ S.card := by sorry

/-- Lemma 4.1. The two parts are P and its complement on the four labels other than d. -/
theorem lemma_4_1 (G : Five.Piece A B E) (ha : Four (Five.a G))
    (hb : Five.RightDegrees G) (hc : Five.Connected G)
    (d : Fin 5) (P : Finset (Fin 5))
    (hp : ∃ i, i ≠ d ∧ i ∈ P) (hq : ∃ j, j ≠ d ∧ j ∉ P) :
    ∃ i j, i ≠ d ∧ j ≠ d ∧ i ∈ P ∧ j ∉ P ∧ Five.Feasible G i j := by sorry
end

/-- Theorem 7.1. Six distinct two-color palettes exactly at odd order. -/
theorem theorem_7_1 {V E : Type*} [Fintype V] [Fintype E]
    (a b : E → V) (W : Finset V) (h : Palette.Profile a b W) (sz : W.card = 6)
    (conn : Palette.Linked a b) (L : Finset V) (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L) :
    (∃ c : E → Palette.Paint, Proper a b c ∧ Set.InjOn (Palette.pal a b c) W) ↔
      Fintype.card V % 2 = 1 := by sorry

end TwoStars.Paper
