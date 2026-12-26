/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Catalog
public import StarBoundary.Glue
public import StarBoundary.SixPalettes
public import StarBoundary.FiveOne

@[expose] public section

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
    (∀ n k : ℕ, k = 4 ∨ k = 5 ∨ k = 6 → ∃ F : Finset Order, F.card = k ∧ Large n F) := by
  obtain ⟨p,q,r,s⟩ := K.classification ha hb hc
  exact ⟨p,q,r,s,sharp⟩

/-- Lemma 1.2. Avoid an arbitrary bijection of the port labels. -/
theorem lemma_1_2 (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    (σ : Equiv.Perm I) :
    ∃ c : Edges E → Fin 4, Proper K.a K.b c ∧
      ∀ i, c (lStar (some i)) ≠ c (rStar (some (σ i))) := by
  obtain ⟨c,h,d⟩ := K.avoidance ha hb hc (code σ)
  exact ⟨c,h,by simpa only [code_spec] using d⟩

/-- Lemma 2.1. The matching after deletion of the two endpoints. -/
theorem lemma_2_1 (ha : Four K.a) (hb : Four K.b) (i j : I) :
    (∃ p ∈ K.orders, act p i = j) ↔ K.DeletedMatching i j :=
  K.entry_iff_deleted ha hb i j

/-- Lemma 2.2. A missing entry is equivalent to the specified mixed split. -/
theorem lemma_2_2 (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) (i j : I) :
    (∀ p ∈ K.orders, act p i ≠ j) ↔ K.MixedAt i j :=
  K.forbidden_iff_mixed ha hb hc i j

/-- Corollary 3.1. Exhaustion and realization of the sixteen labeled families. -/
theorem corollary_3_1 (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) :
    catalog.card = 16 ∧ K.orders ∈ catalog ∧
    (∀ F n, F ∈ catalog ↔ Large n F) :=
  ⟨catalog_size,K.in_catalog ha hb hc,realize_catalog⟩

/-- Corollary 3.2. Count distinct intermediate orders with agreeing colors. -/
theorem corollary_3_2 {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]
    (J : Pole X Y D) (ka : Four K.a) (kb : Four K.b) (kc : K.Connected)
    (ja : Four J.a) (jb : Four J.b) (jc : J.Connected) (h : Equiv.Perm I) (π : Order) :
    ∃ S : Finset Order, (∀ f ∈ S, K.Joined J h π f) ∧
      K.orders.card + J.orders.card ≤ 6 + S.card ∧ 2 ≤ S.card :=
  K.joining J ka kb kc ja jb jc h π

/-- Lemma 4.1. The two parts are P and its complement on the four labels other than d. -/
theorem lemma_4_1 (G : Five.Piece A B E) (ha : Four (Five.a G))
    (hb : Five.RightDegrees G) (hc : Five.Connected G)
    (d : Fin 5) (P : Finset (Fin 5))
    (hp : ∃ i, i ≠ d ∧ i ∈ P) (hq : ∃ j, j ≠ d ∧ j ∉ P) :
    ∃ i j, i ≠ d ∧ j ≠ d ∧ i ∈ P ∧ j ∉ P ∧ Five.Feasible G i j :=
  Five.crossing G ha hb hc d P hp hq
end

/-- Theorem 7.1. Six distinct two-color palettes exactly at odd order. -/
theorem theorem_7_1 {V E : Type*} [Fintype V] [Fintype E]
    (a b : E → V) (W : Finset V) (h : Palette.Profile a b W) (sz : W.card = 6)
    (conn : Palette.Linked a b) (L : Finset V) (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L) :
    (∃ c : E → Palette.Paint, Proper a b c ∧ Set.InjOn (Palette.pal a b c) W) ↔
      Fintype.card V % 2 = 1 :=
  Palette.six_palettes a b W h sz conn L l r

end TwoStars.Paper
