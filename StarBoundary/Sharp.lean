/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Inward
public import StarBoundary.Outward
public import StarBoundary.Examples

@[expose] public section

namespace TwoStars.Pole
variable {A B E : Type*} (K : Pole A B E)

theorem expand_orders : K.expand.orders = K.orders := by
  ext p
  rw [mem_orders,mem_orders]
  constructor
  · rintro ⟨g,h,m⟩
    refine ⟨_,K.pull_proper h,fun i => ?_⟩
    rw [show lStar (some i) = unitEdge (E := E) (.inr (.inl i)) from rfl,K.transit h]
    exact m i
  · rintro ⟨c,h,m⟩
    exact ⟨_,K.expand_proper h,m⟩

/-- Preserve the full labeled order set and make both shores arbitrarily large. -/
def Large (n : ℕ) (F : Finset Order) : Prop :=
  ∃ (X Y D : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype D) (H : Pole X Y D),
    Four H.a ∧ Four H.b ∧ H.Connected ∧
    Function.Injective (fun e => (H.left e,H.right e)) ∧
    Function.Injective H.l ∧ Function.Injective H.r ∧
    n ≤ Fintype.card X ∧ n ≤ Fintype.card Y ∧ H.orders = F

theorem grow {X D : Type} [Fintype X] [Fintype D] : Fintype.card X < Fintype.card (Node X D) := by
  simp [Node,Cell,I]

theorem larger {X Y D : Type} [Fintype X] [Fintype Y] [Fintype D] {n : ℕ} (H : Pole X Y D)
    (ha : Four H.a) (hb : Four H.b) (hc : H.Connected)
    (l : n ≤ Fintype.card X) (r : n ≤ Fintype.card Y) : Large (n+1) H.orders := by
  obtain ⟨a,b⟩ := H.expand_four ha hb
  obtain ⟨s,t,u⟩ := H.simple_expand
  exact ⟨_,_,_,inferInstance,inferInstance,inferInstance,H.expand,a,b,H.expand_connected hc,s,t,u,
    Nat.succ_le_of_lt (lt_of_le_of_lt l grow),Nat.succ_le_of_lt (lt_of_le_of_lt r grow),H.expand_orders⟩

theorem arbitrarily_large {X Y D : Type} [Fintype X] [Fintype Y] [Fintype D] (H : Pole X Y D)
    (ha : Four H.a) (hb : Four H.b) (hc : H.Connected) (n : ℕ) : Large n H.orders := by
  induction n with
  | zero =>
    obtain ⟨U,V,T,a,b,c,J,r,s,t,i,j,k,_,_,e⟩ := larger H ha hb hc (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨U,V,T,a,b,c,J,r,s,t,i,j,k,Nat.zero_le _,Nat.zero_le _,e⟩
  | succ n ih =>
    obtain ⟨U,V,T,a,b,c,J,r,s,t,_,_,_,l,u,e⟩ := ih
    rw [← e]
    exact larger J r s t l u

open TwoStars.Examples in
theorem sharp (n : ℕ) (k : ℕ) (hk : k = 4 ∨ k = 5 ∨ k = 6) :
    ∃ F : Finset Order, F.card = k ∧ Large n F := by
  rcases hk with rfl|rfl|rfl
  · exact ⟨_,four_exact.1,arbitrarily_large four degrees.1.1 degrees.1.2 connected.1 n⟩
  · exact ⟨_,five_exact.1,arbitrarily_large five degrees.2.1.1 degrees.2.1.2 connected.2.1 n⟩
  · exact ⟨_,six_exact.1,arbitrarily_large six degrees.2.2.1 degrees.2.2.2 connected.2.2 n⟩
end TwoStars.Pole
