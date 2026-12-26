/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Minor
public import StarBoundary.Paint

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
universe u v w

/-- Every remaining two-edge cut reduces to a smaller connected pole.
The two closures of its four-port shore cover both color patterns. -/
theorem four_port_step : FourPortStep.{u,v,w} := by
  intro A B E _ _ _ K ha hb hc ih _ no cut
  by_contra bad
  have two := no_bridge ha hb hc no bad
  obtain ⟨s,t,l,r,a,b,sh,L,R,_,_,size⟩ := cut
  have m := size rfl
  obtain ⟨d⟩ := sh.band L R m
  have sum : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 2 := by
    rw [sh.out,sh.back,m]
  have out : ∃ x, x ∉ s := by
    by_contra! all
    have z : hit K.l s = univ := by ext; simp [all]
    have h := sh.left
    rw [z,card_univ] at h
    change Fintype.card (Fin 3) = l at h
    rw [Fintype.card_fin] at h
    omega
  have small := d.minor_avoid two ha hb sh.diff sum ih
  apply bad
  intro p
  obtain ⟨g,hg⟩ := d.outside_color small p
  exact hg.complete ha hb two sum out

variable {A : Type u} {B : Type v} {E : Type w} [Fintype A] [Fintype B] [Fintype E]
variable (K : Pole A B E)

/-- Lemma 1.2. No simplicity, cut-size, or distinct-endpoint hypothesis. -/
theorem avoidance (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) : K.PairAvoidance :=
  induction_of_four_port four_port_step _ K (Nat.lt_succ_self _) ha hb hc

/-- The classification in Theorem 1.1, including the parity refinement. -/
theorem classification (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) :
    (∀ side : Bool, ∃ i j : I, i ≠ j ∧ (side,i) ∈ K.orders ∧ (side,j) ∈ K.orders) ∧
    4 ≤ K.orders.card ∧
    (K.orders.card = 4 ↔ ∃ i j, K.MixedAt i j) ∧
    ((¬∃ i j, K.MixedAt i j) → 5 ≤ K.orders.card) := by
  have av := K.avoidance ha hb hc
  refine ⟨?_,K.classification_of_avoidance ha hb hc av⟩
  simpa only [mem_orders] using parity_pair _ (K.to_avoid av)

end TwoStars.Pole
