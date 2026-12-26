/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Collapse

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
variable {K : Pole A B E} {s : Finset A} {t : Finset B}

def Cut2 (K : Pole A B E) : Prop :=
  ∀ (s : Finset A) (t : Finset B), (∃ x y, ¬ (x ∈ s ↔ y ∈ t)) →
    2 ≤ (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card

theorem Shore.one {l r a b : Nat} (d : K.Shore s t l r a b)
    (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    (no : ¬ K.BalancedCut 1) (sz : l+r ≤ 3) (h : a+b=1) : K.PairAvoidance := by
  rcases d.cases_small ha hb sz (by omega) (by omega) with pair|p|p|p|p|four|p|p
  · exact (no ⟨_,_,_,_,_,_,d,pair.1,pair.2,by omega,by omega,by simp⟩).elim
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p; exact d.straight ha hb
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p; exact Shore.straight d.flip ha hb
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p; exact d.mixed ha hb hc
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := p; exact Shore.mixed d.flip ha hb hc
  · omega
  · omega
  · omega

theorem no_bridge (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    (no : ¬ K.BalancedCut 1) (bad : ¬ K.PairAvoidance) : K.Cut2 := by
  intro s t diff
  let l := (hit K.l s).card
  let r := (hit K.r t).card
  let a := (hit K.left s \ hit K.right t).card
  let b := (hit K.right t \ hit K.left s).card
  have d : K.Shore s t l r a b := ⟨diff,rfl,rfl,rfl,rfl⟩
  change 2 ≤ a+b
  by_contra! tiny
  have pos : a+b ≠ 0 := by
    intro z
    have ab : hit K.left s = hit K.right t := by
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show a = 0 by omega)))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show b = 0 by omega)))
    obtain ⟨x,y,h⟩ := diff
    apply h
    apply hc s t _ x y
    intro e
    simpa only [mem_hit] using (show e ∈ hit K.left s ↔ e ∈ hit K.right t by rw [ab])
  by_cases sz : l+r ≤ 3
  · exact bad (d.one ha hb hc no sz (by omega))
  · exact bad (d.flip.one ha hb hc no (by omega) (by omega))

set_option maxHeartbeats 900000 in
omit [Fintype A] [Fintype B] in
theorem shore_connected (two : K.Cut2)
    (cut : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 2)
    (outside : ∃ x, x ∉ s)
    (u : Finset A) (v : Finset B)
    (same : ∀ e, K.left e ∈ s → K.right e ∈ t → (K.left e ∈ u ↔ K.right e ∈ v))
    (x : A) (y : B) (hx : x ∈ s) (hy : y ∈ t) : x ∈ u ↔ y ∈ v := by
  obtain ⟨z,hz⟩ := outside
  by_contra fail
  have bound (a : Finset A) (b : Finset B) (non : x ∈ a ∨ y ∈ b) :
      2 ≤ (hit K.left (s ∩ a) \ hit K.right (t ∩ b)).card +
        (hit K.right (t ∩ b) \ hit K.left (s ∩ a)).card := by
    apply two
    by_cases w : y ∈ b
    · exact ⟨z,y,by simp [hz,hy,w]⟩
    · exact ⟨x,y,by simp [hx,non.resolve_right w,w]⟩
  have l := bound u v (by tauto)
  have r := bound (s \ u) (t \ v) (by simp only [mem_sdiff]; tauto)
  let X := hit K.left s \ hit K.right t
  let Y := hit K.right t \ hit K.left s
  have xx (a : Finset A) (b : Finset B)
      (agree : ∀ i, K.left i ∈ s → K.right i ∈ t → (K.left i ∈ a ↔ K.right i ∈ b)) :
      hit K.left (s ∩ a) \ hit K.right (t ∩ b) = X ∩ hit K.left a ∧
      hit K.right (t ∩ b) \ hit K.left (s ∩ a) = Y ∩ hit K.right b := by
    constructor <;> ext i <;> simp only [X,Y,mem_sdiff,mem_hit,mem_inter] <;>
      have := agree i <;> tauto
  obtain ⟨l1,l2⟩ := xx u v same
  obtain ⟨r1,r2⟩ := xx (s \ u) (t \ v) (by
    intro i a b; simp [a,b,same i a b])
  rw [l1,l2] at l
  rw [r1,r2] at r
  have zx : X ∩ hit K.left (s \ u) = X \ hit K.left u := by
    ext; simp only [X,mem_inter,mem_sdiff,mem_hit]; tauto
  have zy : Y ∩ hit K.right (t \ v) = Y \ hit K.right v := by
    ext; simp only [Y,mem_inter,mem_sdiff,mem_hit]; tauto
  rw [zx,zy] at r
  have a := card_sdiff_add_card_inter X (hit K.left u)
  have b := card_sdiff_add_card_inter Y (hit K.right v)
  change X.card + Y.card = 2 at cut
  omega

end TwoStars.Pole
