/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Std

@[expose] public section

/-!
The six image lists in the text, in even and odd triples.
All finite checks below are by kernel reduction, with no native oracle.
-/
namespace TwoStars

abbrev I := Fin 3
/-- Permutations i ↦ i+k (false) and i ↦ k-i (true), modulo 3. -/
abbrev Order := Bool × I

private instance (P : Order → Prop) [DecidablePred P] : Decidable (∀ p, P p) :=
  decidable_of_iff ((∀ k : I, P (false,k)) ∧ (∀ k : I, P (true,k)))
    ⟨fun h ⟨s,k⟩ => by cases s; exact h.1 k; exact h.2 k,
     fun h => ⟨fun k => h (false,k),fun k => h (true,k)⟩⟩

private instance (P : Order → Prop) [DecidablePred P] : Decidable (∃ p, P p) :=
  decidable_of_iff ((∃ k : I, P (false,k)) ∨ (∃ k : I, P (true,k))) (by
    constructor
    · rintro (⟨k,h⟩|⟨k,h⟩)
      · exact ⟨(false,k), h⟩
      · exact ⟨(true,k), h⟩
    · rintro ⟨⟨s,k⟩,h⟩
      cases s
      · exact .inl ⟨k,h⟩
      · exact .inr ⟨k,h⟩)

set_option maxHeartbeats 1500000

def act (p : Order) (i : I) : I :=
  if p.1 then ⟨(p.2.val + 3 - i.val) % 3, Nat.mod_lt _ (Nat.succ_pos 2)⟩
  else ⟨(i.val + p.2.val) % 3, Nat.mod_lt _ (Nat.succ_pos 2)⟩

theorem acts_bijectively : ∀ p : Order,
    (∀ i j, act p i = act p j → i = j) ∧ (∀ j, ∃ i, act p i = j) := by decide

theorem codes_unique : ∀ p q : Order, (∀ i, act p i = act q i) → p = q := by decide

theorem exhausts : ∀ x y z : I, x ≠ y → y ≠ z → x ≠ z →
    ∃ p : Order, act p 0 = x ∧ act p 1 = y ∧ act p 2 = z := by decide

theorem avoids_iff : ∀ p q : Order,
    (∀ i, act p i ≠ act q i) ↔ p.1 = q.1 ∧ p ≠ q := by decide

theorem common_entry : ∀ p q : Order, p.1 ≠ q.1 →
    ∃ i : I, ∀ r : Order, act r i = act p i ↔ r = p ∨ r = q := by decide

/-- The graph-theoretic input to the counting argument, Lemma 1.2. -/
def Avoid (F : Order → Prop) := ∀ p : Order, ∃ q, F q ∧ ∀ i, act p i ≠ act q i

theorem parity_pair (F : Order → Prop) (h : Avoid F) (s : Bool) :
    ∃ i j : I, i ≠ j ∧ F (s,i) ∧ F (s,j) := by
  obtain ⟨⟨s₁,i⟩,hi,hd⟩ := h (s,0)
  have he : s = s₁ := ((avoids_iff _ _).mp hd).1
  subst s₁
  obtain ⟨⟨s₂,j⟩,hj,hd'⟩ := h (s,i)
  obtain ⟨he',hne⟩ := (avoids_iff _ _).mp hd'
  change s = s₂ at he'
  subst s₂
  exact ⟨i,j,fun e => hne (congrArg (fun k => (s,k)) e), hi, hj⟩

theorem misses_at_most_one (F : Order → Prop) (h : Avoid F) (p q : Order)
    (hp : ¬F p) (hq : ¬F q) (hs : p.1 = q.1) : p = q := by
  obtain ⟨i,j,hij,hi,hj⟩ := parity_pair F h p.1
  have h3 : ∀ x y u v : I, x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u = v := by decide
  rcases p with ⟨s,u⟩
  rcases q with ⟨s',v⟩
  change s = s' at hs
  subst s'
  have f : ∀ k, F (s,k) → u ≠ k ∧ v ≠ k := by
    intro k hk
    constructor
    · intro e; subst u; exact hp hk
    · intro e; subst v; exact hq hk
  exact congrArg (fun k => (s,k)) (h3 i j u v hij (f i hi).1 (f j hj).1 (f i hi).2 (f j hj).2)

theorem two_missing_iff_forbidden (F : Order → Prop) (h : Avoid F) :
    (∃ p q, p ≠ q ∧ ¬F p ∧ ¬F q) ↔ ∃ i j, ∀ p, F p → act p i ≠ j := by
  constructor
  · rintro ⟨p,q,hne,hp,hq⟩
    obtain ⟨i,hi⟩ := common_entry p q (fun hs => hne (misses_at_most_one F h p q hp hq hs))
    refine ⟨i,act p i,?_⟩
    intro r hr e
    rcases (hi r).mp e with rfl|rfl
    · exact hp hr
    · exact hq hr
  · rintro ⟨i,j,hij⟩
    have cells : ∀ x y : I, ∃ p q : Order, p ≠ q ∧ act p x = y ∧ act q x = y := by decide
    obtain ⟨p,q,hne,hp,hq⟩ := cells i j
    exact ⟨p,q,hne,fun t => hij p t hp,fun t => hij q t hq⟩

end TwoStars
