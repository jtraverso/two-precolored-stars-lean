/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Residual
public import StarBoundary.Exterior
public import StarBoundary.Splice

@[expose] public section

namespace TwoStars.Pole
open Finset GalvinMultigraph TwoStars.Paths
open scoped Classical
universe u v w
variable {A : Type u} {B : Type v} {E : Type w} [Fintype A] [Fintype B] [Fintype E]
variable {K : Pole A B E} {s : Finset A} {t : Finset B}

theorem decreases (diff : ∃ x y, ¬ (x ∈ s ↔ y ∈ t)) :
    Fintype.card {x // x ∉ s} + Fintype.card {y // y ∉ t} <
    Fintype.card A + Fintype.card B := by
  have l := Fintype.card_le_of_injective (fun x : {x // x ∉ s} => x.val) Subtype.val_injective
  have r := Fintype.card_le_of_injective (fun y : {y // y ∉ t} => y.val) Subtype.val_injective
  obtain ⟨x,y,h⟩ := diff
  by_cases z : x ∈ s
  · have := Fintype.card_subtype_lt (p := fun u => u ∉ s) (x := x) (not_not.mpr z)
    omega
  · have q : y ∈ t := Classical.byContradiction fun n => h (iff_of_false z n)
    have := Fintype.card_subtype_lt (p := fun u => u ∉ t) (x := y) (not_not.mpr q)
    omega

theorem two_ports (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    (ih : Bound.{u,v,w} (Fintype.card A + Fintype.card B)) (cut : K.BalancedCut 1) :
    K.PairAvoidance := by
  obtain ⟨x,y,l,r,a,b,sh,L,R,pos,_⟩ := cut
  have bal := K.cut_balance ha hb x y
  rw [sh.left,sh.right,sh.out,sh.back] at bal
  have sz : x.card = y.card := by omega
  obtain ⟨d⟩ := sh.seam L R pos
  obtain ⟨l',r'⟩ := d.wire.degrees ha hb
  have good := ih d.wire.minor (decreases sh.diff) l' r' (d.connected hc)
  obtain ⟨c,_,proper⟩ := galvin_of_degree_bound K.a K.b 4 (fun z => (ha z).le) (fun z => (hb z).le)
    (fun _ => (univ : Finset Color)) (by simp)
  intro p
  obtain ⟨g,ok,h⟩ := good p
  exact d.transmit proper (d.twin_color ha hb sz proper) p ok h

/-- Any smallest counterexample has a balanced four-port shore. -/
theorem last_cut (K : Pole A B E) (ha : Four K.a) (hb : Four K.b) (hc : K.Connected)
    (ih : Bound.{u,v,w} (Fintype.card A + Fintype.card B)) (bad : ¬ K.PairAvoidance) :
    K.FreeEntries ∧ ¬ K.BalancedCut 1 ∧ K.BalancedCut 2 := by
  obtain ⟨free,cut⟩ := K.residual ha hb hc ih bad
  have no : ¬ K.BalancedCut 1 := fun h => bad (two_ports ha hb hc ih h)
  exact ⟨free,no,cut.resolve_left no⟩

/-- The induction interface involves ordinary poles only. -/
def FourPortStep : Prop :=
  ∀ {X : Type u} {Y : Type v} {D : Type w} [Fintype X] [Fintype Y] [Fintype D]
    (G : Pole X Y D), Four G.a → Four G.b → G.Connected →
    Bound.{u,v,w} (Fintype.card X + Fintype.card Y) →
    G.FreeEntries → ¬ G.BalancedCut 1 → G.BalancedCut 2 → G.PairAvoidance

theorem induction_of_four_port (h : FourPortStep.{u,v,w}) (n : Nat) : Bound.{u,v,w} n := by
  induction n with
  | zero =>
    intro X Y D _ _ _ G sz
    omega
  | succ n ih =>
    intro X Y D _ _ _ G sz ha hb hc
    have b : Bound.{u,v,w} (Fintype.card X + Fintype.card Y) := by
      intro _ _ _ _ _ _ K size
      exact ih K (by omega)
    by_contra bad
    obtain ⟨free,no,cut⟩ := G.last_cut ha hb hc b bad
    exact bad (h G ha hb hc b free no cut)

end TwoStars.Pole
