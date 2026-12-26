/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Contract

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*}
noncomputable def inside {X : Type*} (s : Finset X) := s.image some
@[simp] theorem is_in {X : Type*} {s : Finset X} {x : X} :
    some x ∈ inside s ↔ x ∈ s := by simp [inside]
@[simp] theorem not_in {X : Type*} (s : Finset X) : none ∉ inside s := by simp [inside]

structure Seam (K : Pole A B E) (s : Finset A) (t : Finset B) where
  u : Edges E
  v : Edges E
  forward : ∀ e, K.a e ∈ inside s ∧ K.b e ∉ inside t ↔ e = u
  reverse : ∀ e, K.b e ∈ inside t ∧ K.a e ∉ inside s ↔ e = v
  live : K.a v ≠ none ∨ K.b u ≠ none

namespace Seam
variable {K : Pole A B E} {s : Finset A} {t : Finset B} (d : K.Seam s t)
noncomputable def flip := Equiv.swap d.u d.v

theorem src : K.a d.u ∈ inside s ∧ K.b d.u ∉ inside t := (d.forward _).mpr rfl
theorem dst : K.b d.v ∈ inside t ∧ K.a d.v ∉ inside s := (d.reverse _).mpr rfl

@[simp] theorem twist (e) : d.flip (d.flip e) = e := Equiv.swap_apply_self _ _ _
@[simp] theorem swap_u : d.flip d.u = d.v := Equiv.swap_apply_left _ _
@[simp] theorem swap_v : d.flip d.v = d.u := Equiv.swap_apply_right _ _

theorem side (e : Edges E) : K.a e ∈ inside s ↔ K.b (d.flip e) ∈ inside t := by
  by_cases x : e = d.u
  · rw [x,d.swap_u]; exact iff_of_true d.src.1 d.dst.1
  by_cases y : e = d.v
  · rw [y,d.swap_v]; exact iff_of_false d.dst.2 d.src.2
  rw [show d.flip e = e from Equiv.swap_apply_of_ne_of_ne x y]
  have h := mt (d.forward e).mp x
  have k := mt (d.reverse e).mp y
  tauto

theorem center : d.flip (lStar none) = lStar none := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro e; have z := d.src.1; rw [← e] at z; exact not_in _ z
  · intro e; have z := d.dst.1; rw [← e] at z; exact not_in _ z

theorem spokeL (i : I) : K.a (d.flip (lStar (some i))) ≠ none := by
  have y : lStar (some i) ≠ d.v := by
    intro e; have z := d.dst.1; rw [← e] at z; exact not_in _ z
  by_cases x : lStar (some i) = d.u
  · rw [x,d.swap_u]
    exact d.live.resolve_right (by rw [← x]; simp [lStar,b])
  rw [show d.flip _ = _ from Equiv.swap_apply_of_ne_of_ne x y]
  simp [lStar,a]

theorem spokeR (i : I) : K.b (d.flip (rStar (some i))) ≠ none := by
  have x : rStar (some i) ≠ d.u := by
    intro e; have z := d.src.1; rw [← e] at z; exact not_in _ z
  by_cases y : rStar (some i) = d.v
  · rw [y,d.swap_v]
    exact d.live.resolve_left (by rw [← y]; simp [rStar,a])
  rw [show d.flip _ = _ from Equiv.swap_apply_of_ne_of_ne x y]
  simp [rStar,b]

end Seam

structure Wire (K : Pole A B E) (s : Finset A) (t : Finset B) where
  flip : Equiv.Perm (Edges E)
  twist : ∀ e, flip (flip e) = e
  side : ∀ e, K.a e ∈ inside s ↔ K.b (flip e) ∈ inside t
  center : flip (lStar none) = lStar none
  spokeL : ∀ i, K.a (flip (lStar (some i))) ≠ none
  spokeR : ∀ i, K.b (flip (rStar (some i))) ≠ none

noncomputable def Seam.wire {K : Pole A B E} {s : Finset A} {t : Finset B}
    (d : K.Seam s t) : K.Wire s t := ⟨d.flip,d.twist,d.side,d.center,d.spokeL,d.spokeR⟩

namespace Wire
variable {K : Pole A B E} {s : Finset A} {t : Finset B} (d : K.Wire s t)
attribute [local simp] twist
abbrev Ext := {e // K.a e ∉ inside s ∧ K.a e ≠ none ∧ K.b (d.flip e) ≠ none}

noncomputable def outside {X : Type*} (S : Finset X) (x : Option X)
    (h : x ∉ inside S) (n : x ≠ none) : {u // u ∉ S} :=
  ⟨x.get (Option.ne_none_iff_isSome.mp n),by cases x with
    | none => exact (n rfl).elim
    | some z => exact fun hz => h (is_in.mpr hz)⟩

theorem val_outside {X : Type*} {S : Finset X} {x : Option X} {h n} :
    some (outside S x h n).val = x := Option.some_get _

noncomputable def minor : Pole {x // x ∉ s} {y // y ∉ t} d.Ext where
  left e := outside s _ e.property.1 e.property.2.1
  right e := outside t _ (mt (d.side _).mpr e.property.1) e.property.2.2
  l i := outside s _ (mt (d.side (d.flip (lStar (some i)))).mp (by rw [d.twist]; exact not_in t)) (d.spokeL i)
  r i := outside t _ (mt (d.side (rStar (some i))).mpr (not_in s)) (d.spokeR i)

noncomputable def rep : Edges d.Ext → Edges E
  | .inl e => e.val
  | .inr (.inl i) => d.flip (lStar i)
  | .inr (.inr j) => rStar (some j)

theorem ends (e : Edges d.Ext) :
    (d.minor.a e).map Subtype.val = K.a (d.rep e) ∧
    (d.minor.b e).map Subtype.val = K.b (d.flip (d.rep e)) := by
  rcases e with e|((_|i)|j)
  · simp only [Pole.a,Pole.b,minor,Option.map_some,val_outside,rep]
    exact ⟨trivial,trivial⟩
  · rw [rep,d.center,d.center]; exact ⟨rfl,rfl⟩
  · simp [Pole.a,Pole.b,minor,rep,val_outside,lStar]
  · simp [Pole.a,Pole.b,minor,rep,val_outside,rStar]

end Wire
end TwoStars.Pole
