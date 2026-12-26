/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace TwoStars.Paths
variable {X V : Type*}

/-- A selected two-color edge is directed by its color. A missing endpoint
is a port. Entering and leaving edges at each vertex are unique. -/
def UnitIncidence (f : X → Option V) : Prop := ∀ v, ∃! e, f e = some v

inductive From (s t : X → Option V) (x : {e // s e = none}) : X → Prop
  | start : From s t x x.val
  | step {e f : X} {v : V} : From s t x e → t e = some v → s f = some v → From s t x f

variable {s t : X → Option V}

theorem unique_start (ht : UnitIncidence t) {x y : {e // s e = none}} {e : X}
    (hx : From s t x e) (hy : From s t y e) : x = y := by
  induction hx with
  | start =>
    have aux (d : X) (h : From s t y d) (hd : d = x.val) : x = y := by
      cases h with
      | start => exact Subtype.ext hd.symm
      | step _ _ h => rw [hd,x.property] at h; contradiction
    exact aux _ hy rfl
  | @step e f v _ h1 h2 ih =>
    cases hy with
    | start => rw [y.property] at h2; contradiction
    | @step d _ w hd h3 h4 =>
      obtain rfl := Option.some.inj (h2.symm.trans h4)
      obtain rfl := (ht v).unique h1 h3
      exact ih hd

theorem exit_exists [Finite X] (hs : UnitIncidence s) (ht : UnitIncidence t)
    (x : {e // s e = none}) : ∃ y : {e // t e = none}, From s t x y.val := by
  classical
  by_contra no
  have nxt (e : {e // From s t x e}) : ∃ f : {e // From s t x e}, ∃ v,
      t e.val = some v ∧ s f.val = some v := by
    cases h : t e.val with
    | none => exact (no ⟨⟨e.val,h⟩,e.property⟩).elim
    | some v =>
      obtain ⟨f,hf,_⟩ := hs v
      exact ⟨⟨f,.step e.property h hf⟩,v,rfl,hf⟩
  choose F hF using nxt
  have inj : Function.Injective F := by
    intro e d eq
    obtain ⟨v,h1,h2⟩ := hF e
    obtain ⟨w,h3,h4⟩ := hF d
    rw [eq] at h2
    obtain rfl := Option.some.inj (h2.symm.trans h4)
    exact Subtype.ext ((ht v).unique h1 h3)
  obtain ⟨e,he⟩ := (Finite.injective_iff_surjective.mp inj) ⟨x.val,.start⟩
  obtain ⟨v,_,h⟩ := hF e
  rw [he] at h
  change s x.val = _ at h
  rw [x.property] at h
  contradiction

theorem pairing [Finite X] (hs : UnitIncidence s) (ht : UnitIncidence t) :
    ∃ f : {e // s e = none} ≃ {e // t e = none}, ∀ x, From s t x (f x).val := by
  classical
  choose f hf using exit_exists hs ht
  choose g hg using exit_exists ht hs
  have fi : Function.Injective f := by
    intro x y eq
    exact unique_start ht (hf x) (eq.symm ▸ hf y : From s t y (f x).val)
  have gi : Function.Injective g := by
    intro x y eq
    exact unique_start hs (hg x) (eq.symm ▸ hg y : From t s y (g x).val)
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp (gi.comp fi)) (g y)
    exact ⟨x,gi hx⟩
  exact ⟨Equiv.ofBijective f ⟨fi,fs⟩,hf⟩

theorem mark_paths [Finite X] (hs : UnitIncidence s) (ht : UnitIncidence t) :
    ∃ f : {e // s e = none} ≃ {e // t e = none},
    ∀ pick : {e // s e = none} → Prop, ∃ mark : X → Prop,
      (∀ x : {e // s e = none}, mark x.val ↔ pick x) ∧ (∀ x, mark (f x).val ↔ pick x) ∧
      ∀ e d v, t e = some v → s d = some v → (mark e ↔ mark d) := by
  obtain ⟨f,hf⟩ := pairing hs ht
  refine ⟨f,?_⟩
  intro pick
  let mark := fun e => ∃ x, pick x ∧ From s t x e
  have test (x) (e) (h : From s t x e) : mark e ↔ pick x := by
    refine ⟨?_,fun p => ⟨x,p,h⟩⟩
    rintro ⟨y,py,hy⟩
    exact unique_start ht hy h ▸ py
  refine ⟨mark,fun x => test x _ .start,fun x => test x _ (hf x),?_⟩
  intro e d v he hd
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,.step h he hd⟩
  · rintro ⟨x,hx,h⟩
    cases h with
    | start => rw [x.property] at hd; contradiction
    | @step c _ w hc ht' hs' =>
      obtain rfl := Option.some.inj (hd.symm.trans hs')
      obtain rfl := (ht v).unique he ht'
      exact ⟨x,hx,hc⟩

end TwoStars.Paths
