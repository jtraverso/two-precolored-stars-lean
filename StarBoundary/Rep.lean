/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Seam

@[expose] public section

namespace TwoStars.Pole.Wire
open Finset
open scoped Classical
variable {A B E : Type*} {K : Pole A B E} {s : Finset A} {t : Finset B} (d : K.Wire s t)

theorem outside_rep (e : Edges d.Ext) : K.a (d.rep e) ∉ inside s := by
  rw [← (d.ends e).1]
  cases d.minor.a e with
  | none => exact not_in s
  | some x => exact fun h => x.property (is_in.mp h)

theorem rep_inj : Function.Injective d.rep := by
  intro i j eq
  have x := (d.ends i).1.trans ((congrArg K.a eq).trans (d.ends j).1.symm)
  have y := (d.ends i).2.trans ((congrArg (K.b ∘ d.flip) eq).trans (d.ends j).2.symm)
  rcases i with e|((_|u)|v) <;> rcases j with f|((_|k)|m) <;>
    simp only [Pole.a,Pole.b,Option.map_none,Option.map_some] at x y <;>
    first | contradiction | rfl | skip
  · exact congrArg Sum.inl (Subtype.ext eq)
  · simp [rep,lStar] at eq
    rw [eq]
  · simpa [rep,rStar] using eq

theorem rep_surj (e : Edges E) (he : K.a e ∉ inside s) : ∃ i, d.rep i = e := by
  by_cases x : K.a e = none
  · rcases e with e|((_|i)|j) <;> simp [Pole.a] at x
    · exact ⟨lStar none,d.center⟩
    · exact ⟨rStar (some j),rfl⟩
  by_cases y : K.b (d.flip e) = none
  · cases h : d.flip e with
    | inl i => rw [h] at y; cases y
    | inr k =>
      rcases k with i|j
      · exact ⟨lStar i,(congrArg d.flip h.symm).trans (d.twist e)⟩
      · rw [h] at y; cases y
  exact ⟨.inl ⟨e,he,x,y⟩,rfl⟩

theorem val_eq {X : Type*} {S : Finset X} {x y : Option {x // x ∉ S}} :
    x.map Subtype.val = y.map Subtype.val ↔ x = y := by
  cases x <;> cases y <;> simp [Subtype.ext_iff]

theorem outside_val {X : Type*} {S : Finset X} (x : Option {x // x ∉ S}) :
    x.map Subtype.val ∉ inside S := by
  cases x with
  | none => exact not_in S
  | some z => exact fun h => z.property (is_in.mp h)

theorem degrees (ha : Four K.a) (hb : Four K.b) :
    Four d.minor.a ∧ Four d.minor.b := by
  constructor
  · intro x
    refine Eq.trans ?_ (ha (x.map Subtype.val))
    apply fiber_card _ _ d.rep
    · intro i; rw [← (d.ends i).1,val_eq]
    · intro e h
      obtain ⟨i,hi⟩ := d.rep_surj e (by rw [h]; exact outside_val _)
      exact ⟨i,hi,fun j hj => d.rep_inj (hj.trans hi.symm)⟩
  · intro y
    refine Eq.trans ?_ (hb (y.map Subtype.val))
    apply fiber_card _ _ (d.flip ∘ d.rep)
    · intro i; rw [Function.comp_apply,← (d.ends i).2,val_eq]
    · intro e h
      obtain ⟨i,hi⟩ := d.rep_surj (d.flip e) (mt (d.side _).mp (by rw [d.twist,h]; exact outside_val _))
      have z : (d.flip ∘ d.rep) i = e := (congrArg d.flip hi).trans (d.twist e)
      exact ⟨i,z,fun j hj => d.rep_inj (d.flip.injective (hj.trans z.symm))⟩

noncomputable def index (e : Edges E) : Edges d.Ext :=
  if h : K.a e ∉ inside s then (d.rep_surj e h).choose else lStar none

theorem inverse (e) (h : K.a e ∉ inside s) : d.rep (d.index e) = e := by
  rw [index,dite_eq_left h]
  exact (d.rep_surj e h).choose_spec

theorem index_left (e) (h : K.a e ∉ inside s) :
    (d.minor.a (d.index e)).map Subtype.val = K.a e :=
  (d.ends _).1.trans (congrArg K.a (d.inverse _ h))

theorem index_right (e) (h : K.b e ∉ inside t) :
    (d.minor.b (d.index (d.flip e))).map Subtype.val = K.b e := by
  rw [(d.ends _).2,d.inverse _ (mt (d.side _).mp (by rw [d.twist]; exact h)),d.twist]

end TwoStars.Pole.Wire
