/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Paths
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Push

@[expose] public section

namespace TwoStars.Paths
open scoped Classical
variable {A B E : Type*}
abbrev Color := Fin 4

def Full (l : E → Option A) (c : E → Color) : Prop :=
  ∀ u i, ∃! e, l e = some u ∧ c e = i

abbrev Chosen (c : E → Color) (a b : Color) := {e // c e = a ∨ c e = b}

variable (l : E → Option A) (r : E → Option B) (c : E → Color) (a b : Color)

def source (x : Chosen c a b) : Option (A ⊕ B) :=
  if c x.val = a then (r x.val).map Sum.inr else (l x.val).map Sum.inl

def target (x : Chosen c a b) : Option (A ⊕ B) :=
  if c x.val = a then (l x.val).map Sum.inl else (r x.val).map Sum.inr

private theorem lift {V : Type*} (m : E → Option V) (hm : Full m c) (u : V)
      (i : Color) (hi : i = a ∨ i = b) :
      ∃! x : Chosen c a b, m x.val = some u ∧ c x.val = i := by
    obtain ⟨e,he,h⟩ := hm u i
    exact ⟨⟨e,he.2.symm ▸ hi⟩,he,fun y hy => Subtype.ext (h _ hy)⟩

theorem orient (ne : a ≠ b) (hl : Full l c) (hr : Full r c) :
    UnitIncidence (source l r c a b) ∧ UnitIncidence (target l r c a b) := by
  constructor <;> rintro (u|v)
  · convert lift c a b l hl u b (.inr rfl) using 1
    funext x
    rcases x.property with h|h <;> simp [source,h,ne,Ne.symm ne,Option.map_eq_some_iff]
  · convert lift c a b r hr v a (.inl rfl) using 1
    funext x
    rcases x.property with h|h <;> simp [source,h,Ne.symm ne,Option.map_eq_some_iff]
  · convert lift c a b l hl u a (.inl rfl) using 1
    funext x
    rcases x.property with h|h <;> simp [target,h,Ne.symm ne,Option.map_eq_some_iff]
  · convert lift c a b r hr v b (.inr rfl) using 1
    funext x
    rcases x.property with h|h <;> simp [target,h,ne,Ne.symm ne,Option.map_eq_some_iff]

noncomputable def repaint (D : Chosen c a b → Prop) (e : E) : Color :=
  if h : c e = a ∨ c e = b then
    if D ⟨e,h⟩ then Equiv.swap a b (c e) else c e
  else c e

theorem full_repaint (hl : Full l c) (D : Chosen c a b → Prop)
    (agree : ∀ x y : Chosen c a b, ∀ u, l x.val = some u → l y.val = some u →
      c x.val = a → c y.val = b → (D x ↔ D y)) :
    Full l (repaint c a b D) := by
  intro u i
  obtain ⟨x,⟨hx,ha⟩,uniq⟩ := hl u a
  let z : Chosen c a b := ⟨x,.inl ha⟩
  let f : Equiv.Perm Color := if D z then Equiv.swap a b else Equiv.refl _
  have local_eq (e) (he : l e = some u) : repaint c a b D e = f (c e) := by
    unfold repaint
    split
    next h =>
      have same : D ⟨e,h⟩ ↔ D z := by
        rcases h with h|h
        · obtain rfl := uniq e ⟨he,h⟩
          rfl
        · exact (agree z _ u hx he ha h).symm
      simp only [same,f]
      split <;> rfl
    next h =>
      push Not at h
      by_cases hz : D z
      · simp [f,hz,Equiv.swap_apply_of_ne_of_ne h.1 h.2]
      · simp [f,hz]
  obtain ⟨e,⟨he,hc⟩,hu⟩ := hl u (f.symm i)
  refine ⟨e,⟨he,by rw [local_eq _ he,hc,f.apply_symm_apply]⟩,?_⟩
  rintro d ⟨hd,h⟩
  rw [local_eq _ hd] at h
  exact hu _ ⟨hd,f.injective (by rw [h,f.apply_symm_apply])⟩

/-- With a left port of color a or a right port of color b as input,
the outputs are precisely left b and right a. Any subfamily can be switched. -/
theorem switch_paths [Finite E] (ne : a ≠ b) (hl : Full l c) (hr : Full r c) :
    ∃ f : {x // source l r c a b x = none} ≃ {x // target l r c a b x = none},
    ∀ pick : {x // source l r c a b x = none} → Prop,
    ∃ D : Chosen c a b → Prop,
      (∀ x : {x // source l r c a b x = none}, D x.val ↔ pick x) ∧
      (∀ x, D (f x).val ↔ pick x) ∧
      Full l (repaint c a b D) ∧ Full r (repaint c a b D) := by
  obtain ⟨hs,ht⟩ := orient l r c a b ne hl hr
  obtain ⟨f,hf⟩ := mark_paths hs ht
  refine ⟨f,fun pick => ?_⟩
  obtain ⟨D,dx,dy,hD⟩ := hf pick
  refine ⟨D,dx,dy,full_repaint l c a b hl D ?_,full_repaint r c a b hr D ?_⟩
  · intro x y u hx hy ha hb
    apply hD x y (.inl u)
    · simp [target,ha,hx]
    · simp [source,hb,Ne.symm ne,hy]
  · intro x y v hx hy ha hb
    apply Iff.symm
    apply hD y x (.inr v)
    · simp [target,hb,Ne.symm ne,hy]
    · simp [source,ha,hx]

end TwoStars.Paths
