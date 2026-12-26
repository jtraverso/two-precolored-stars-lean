/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Identifiers

@[expose] public section

namespace TwoStars.Pole.Choice
open Finset TwoStars.Switch TwoStars.Switch.Marking
open scoped Classical
noncomputable section
variable {A B E : Type*} [Fintype E] {K : Pole A B E} {o : Order} (s : K.Choice o)

def trim {X : Type*} (x z : X) : Option {u : X // u ≠ x} :=
  if h : z = x then none else some ⟨z,h⟩

theorem trim_back {X : Type*} {x : X} (v : Option {u : X // u ≠ x}) :
    trim x (back x v) = v := by
  cases v with
  | none => simp [trim,back]
  | some u => simp [trim,back,u.property]

theorem endpoints (g : s.G) :
    s.marking.putX s.chart.left g = (K.a (s.code g)).map (trim s.x) ∧
    s.marking.putY s.chart.right g = (K.b (s.code g)).map (trim s.y) := by
  obtain ⟨l,r⟩ := s.incidences g
  rw [← l,← r]
  simp [Function.comp_def,trim_back]

def ordinary (g : s.G) : Option E :=
  match s.code g with
  | .inl e => some e
  | .inr _ => none

theorem strong [Fintype A] [Fintype B] (h : K.Cut3) : Strong (s.marking.putX s.chart.left) (s.marking.putY s.chart.right) := by
  intro a b nc S covers
  let X : Finset A := univ.filter fun x => a (trim s.x x) = true
  let Y : Finset B := univ.filter fun y => b (trim s.y y) = true
  have nontriv : ∃ x y, ¬ (x ∈ X ↔ y ∈ Y) := by
    by_contra! all
    have eq (u : Option s.L) (v : Option s.R) : a u = b v := by
      have same := all (back s.x u) (back s.y v)
      simpa [X,Y,trim_back] using same
    exact nc ⟨b none,fun i => eq i none,fun j => (eq none j).symm.trans (eq none none)⟩
  let L := hit K.left X
  let R := hit K.right Y
  have low := h X Y nontriv
  have sub : (L \ R) ∪ (R \ L) ⊆ (S.filterMap s.ordinary).toFinset := by
    intro e he
    have neq : a (trim s.x (K.left e)) ≠ b (trim s.y (K.right e)) := by
      intro same
      simp [L,R,X,Y,same] at he
    obtain ⟨hx,hy⟩ := s.endpoints (s.locate e)
    rw [s.code_locate] at hx hy
    have mem := covers (s.locate e) _ _ hx hy neq
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨s.locate e,mem,by simp [ordinary,s.code_locate]⟩)
  have dis : Disjoint (L \ R) (R \ L) :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis] at bound
  exact low.trans (bound.trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _)))

end
end TwoStars.Pole.Choice
