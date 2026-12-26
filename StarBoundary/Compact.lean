/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Step

@[expose] public section

namespace TwoStars.Pole.Choice
open TwoStars.Switch TwoStars.Switch.Marking TwoStars.Paths
open scoped Classical
noncomputable section
variable {A B E : Type*} [Fintype E] {K : Pole A B E} {o : Order} (s : K.Choice o)
abbrev H := OpenEdge s.D s.t s.p
abbrev F := s.D ⊕ Fin (s.t-s.p)

def tail (j : Fin (s.t-s.p)) : Fin s.t := ⟨j.val+s.p,by omega⟩

def small : Pole s.L s.R s.F where
  left := Sum.elim s.chart.a (s.chart.s ∘ s.tail)
  right := Sum.elim s.chart.b s.chart.z
  l i := if h : i.val < s.p then s.chart.s ⟨i.val,by have := s.ht; have := s.hp1; omega⟩
    else s.chart.u ⟨i.val-s.p,by omega⟩
  r := s.chart.v

def project : s.H → Edges s.F
  | .inl d => .inl (.inl d)
  | .inr (.inl (.inl i)) => lStar (some (s.after i))
  | .inr (.inl (.inr i)) => rStar (some i)
  | .inr (.inr (.inl i)) => if h : i.val < s.p then
      lStar (some ⟨i.val,by have := s.hp1; omega⟩)
    else .inl (.inr ⟨i.val-s.p,by omega⟩)
  | .inr (.inr (.inr _)) => lStar none

def sectionEdge : Edges s.F → s.H
  | .inl (.inl d) => .inl d
  | .inl (.inr j) => newL (s.tail j)
  | .inr (.inl (some i)) =>
    if h : i.val < s.p then newL ⟨i.val,by have := s.ht; have := s.hp1; omega⟩
    else oldL ⟨i.val-s.p,by omega⟩
  | .inr (.inr i) => oldR i
  | .inr (.inl none) => oldR 0

theorem project_exact {e : Edges s.F} (ne : e ≠ lStar none) :
    ∃! i, s.project i = e := by
  refine ⟨s.sectionEdge e,?_,?_⟩
  · rcases e with (d|j)|((_|i)|j)
    · rfl
    · simp [sectionEdge,newL,project,tail]
    · exact (ne rfl).elim
    · by_cases h : i.val < s.p
      · simp [sectionEdge,h,newL,project,lStar]
      · simp [sectionEdge,h,oldL,project,lStar,after,Nat.sub_add_cancel (Nat.le_of_not_lt h)]
    · rfl
  · rintro i rfl
    rcases i with d|((j|k)|(u|v))
    · rfl
    · simp [project,lStar,after,sectionEdge,oldL]
    · rfl
    · by_cases h : u.val < s.p
      · simp [project,h,lStar,sectionEdge,newL]
      · simp [project,h,sectionEdge,newL,tail,Nat.sub_add_cancel (Nat.le_of_not_lt h)]
    · exact (ne rfl).elim

theorem project_a (i : s.H) : s.small.a (s.project i) = s.chart.left i := by
  rcases i with d|((j|k)|(u|v))
  · rfl
  · simp [small,project,lStar,a,after,Ends.left]
  · rfl
  · by_cases h : u.val < s.p
    · simp [project,h,small,a,lStar,Ends.left]
    · simp [project,h,small,a,Ends.left,tail,Nat.sub_add_cancel (Nat.le_of_not_lt h)]
  · rfl

theorem small_list : s.marking.smallOriginals.map s.project =
    [lStar (some 0),lStar (some 1),lStar (some 2),
     rStar (some 0),rStar (some 1),rStar (some 2)] := by
  cases s with
  | mk x y p t hp ht σ τ paired moved bare lc rc xy =>
    rcases hp with rfl|rfl <;> rcases ht with rfl|rfl <;> rfl

end
end TwoStars.Pole.Choice
