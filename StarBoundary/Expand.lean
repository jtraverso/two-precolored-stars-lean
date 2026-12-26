/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Classification

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph Finset
variable {A B E : Type*}

/-- One copy per ordinary edge or port. The old centers stay adjacent. -/
abbrev Cell (E : Type*) := E ⊕ (I ⊕ I)
abbrev Node (A E : Type*) := A ⊕ (Cell E × Option I)
abbrev Tile := {ij : Option I × Option I // ij ≠ (none,none)}
abbrev Interior (E : Type*) := ((E ⊕ I) ⊕ (E ⊕ I)) ⊕ (Cell E × Tile)
def unitEdge : Cell E → Edges E
  | .inl e => .inl e
  | .inr (.inl i) => lStar (some i)
  | .inr (.inr j) => rStar (some j)

def expand (K : Pole A B E) : Pole (Node A E) (Node B E) (Interior E) where
  left
    | .inl (.inl (.inl e)) => .inl (K.left e)
    | .inl (.inl (.inr i)) => .inl (K.l i)
    | .inl (.inr (.inl e)) => .inr (.inl e,none)
    | .inl (.inr (.inr j)) => .inr (.inr (.inr j),none)
    | .inr (d,q) => .inr (d,q.val.1)
  right
    | .inl (.inr (.inl e)) => .inl (K.right e)
    | .inl (.inr (.inr j)) => .inl (K.r j)
    | .inl (.inl (.inl e)) => .inr (.inl e,none)
    | .inl (.inl (.inr i)) => .inr (.inr (.inl i),none)
    | .inr (d,q) => .inr (d,q.val.2)
  l i := .inr (.inr (.inl i),none)
  r j := .inr (.inr (.inr j),none)

def atA : Edges E → Edges (Interior E)
  | .inl e => .inl (.inl (.inl (.inl e)))
  | .inr (.inl none) => lStar none
  | .inr (.inl (some i)) => .inl (.inl (.inl (.inr i)))
  | .inr (.inr j) => rStar (some j)
def atB : Edges E → Edges (Interior E)
  | .inl e => .inl (.inl (.inr (.inl e)))
  | .inr (.inl none) => lStar none
  | .inr (.inl (some i)) => lStar (some i)
  | .inr (.inr j) => .inl (.inl (.inr (.inr j)))

def row (d : Cell E) (i j : Option I) : Edges (Interior E) :=
  if h : (i,j) = (none,none) then atB (unitEdge d) else .inl (.inr (d,⟨(i,j),h⟩))
def col (d : Cell E) (i j : Option I) : Edges (Interior E) :=
  if h : (i,j) = (none,none) then atA (unitEdge d) else .inl (.inr (d,⟨(i,j),h⟩))

variable (K : Pole A B E)
theorem simple_expand :
    Function.Injective (fun e => (K.expand.left e,K.expand.right e)) ∧
    Function.Injective K.expand.l ∧ Function.Injective K.expand.r := by
  refine ⟨?_,fun _ _ h => by simpa [expand] using h,fun _ _ h => by simpa [expand] using h⟩
  rintro (((e|i)|(f|j))|⟨u,⟨⟨a,b⟩,m⟩⟩) (((e'|i')|(f'|j'))|⟨v,⟨⟨c,d⟩,n⟩⟩) h <;>
    simp [expand,Subtype.ext_iff] at h ⊢ <;> tauto

theorem expand_connected [Fintype A] [Fintype B] (hc : K.Connected) : K.expand.Connected := by
  intro S T eq x y
  have tile (d : Cell E) (i j : Option I) (n : (i,j) ≠ (none,none)) :
      Sum.inr (d,i) ∈ S ↔ Sum.inr (d,j) ∈ T := eq (.inr (d,⟨(i,j),n⟩))
  have cell (d : Cell E) (i j : Option I) : Sum.inr (d,i) ∈ S ↔ Sum.inr (d,j) ∈ T :=
    (tile d i (some 0) (by simp)).trans ((tile d (some 0) (some 0) (by simp)).symm.trans
      (tile d (some 0) j (by simp)))
  classical
  let U := univ.filter fun a => Sum.inl a ∈ S
  let V := univ.filter fun b => Sum.inl b ∈ T
  have X (a b) : Sum.inl a ∈ S ↔ Sum.inl b ∈ T := by
    have same (e : E) : K.left e ∈ U ↔ K.right e ∈ V := by
      simp only [U,V,mem_filter,mem_univ,true_and]
      exact (eq (.inl (.inl (.inl e)))).trans ((cell (.inl e) none none).symm.trans (eq (.inl (.inr (.inl e)))))
    simpa [U,V] using hc U V same a b
  have anchor (d : Cell E) : Sum.inr (d,none) ∈ S ↔ Sum.inl (K.r 0) ∈ T := by
    rcases d with e|i|j
    · exact (cell _ none none).trans ((eq (.inl (.inl (.inl e)))).symm.trans (X _ _))
    · exact (cell _ none none).trans ((eq (.inl (.inl (.inr i)))).symm.trans (X _ _))
    · exact (eq (.inl (.inr (.inr j)))).trans ((X (K.l 0) _).symm.trans (X _ _))
  have left (x : Node A E) : x ∈ S ↔ Sum.inl (K.r 0) ∈ T := by
    rcases x with a|⟨d,i⟩
    · exact X _ _
    · exact (cell d i none).trans ((cell d none none).symm.trans (anchor d))
  apply (left x).trans
  rcases y with b|⟨d,j⟩
  · exact (X (K.l 0) _).symm.trans (X _ _)
  · exact (anchor d).symm.trans (cell d none j)

end TwoStars.Pole
