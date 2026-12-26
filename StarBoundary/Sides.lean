/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Expand

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph
variable {A B E : Type*} (K : Pole A B E)

theorem atA_spec (e : Edges E) : K.expand.a (atA e) = (K.a e).map Sum.inl := by
  rcases e with e|((_|i)|j) <;> rfl
theorem atB_spec (e : Edges E) : K.expand.b (atB e) = (K.b e).map Sum.inl := by
  rcases e with e|((_|i)|j) <;> rfl

theorem row_spec (d : Cell E) (i j : Option I) :
    K.expand.a (row d i j) = some (.inr (d,i)) := by
  unfold row
  split
  · rename_i h; cases h; rcases d with _|_|_ <;> rfl
  · rfl

theorem col_spec (d : Cell E) (i j : Option I) :
    K.expand.b (col d i j) = some (.inr (d,j)) := by
  unfold col
  split
  · rename_i h; cases h; rcases d with _|_|_ <;> rfl
  · rfl

theorem row_cover (e : Edges (Interior E)) :
    (∃ i, e = atA i) ∨ ∃ d i j, e = row d i j := by
  rcases e with (((k|i)|(m|j))|⟨d,⟨⟨x,y⟩,n⟩⟩)|((_|i)|j)
  · exact .inl ⟨.inl k,rfl⟩
  · exact .inl ⟨lStar (some i),rfl⟩
  · exact .inr ⟨.inl m,none,none,rfl⟩
  · exact .inr ⟨.inr (.inr j),none,none,rfl⟩
  · exact .inr ⟨d,x,y,by rw [row,dite_eq_right n]⟩
  · exact .inl ⟨lStar none,rfl⟩
  · exact .inr ⟨.inr (.inl i),none,none,rfl⟩
  · exact .inl ⟨rStar (some j),rfl⟩

theorem col_cover (e : Edges (Interior E)) :
    (∃ i, e = atB i) ∨ ∃ d j i, e = col d i j := by
  rcases e with (((k|i)|(m|j))|⟨d,⟨⟨x,y⟩,n⟩⟩)|((_|i)|j)
  · exact .inr ⟨.inl k,none,none,rfl⟩
  · exact .inr ⟨.inr (.inl i),none,none,rfl⟩
  · exact .inl ⟨.inl m,rfl⟩
  · exact .inl ⟨rStar (some j),rfl⟩
  · exact .inr ⟨d,y,x,by rw [col,dite_eq_right n]⟩
  · exact .inl ⟨lStar none,rfl⟩
  · exact .inl ⟨lStar (some i),rfl⟩
  · exact .inr ⟨.inr (.inr j),none,none,rfl⟩

def liftColor (c : Edges E → Fin 4) : Edges (Interior E) → Fin 4
  | .inl (.inl (.inl (.inl e))) | .inl (.inl (.inr (.inl e))) => c (.inl e)
  | .inl (.inl (.inl (.inr i))) => c (lStar (some i))
  | .inl (.inl (.inr (.inr j))) => c (rStar (some j))
  | .inl (.inr (d,q)) => Equiv.swap 3 (c (unitEdge d)) (square q.val.1 q.val.2)
  | .inr i => c (.inr i)

theorem lift_atA (c : Edges E → Fin 4) (e) : liftColor c (atA e) = c e := by
  rcases e with e|((_|i)|j) <;> rfl
theorem lift_atB (c : Edges E → Fin 4) (e) : liftColor c (atB e) = c e := by
  rcases e with e|((_|i)|j) <;> rfl

theorem lift_square (c : Edges E → Fin 4) (d : Cell E) (i j : Option I) :
    liftColor c (row d i j) = Equiv.swap 3 (c (unitEdge d)) (square i j) ∧
    liftColor c (col d i j) = Equiv.swap 3 (c (unitEdge d)) (square i j) := by
  unfold row col
  split
  · rename_i h; cases h; simp [lift_atA,lift_atB,square]
  · exact ⟨rfl,rfl⟩
end TwoStars.Pole
