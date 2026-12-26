/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Transport

@[expose] public section

namespace TwoStars.Pole.Choice
open GalvinMultigraph TwoStars.Switch TwoStars.Switch.Marking TwoStars.Paths
open scoped Classical
noncomputable section
variable {A B E : Type*} [Fintype E] {K : Pole A B E} {o : Order} (s : K.Choice o)

def extend (c : s.G → Color) (e : Edges E) : Color :=
  if h : e = lStar none then 3 else c (s.code_exact h).exists.choose

theorem extend_code (c : s.G → Color) (g : s.G) : s.extend c (s.code g) = c g := by
  have un := s.code_exact (s.code_ne g)
  unfold extend
  rw [dite_eq_right (s.code_ne g)]
  exact congrArg c (un.unique un.exists.choose_spec rfl)

theorem original_list : s.marking.originals.map s.code =
    [lStar (some (s.σ 0)),lStar (some (s.σ 1)),lStar (some (s.σ 2)),
     rStar (some (s.τ 0)),rStar (some (s.τ 1)),rStar (some (s.τ 2))] := by
  cases s with
  | mk x y p t hp ht σ τ paired moved bare lc rc xy =>
    rcases hp with rfl|rfl <;> rfl

def cLeft (d : Edges E → Color) (i : Option I) := d (lStar (i.map s.σ))
def cRight (d : Edges E → Color) (i : Option I) := d (rStar (i.map s.τ))

theorem read_stars (c : s.G → Color) :
    labels c s.marking.originals =
      [(s.cLeft (s.extend c) (some 0)).val,(s.cLeft (s.extend c) (some 1)).val,
       (s.cLeft (s.extend c) (some 2)).val,(s.cRight (s.extend c) (some 0)).val,
       (s.cRight (s.extend c) (some 1)).val,(s.cRight (s.extend c) (some 2)).val] := by
  have h := congrArg (labels (s.extend c)) s.original_list
  simp only [labels,List.map_map,Function.comp_def,s.extend_code] at h
  exact h

set_option maxHeartbeats 1400000 in
theorem star_data (c : s.G → Color) (cy : cyclic (labels c s.marking.originals)) :
    Function.Injective (s.cLeft (s.extend c)) ∧ Function.Injective (s.cRight (s.extend c)) ∧
    ∀ i, s.cLeft (s.extend c) (some i) ≠ s.cRight (s.extend c) (some i) := by
  let f := s.cLeft (s.extend c)
  let g := s.cRight (s.extend c)
  have ff : f none = 3 := by simp [f,cLeft,extend]
  have gg : g none = 3 := by change s.extend c (lStar none) = 3; simp [extend]
  rw [s.read_stars] at cy
  change cyclic [(f (some 0)).val,(f (some 1)).val,(f (some 2)).val,
    (g (some 0)).val,(g (some 1)).val,(g (some 2)).val] at cy
  simp only [cyclic,List.cons.injEq,and_true] at cy
  have four : ∀ i : Option I, i = none ∨ i = some 0 ∨ i = some 1 ∨ i = some 2 := by decide
  have three : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  change Function.Injective f ∧ Function.Injective g ∧ ∀ i, f (some i) ≠ g (some i)
  refine ⟨?_,?_,?_⟩
  · intro i j e
    have eq := congrArg Fin.val e
    rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
      first | rfl | (simp only [ff] at eq <;> omega) | omega
  · intro i j e
    have eq := congrArg Fin.val e
    rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
      first | rfl | (simp only [gg] at eq <;> omega) | omega
  · intro i e
    have eq := congrArg Fin.val e
    rcases three i with rfl|rfl|rfl <;> omega

end
end TwoStars.Pole.Choice
