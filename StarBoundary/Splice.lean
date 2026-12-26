/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Twin
public import StarBoundary.Rep

@[expose] public section

namespace TwoStars.Pole.Seam
open GalvinMultigraph TwoStars.Paths Finset
open scoped Classical
noncomputable section
variable {A B E : Type*} {K : Pole A B E} {s : Finset A} {t : Finset B} (d : K.Seam s t)

open TwoStars.Pole.Wire

theorem transmit {c : Edges E → Color} (hc : Proper K.a K.b c)
    (same : c d.u = c d.v) (p : Order)
    {g : Edges d.wire.Ext → Color} (hg : Proper d.wire.minor.a d.wire.minor.b g)
    (avoid : ∀ i, g (lStar (some i)) ≠ g (rStar (some (act p i)))) :
    ∃ z : Edges E → Color, Proper K.a K.b z ∧
      ∀ i, z (lStar (some i)) ≠ z (rStar (some (act p i))) := by
  let σ := Equiv.swap (c d.u) (g (d.wire.index d.v))
  let z := fun e => if K.a e ∈ inside s then σ (c e) else g (d.wire.index e)
  have right (e) : z e = if K.b e ∈ inside t then σ (c e) else g (d.wire.index (d.flip e)) := by
    by_cases u : e = d.u
    · subst e; simp [z,d.src.1,d.src.2,σ]
    by_cases v : e = d.v
    · subst e; simp [z,d.dst.1,d.dst.2,σ,same]
    have eq : d.flip e = e := Equiv.swap_apply_of_ne_of_ne u v
    have h := d.side e
    rw [eq] at h
    simp only [z,h,eq]
  refine ⟨z,?_,?_⟩
  · intro i j ne adj eq
    apply ne
    rcases adj with h|h
    · unfold z at eq
      rw [h] at eq
      split at eq
      · exact Classical.byContradiction fun no => hc _ _ no (.inl h) (σ.injective eq)
      · rename_i n
        have m : K.a i ∉ inside s := by rw [h]; exact n
        have x := val_eq.mp ((d.wire.index_left i m).trans (h.trans (d.wire.index_left j n).symm))
        have y : d.wire.index i = d.wire.index j := Classical.byContradiction fun no => hg _ _ no (.inl x) eq
        exact (d.wire.inverse _ m).symm.trans ((congrArg d.wire.rep y).trans (d.wire.inverse _ n))
    · rw [right,right,h] at eq
      split at eq
      · exact Classical.byContradiction fun no => hc _ _ no (.inr h) (σ.injective eq)
      · rename_i n
        have m : K.b i ∉ inside t := by rw [h]; exact n
        have x := val_eq.mp ((d.wire.index_right i m).trans (h.trans (d.wire.index_right j n).symm))
        have y : d.wire.index (d.flip i) = d.wire.index (d.flip j) :=
          Classical.byContradiction fun no => hg _ _ no (.inr x) eq
        have out (e) (w : K.b e ∉ inside t) : K.a (d.flip e) ∉ inside s :=
          mt (d.side _).mp (by rw [d.twist]; exact w)
        exact d.flip.injective ((d.wire.inverse _ (out i m)).symm.trans
          ((congrArg d.wire.rep y).trans (d.wire.inverse _ (out j n))))
  · intro i
    have L : z (lStar (some i)) = g (lStar (some i)) := by
      rw [right,ite_eq_right (show K.b (lStar (some i)) ∉ inside t from not_in _)]
      apply congrArg g
      apply d.wire.rep_inj
      exact d.wire.inverse (d.flip (lStar (some i))) (mt (d.side _).mp (by rw [d.twist]; exact not_in _))
    have R (j) : z (rStar (some j)) = g (rStar (some j)) := by
      unfold z
      rw [ite_eq_right (show K.a (rStar (some j)) ∉ inside s from not_in _)]
      exact congrArg g (d.wire.rep_inj (d.wire.inverse (rStar (some j)) (not_in _)))
    rw [L,R]; exact avoid i

end
end TwoStars.Pole.Seam
