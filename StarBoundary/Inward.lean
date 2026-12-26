/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Sides

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph Finset
variable {A B E : Type*} (K : Pole A B E)

theorem square_total (f : Option I → Fin 4) (hf : Function.Injective f) :
    ∑ i, (f i).val = ∑ t : Fin 4, t.val := by
  have eq : Fintype.card (Option I) = Fintype.card (Fin 4) := by simp [I]
  have s := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq eq)).mp hf
  exact Fintype.sum_equiv (Equiv.ofBijective f ⟨hf,s⟩) _ _ fun _ => rfl

/-- Summing once by rows and once by columns forces the two exposed colors to agree. -/
theorem transit {g : Edges (Interior E) → Fin 4} (h : Proper K.expand.a K.expand.b g) (d : Cell E) :
    g (atA (unitEdge d)) = g (atB (unitEdge d)) := by
  let c : Edges E → Fin 4 := fun _ => 3
  have r (i : Option I) : Function.Injective (fun j => g (row d i j)) := by
    intro j l eq
    have same : row d i j = row d i l := Classical.byContradiction fun n =>
      h _ _ n (.inl ((K.row_spec d i j).trans (K.row_spec d i l).symm)) eq
    have e := congrArg (liftColor c) same
    rw [(lift_square ..).1,(lift_square ..).1] at e
    exact (square_unique i j l).1 ((Equiv.swap 3 (c (unitEdge d))).injective e)
  have s (j : Option I) : Function.Injective (fun i => g (col d i j)) := by
    intro i k eq
    have same : col d i j = col d k j := Classical.byContradiction fun n =>
      h _ _ n (.inr ((K.col_spec d i j).trans (K.col_spec d k j).symm)) eq
    have e := congrArg (liftColor c) same
    rw [(lift_square ..).2,(lift_square ..).2] at e
    exact (square_unique j i k).2 ((Equiv.swap 3 (c (unitEdge d))).injective e)
  have eq : (∑ i, ∑ j, (g (row d i j)).val) = ∑ i, ∑ j, (g (col d i j)).val := by
    conv => rhs; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (square_total _ (r i)).trans (square_total _ (s i)).symm
  simp only [Fintype.sum_option,row,col,Prod.mk.injEq,reduceCtorEq,and_false,false_and,
    true_and,dite_true,dite_false] at eq
  exact Fin.ext (by omega)

theorem pull_proper {g : Edges (Interior E) → Fin 4} (h : Proper K.expand.a K.expand.b g) :
    Proper K.a K.b (fun e => g (atA e)) := by
  classical
  have same (e : Edges E) : g (atA e) = g (atB e) := by
    rcases e with e|((_|i)|j)
    · exact K.transit h (.inl e)
    · rfl
    · exact K.transit h (.inr (.inl i))
    · exact K.transit h (.inr (.inr j))
  intro e f n meet eq
  let c : Edges E → Fin 4 := fun i => if i = e then 0 else 1
  have diff : c e ≠ c f := by simp [c,Ne.symm n]
  rcases meet with m|m
  · refine h _ _ ?_ (.inl ?_) eq
    · intro z; apply diff; rw [← lift_atA c e,z,lift_atA]
    · rw [K.atA_spec,K.atA_spec,m]
  · change g (atA e) = g (atA f) at eq
    rw [same e,same f] at eq
    refine h _ _ ?_ (.inr ?_) eq
    · intro z; apply diff; rw [← lift_atB c e,z,lift_atB]
    · rw [K.atB_spec,K.atB_spec,m]

end TwoStars.Pole
