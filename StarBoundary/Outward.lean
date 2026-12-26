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

theorem expand_proper {c : Edges E → Fin 4} (h : Proper K.a K.b c) :
    Proper K.expand.a K.expand.b (liftColor c) := by
  intro e f ne meet eq
  apply ne
  rcases meet with m|m
  · rcases row_cover e with ⟨i,rfl⟩|⟨d,i,j,rfl⟩ <;>
      rcases row_cover f with ⟨k,rfl⟩|⟨u,k,l,rfl⟩
    · rw [K.atA_spec,K.atA_spec] at m
      rw [lift_atA,lift_atA] at eq
      have same : K.a i = K.a k := by
        cases hi : K.a i <;> cases hk : K.a k <;> simp [hi,hk] at m ⊢; assumption
      exact congrArg atA (Classical.byContradiction fun n => h _ _ n (.inl same) eq)
    · rw [K.atA_spec,K.row_spec] at m
      cases hi : K.a i <;> simp [hi] at m
    · rw [K.row_spec,K.atA_spec] at m
      cases hk : K.a k <;> simp [hk] at m
    · rw [K.row_spec,K.row_spec] at m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Option.some.inj m))
      rw [(lift_square c d i j).1,(lift_square c d i l).1] at eq
      have z := (square_unique i j l).1 ((Equiv.swap 3 (c (unitEdge d))).injective eq)
      rw [z]
  · rcases col_cover e with ⟨i,rfl⟩|⟨d,i,j,rfl⟩ <;>
      rcases col_cover f with ⟨k,rfl⟩|⟨u,k,l,rfl⟩
    · rw [K.atB_spec,K.atB_spec] at m
      rw [lift_atB,lift_atB] at eq
      have same : K.b i = K.b k := by
        cases hi : K.b i <;> cases hk : K.b k <;> simp [hi,hk] at m ⊢; assumption
      exact congrArg atB (Classical.byContradiction fun n => h _ _ n (.inr same) eq)
    · rw [K.atB_spec,K.col_spec] at m
      cases hi : K.b i <;> simp [hi] at m
    · rw [K.col_spec,K.atB_spec] at m
      cases hk : K.b k <;> simp [hk] at m
    · rw [K.col_spec,K.col_spec] at m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Option.some.inj m))
      rw [(lift_square c d j i).2,(lift_square c d l i).2] at eq
      have z := (square_unique i j l).2 ((Equiv.swap 3 (c (unitEdge d))).injective eq)
      rw [z]

theorem four_colors {F X : Type*} (a : F → X) (c : F → Fin 4)
    (inj : ∀ i j, i ≠ j → a i = a j → c i ≠ c j)
    (onto : ∀ x t, ∃ e, a e = x ∧ c e = t) : Four a := by
  intro x
  let f : {e // a e = x} → Fin 4 := fun e => c e.val
  have hf : Function.Bijective f := by
    constructor
    · intro i j eq
      exact Subtype.ext (Classical.byContradiction fun n => inj _ _ n (i.property.trans j.property.symm) eq)
    · intro t
      obtain ⟨e,h,g⟩ := onto x t
      exact ⟨⟨e,h⟩,g⟩
  simpa using Nat.card_congr (Equiv.ofBijective f hf)

theorem old_colors {F X : Type*} [Fintype F] (a : F → X) (c : F → Fin 4) (h : Four a)
    (inj : ∀ i j, i ≠ j → a i = a j → c i ≠ c j) (x : X) (t : Fin 4) :
    ∃ e, a e = x ∧ c e = t := by
  classical
  have size := colored_shore a c h inj {x} t
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < ((hit a {x}).filter (fun i => c i = t)).card by rw [size]; simp)
  simpa [mem_hit] using (show ∃ i, i ∈ (hit a {x}).filter (fun i => c i = t) from ⟨e,he⟩)

theorem expand_four [Fintype A] [Fintype B] [Fintype E] (ha : Four K.a) (hb : Four K.b) :
    Four K.expand.a ∧ Four K.expand.b := by
  obtain ⟨c,_,h⟩ := galvin_of_degree_bound K.a K.b 4
    (fun x => (ha x).le) (fun y => (hb y).le) (fun _ => (univ : Finset (Fin 4))) (by simp)
  have ok := K.expand_proper h
  have latin : ∀ i : Option I, ∀ t : Fin 4, (∃ j, square i j = t) ∧ (∃ j, square j i = t) := by decide
  constructor
  · apply four_colors _ (liftColor c) (fun _ _ n m => ok _ _ n (.inl m))
    intro x t
    by_cases old : ∃ y, x = Option.map Sum.inl y
    · obtain ⟨y,rfl⟩ := old
      obtain ⟨e,hx,ht⟩ := old_colors _ c ha (fun _ _ n m => h _ _ n (.inl m)) y t
      exact ⟨atA e,by rw [K.atA_spec,hx],by rw [lift_atA,ht]⟩
    rcases x with _|(y|⟨d,i⟩)
    · exact (old ⟨none,rfl⟩).elim
    · exact (old ⟨some y,rfl⟩).elim
    let σ := Equiv.swap 3 (c (unitEdge d))
    obtain ⟨j,hj⟩ := (latin i (σ.symm t)).1
    refine ⟨row d i j,K.row_spec ..,?_⟩
    rw [(lift_square ..).1,hj]
    exact σ.apply_symm_apply _
  · apply four_colors _ (liftColor c) (fun _ _ n m => ok _ _ n (.inr m))
    intro x t
    by_cases old : ∃ y, x = Option.map Sum.inl y
    · obtain ⟨y,rfl⟩ := old
      obtain ⟨e,hx,ht⟩ := old_colors _ c hb (fun _ _ n m => h _ _ n (.inr m)) y t
      exact ⟨atB e,by rw [K.atB_spec,hx],by rw [lift_atB,ht]⟩
    rcases x with _|(y|⟨d,i⟩)
    · exact (old ⟨none,rfl⟩).elim
    · exact (old ⟨some y,rfl⟩).elim
    let σ := Equiv.swap 3 (c (unitEdge d))
    obtain ⟨j,hj⟩ := (latin i (σ.symm t)).2
    refine ⟨col d j i,K.col_spec ..,?_⟩
    rw [(lift_square ..).2,hj]
    exact σ.apply_symm_apply _
end TwoStars.Pole
