/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Separate
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace TwoStars.Palette
open Finset Pole
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]

noncomputable def fiber (a : E → V) (v : V) := univ.filter fun i => a i = v

omit [Fintype V] in
theorem fiber_sum {U : Type*} [Fintype U] (a : U → V) (s : Finset V) :
    ∑ v ∈ s, (fiber a v).card = (hit a s).card := by
  exact sum_card_fiberwise_eq_card_filter _ _ _

theorem slot_size (w : V → ℕ) (v : V) :
    (fiber (fun i : Σ x, Fin (w x) => i.1) v).card = w v := by
  have eq : fiber (fun i : Σ x, Fin (w x) => i.1) v =
      univ.image (fun j : Fin (w v) => Sigma.mk v j) := by
    ext i
    rcases i with ⟨x,j⟩
    simp only [fiber,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro rfl; exact ⟨j,rfl⟩
    · rintro ⟨k,e⟩; exact (congrArg Sigma.fst e).symm
  rw [eq,card_image_of_injective _ (by intro j k h; simpa using h),card_univ,Fintype.card_fin]

theorem orient (a b : E → V) (w : V → ℕ)
    (total : ∑ v, w v = Fintype.card E)
    (cap : ∀ s : Finset V, ∑ v ∈ s, w v ≤ (hit a s ∪ hit b s).card) :
    ∃ g : E → V, (∀ i, g i = a i ∨ g i = b i) ∧ ∀ v, (fiber g v).card = w v := by
  let p : (Σ v, Fin (w v)) → V := fun i => i.1
  let R := fun i e => a e = p i ∨ b e = p i
  have hall : ∀ u : Finset (Σ v, Fin (w v)), u.card ≤ (univ.filter (fun e => ∃ i ∈ u, R i e)).card := by
    intro u
    have sub : u ⊆ hit p (u.image p) := fun i hi => mem_hit.mpr (mem_image_of_mem p hi)
    apply le_trans (card_le_card sub)
    rw [← fiber_sum]
    simp only [p,slot_size]
    apply le_trans (cap _)
    apply card_le_card
    intro e he
    simp only [mem_union,mem_hit,mem_image] at he
    rcases he with ⟨i,hi,h⟩|⟨i,hi,h⟩
    · exact mem_filter.mpr ⟨mem_univ _,i,hi,.inl h.symm⟩
    · exact mem_filter.mpr ⟨mem_univ _,i,hi,.inr h.symm⟩
  obtain ⟨f,inj,ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  have sz : Fintype.card (Σ v, Fin (w v)) = Fintype.card E := by
    simpa [Fintype.card_sigma] using total
  let σ := Equiv.ofBijective _ (show Function.Bijective f from
    ⟨inj,(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq sz)).mp inj⟩)
  refine ⟨p ∘ σ.symm,?_,?_⟩
  · intro e
    obtain ⟨i,rfl⟩ := σ.surjective e
    rw [Function.comp_apply,σ.symm_apply_apply]
    exact (ok i).imp Eq.symm Eq.symm
  · intro v
    have eq : fiber (p ∘ σ.symm) v = (fiber p v).image σ := by
      ext e
      obtain ⟨i,rfl⟩ := σ.surjective e
      simp [fiber,Function.comp_apply]
    rw [eq,card_image_of_injective _ σ.injective]
    exact slot_size w v
end TwoStars.Palette
