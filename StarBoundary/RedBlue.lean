/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.PaletteSide

@[expose] public section

namespace TwoStars.Palette
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (a b : E → V)

theorem split_degree {W} (h : Profile a b W) (conn : Linked a b)
    (L : Finset V) (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (n : x ≠ y) (same : x ∈ L ↔ y ∈ L) :
    ∃ S : Finset E, ∀ v,
      (incident a b S v).card = (if v = x then 2 else if v = y then 0 else if v ∈ W then 1 else 2) ∧
      (incident a b Sᶜ v).card = (if v = x then 0 else if v = y then 2 else if v ∈ W then 1 else 2) := by
  have ne (e) : a e ≠ b e := fun eq => r e (eq ▸ l e)
  let w := fun v => if v = x then (if x ∈ L then 2 else 0) else
    if v = y then (if y ∈ L then 0 else 2) else if v ∈ W then 1 else 2
  have get : ∃ g : E → V, (∀ i, g i = a i ∨ g i = b i) ∧ ∀ v, (fiber g v).card = w v := by
    by_cases sx : x ∈ L
    · apply split_slots a b ne conn w x y
      intro v
      rw [h]
      by_cases p : v = x
      · subst v; simp [w,hx,n,sx]
      by_cases q : v = y
      · subst v; simp [w,hy,n.symm,same.mp sx]
      simp [w,p,q]
    · apply split_slots a b ne conn w y x
      intro v
      rw [h]
      by_cases p : v = x
      · subst v; simp [w,hx,n,sx]
      by_cases q : v = y
      · subst v; simp [w,hy,n.symm,mt same.mpr sx]
      simp [w,p,q]
  obtain ⟨g,ends,card⟩ := get
  let S := univ.filter fun i => g i = a i
  refine ⟨S,fun v => ?_⟩
  have sum : (incident a b S v).card + (incident a b Sᶜ v).card = (incident a b univ v).card := by
    have eq : incident a b S v ∪ incident a b Sᶜ v = incident a b univ v := by
      ext i; simp [incident]; tauto
    rw [← eq,card_union_of_disjoint]
    exact disjoint_left.mpr fun i hi hj => (mem_compl.mp (mem_filter.mp hj).1) (mem_filter.mp hi).1
  rw [h] at sum
  have eq : (if v ∈ L then (incident a b S v).card else (incident a b Sᶜ v).card) = w v := by
    rw [← card v]
    split
    · rename_i hv
      congr 1
      ext i
      have f : b i ≠ v := fun e => r i (e.symm ▸ hv)
      simp [incident,S,f,fiber]
      exact ⟨fun ⟨e,u⟩ => e.trans u,fun e => by
        have z := (ends i).resolve_right (fun u => f (u.symm.trans e))
        exact ⟨z,z.symm.trans e⟩⟩
    · rename_i hv
      congr 1
      ext i
      have f : a i ≠ v := fun e => hv (e ▸ l i)
      simp [incident,S,f,fiber]
      exact ⟨fun ⟨e,u⟩ => ((ends i).resolve_left e).trans u,fun e =>
        ⟨fun u => f (u.symm.trans e),((ends i).resolve_left (fun u => f (u.symm.trans e))).symm.trans e⟩⟩
  by_cases p : v = x
  · subst v; simp [w,hx] at eq sum ⊢; split at eq <;> simp_all
  by_cases q : v = y
  · subst v; simp [w,hy,n.symm] at eq sum ⊢; split at eq <;> simp_all
  by_cases t : v ∈ W <;> simp [w,p,q,t] at eq sum ⊢ <;> split at eq <;> omega

end TwoStars.Palette
