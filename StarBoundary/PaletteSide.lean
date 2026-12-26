/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.SlotCut

@[expose] public section

namespace TwoStars.Palette
open Finset Pole
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (a b : E → V)

def Profile (W : Finset V) : Prop :=
  ∀ v, (incident a b univ v).card = if v ∈ W then 2 else 4

omit [Fintype V] in
theorem degrees {W} (h : Profile a b W) (n : ∀ e, a e ≠ b e) (s : Finset V) :
    (hit a s).card + (hit b s).card + 2 * (s ∩ W).card = 4 * s.card := by
  have eq (v : V) : (fiber a v).card + (fiber b v).card + (if v ∈ W then 2 else 0) = 4 := by
    rw [← mass a b n,h]; split <;> rfl
  have t := Finset.sum_congr (show s = s from rfl) (fun i _ => eq i)
  rw [sum_add_distrib,sum_add_distrib,fiber_sum,fiber_sum,← sum_filter] at t
  have e : s.filter (· ∈ W) = s ∩ W := by ext; simp
  simpa [e,mul_comm] using t

omit [Fintype V] in
theorem choose_four {W : Finset V} (size : W.card = 6) (L : Finset V)
    (par : (L ∩ W).card % 2 = 0) :
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ (x ∈ L ↔ y ∈ L) ∧
      ((W.erase x).erase y ⊆ L ∨ ∀ v ∈ (W.erase x).erase y, v ∉ L) := by
  have s : (L ∩ W).card + (W \ L).card = 6 := by
    rw [inter_comm,add_comm,card_sdiff_add_card_inter,size]
  by_cases z : (L ∩ W).card = 2
  · obtain ⟨x,y,n,e⟩ := card_eq_two.mp z
    obtain ⟨l,w⟩ := mem_inter.mp (show x ∈ L ∩ W by rw [e]; simp)
    obtain ⟨r,t⟩ := mem_inter.mp (show y ∈ L ∩ W by rw [e]; simp)
    refine ⟨x,w,y,t,n,iff_of_true l r,.inr ?_⟩
    intro v hv m
    simp only [mem_erase] at hv
    have h := mem_inter.mpr ⟨m,hv.2.2⟩
    simp [e,hv.1,hv.2.1] at h
  by_cases z' : (W \ L).card = 2
  · obtain ⟨x,y,n,e⟩ := card_eq_two.mp z'
    obtain ⟨w,l⟩ := mem_sdiff.mp (show x ∈ W \ L by rw [e]; simp)
    obtain ⟨t,r⟩ := mem_sdiff.mp (show y ∈ W \ L by rw [e]; simp)
    refine ⟨x,w,y,t,n,iff_of_false l r,.inl ?_⟩
    intro v hv
    by_contra m
    simp only [mem_erase] at hv
    have h := mem_sdiff.mpr ⟨hv.2.2,m⟩
    simp [e,hv.1,hv.2.1] at h
  obtain ⟨x,w,y,t,n⟩ := one_lt_card.mp (show 1 < W.card by omega)
  rcases (show (L ∩ W).card = 0 ∨ (W \ L).card = 0 by omega) with e|e
  · have no (v) (h : v ∈ W) : v ∉ L := fun l =>
      notMem_empty v (card_eq_zero.mp e ▸ (show v ∈ L ∩ W from mem_inter.mpr ⟨l,h⟩))
    exact ⟨x,w,y,t,n,iff_of_false (no _ w) (no _ t),.inr
      fun v hv => no _ (mem_of_mem_erase (mem_of_mem_erase hv))⟩
  · have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp e)
    exact ⟨x,w,y,t,n,iff_of_true (sub w) (sub t),.inl
      fun _ hv => sub (mem_of_mem_erase (mem_of_mem_erase hv))⟩

theorem side_even {W} (h : Profile a b W) (size : W.card = 6) (L : Finset V)
    (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L) (odd : Fintype.card V % 2 = 1) :
    (L ∩ W).card % 2 = 0 := by
  have n (e) : a e ≠ b e := fun eq => r e (eq ▸ l e)
  have u := degrees a b h n univ
  have v := degrees a b h n L
  simp [hit,size] at u
  simp [hit,l,r] at v
  omega
end TwoStars.Palette
