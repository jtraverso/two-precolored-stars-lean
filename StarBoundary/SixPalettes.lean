/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.PaletteBuild
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace TwoStars.Palette
open Finset GalvinMultigraph
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (a b : E → V)

omit [Fintype V] in
theorem pal_size (L : Finset V) (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L)
    {c : E → Paint} (ok : Proper a b c) (v : V) :
    (pal a b c v).card = (incident a b univ v).card := by
  apply card_image_iff.mpr
  intro i hi j hj eq
  by_contra n
  apply ok _ _ n _ eq
  rcases (mem_filter.mp hi).2 with e|e <;> rcases (mem_filter.mp hj).2 with f|f
  · exact .inl (e.trans f.symm)
  · exact (r j ((e.trans f.symm) ▸ l i)).elim
  · exact (r i ((f.trans e.symm) ▸ l j)).elim
  · exact .inr (e.trans f.symm)

omit [Fintype V] in
theorem all_pairs (W : Finset V) (h : Profile a b W) (sz : W.card = 6)
    (L : Finset V) (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L)
    {c : E → Paint} (ok : Proper a b c) (diff : Set.InjOn (pal a b c) W) :
    W.image (pal a b c) = powersetCard 2 (univ : Finset Paint) := by
  apply eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [pal_size a b L l r ok,h,ite_eq_left hv]⟩
  · rw [card_image_of_injOn diff,sz]
    decide +kernel

theorem odd_necessary (W : Finset V) (h : Profile a b W) (sz : W.card = 6)
    (L : Finset V) (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L)
    {c : E → Paint} (ok : Proper a b c) (diff : Set.InjOn (pal a b c) W) :
    Fintype.card V % 2 = 1 := by
  let t : Paint := .inl 0
  let F := pal a b c
  have pairs := all_pairs a b W h sz L l r ok diff
  have three : (W.filter fun v => t ∈ F v).card = 3 := by
    have eq : (W.filter fun v => t ∈ F v).image F = (W.image F).filter (fun p => t ∈ p) := by
      ext p
      simp only [mem_image,mem_filter]
      exact ⟨fun ⟨v,⟨m,e⟩,g⟩ => ⟨⟨v,m,g⟩,g ▸ e⟩,fun ⟨⟨v,m,g⟩,e⟩ => ⟨v,⟨m,g.symm ▸ e⟩,g⟩⟩
    rw [← card_image_of_injOn (f := F) (diff.mono (filter_subset _ _)),eq]
    unfold F
    rw [pairs]
    unfold t
    decide +kernel
  have all (v) (hv : v ∉ W) : t ∈ F v := by
    have e : F v = univ := eq_univ_of_card _ (by
      unfold F
      rw [pal_size a b L l r ok,h,ite_eq_right hv]; simp [Paint,Bit])
    rw [e]; exact mem_univ _
  let S := univ.filter fun i => c i = t
  have eq : S.image a ∪ S.image b = (W.filter fun v => t ∈ F v) ∪ Wᶜ := by
    ext v
    have e : v ∈ S.image a ∪ S.image b ↔ t ∈ F v := by
      simp only [S,F,pal,incident,mem_union,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro (⟨i,m,e⟩|⟨i,m,e⟩)
        · exact ⟨i,.inl e,m⟩
        · exact ⟨i,.inr e,m⟩
      · rintro ⟨i,u,m⟩
        exact u.imp (fun z => ⟨i,m,z⟩) (fun z => ⟨i,m,z⟩)
    rw [e,mem_union,mem_filter,mem_compl]
    by_cases hv : v ∈ W
    · simp [hv]
    simp [hv,all _ hv]
  have dis : Disjoint (S.image a) (S.image b) := by
    apply disjoint_left.mpr
    intro v u w
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    obtain ⟨j,_,e⟩ := mem_image.mp w
    exact r j (e.symm ▸ l i)
  have da : Set.InjOn a S := fun i hi j hj e => Classical.byContradiction fun n =>
    ok i j n (.inl e) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have db : Set.InjOn b S := fun i hi j hj e => Classical.byContradiction fun n =>
    ok i j n (.inr e) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have u := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_image_of_injOn da,card_image_of_injOn db,
    card_union_of_disjoint (disjoint_left.mpr fun i hi hj => mem_compl.mp hj (mem_filter.mp hi).1),three] at u
  have d := card_compl_add_card W
  omega

/-- Theorem 7.1. Colors are the two disjoint copies of Fin 2. -/
theorem six_palettes (W : Finset V) (h : Profile a b W) (sz : W.card = 6)
    (conn : Linked a b) (L : Finset V) (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L) :
    (∃ c : E → Paint, Proper a b c ∧ Set.InjOn (pal a b c) W) ↔ Fintype.card V % 2 = 1 :=
  ⟨fun ⟨_,ok,d⟩ => odd_necessary a b W h sz L l r ok d,construct a b W h sz conn L l r⟩
end TwoStars.Palette
