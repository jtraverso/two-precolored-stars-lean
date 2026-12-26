/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Rep

@[expose] public section

namespace TwoStars.Pole.Seam
open Finset
open scoped Classical
variable {A B E : Type*} {K : Pole A B E} {s : Finset A} {t : Finset B} (d : K.Seam s t)

theorem connected [Fintype A] [Fintype B] (hc : K.Connected) : d.wire.minor.Connected := by
  intro S T same x y
  let l (e : Edges E) := ∃ i ∈ S, K.a e = some i.val
  let r (e : Edges E) := ∃ j ∈ T, K.b e = some j.val
  have eq (e) (h : K.a e ∉ inside s) (ha : K.a e ≠ none) (hb : K.b (d.flip e) ≠ none) :
      l e ↔ r (d.flip e) := by
    let z : d.wire.Ext := ⟨e,h,ha,hb⟩
    have a : some (d.wire.minor.left z).val = K.a e := (d.wire.ends (.inl z)).1
    have b : some (d.wire.minor.right z).val = K.b (d.flip e) := (d.wire.ends (.inl z)).2
    constructor
    · rintro ⟨i,hi,he⟩
      have u : d.wire.minor.left z = i := Subtype.ext (Option.some.inj (a.trans he))
      exact ⟨_,(same z).mp (u.symm ▸ hi),b.symm⟩
    · rintro ⟨j,hj,he⟩
      have u : d.wire.minor.right z = j := Subtype.ext (Option.some.inj (b.trans he))
      exact ⟨_,(same z).mpr (u.symm ▸ hj),a.symm⟩
  let p := if K.a d.v = none then r d.u else l d.v
  let L := univ.filter fun i => if i ∈ s then p else ∃ z ∈ S, i = z.val
  let R := univ.filter fun j => if j ∈ t then p else ∃ z ∈ T, j = z.val
  have extend (i : E) : K.left i ∈ L ↔ K.right i ∈ R := by
    simp only [L,R,mem_filter,mem_univ,true_and]
    let e : Edges E := .inl i
    have a : K.a e ≠ none := by simp [e,Pole.a]
    have b : K.b e ≠ none := by simp [e,Pole.b]
    have u : K.a e ∈ inside s ↔ K.left i ∈ s := is_in
    have v : K.b e ∈ inside t ↔ K.right i ∈ t := is_in
    by_cases X : K.left i ∈ s <;> by_cases Y : K.right i ∈ t
    · simp [X,Y]
    · have f := (d.forward e).mp ⟨u.mpr X,mt v.mp Y⟩
      have z : p ↔ r d.u := by
        unfold p
        split
        · rfl
        · rename_i h
          simpa only [d.swap_v] using eq d.v d.dst.2 h (by rw [d.swap_v,← f]; exact b)
      rw [← f] at z
      simpa [X,Y,r,e,Pole.b] using z
    · have f := (d.reverse e).mp ⟨v.mpr Y,mt u.mp X⟩
      have z : l e ↔ p := by simp [p,← f,a]
      simpa [X,Y,l,e,Pole.a] using z
    · have n : e ≠ d.u := fun h => X (u.mp (h.symm ▸ d.src.1))
      have m : e ≠ d.v := fun h => Y (v.mp (h.symm ▸ d.dst.1))
      have stay : d.flip e = e := Equiv.swap_apply_of_ne_of_ne n m
      have z := eq e (mt u.mp X) a (by rw [stay]; exact b)
      rw [stay] at z
      simpa [X,Y,l,r,e,Pole.a,Pole.b] using z
  simpa [L,R,x.property,y.property,← Subtype.ext_iff] using hc L R extend x.val y.val
end TwoStars.Pole.Seam
