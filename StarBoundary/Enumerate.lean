/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Partition

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
variable {A B E : Type*}
variable {l : E → Option A} {r : E → Option B} {c : E → Color} {a b : Color}
variable {ports : List E}

def Complete (l : E → Option A) (r : E → Option B) (es : List E) :=
  es.Nodup ∧ ∀ e, (l e = none ∨ r e = none) → e ∈ es ∧ ¬(l e = none ∧ r e = none)

theorem enumerate_ends {q : List (InPort l r c a b)} {s : List (OutPort l r c a b)}
    (all : Complete l r ports) (cv : covers ports l r c a b q s) : enumAll q ∧ enumAll s := by
  obtain ⟨u,perm,free⟩ := cv
  have nd := (perm.nodup_iff.mp all.1).of_append_left
  have info (x : Chosen c a b) (h : source l r c a b x = none ∨ target l r c a b x = none) :
      ((∃ i ∈ q, i.val = x) ∨ (∃ j ∈ s, j.val = x)) ∧
      ¬(source l r c a b x = none ∧ target l r c a b x = none) := by
    have h1 : l x.val = none ∨ r x.val = none := by
      by_cases e : c x.val = a <;> simp [source,target,e] at h <;> tauto
    obtain ⟨hx,hn⟩ := all.2 _ h1
    constructor
    · have hu : x.val ∉ u := fun m => (not_or.mpr (free _ m)) x.property
      have mem := perm.mem_iff.mp hx
      simpa only [List.mem_append,List.mem_map,hu,or_false,Subtype.val_inj] using mem
    · by_cases e : c x.val = a <;> simp [source,target,e] <;> tauto
  constructor
  · refine ⟨List.Nodup.of_map _ nd.of_append_left,fun i => ?_⟩
    obtain ⟨(⟨j,hj,e⟩|⟨j,hj,e⟩),no⟩ := info i.val (.inl i.property)
    · exact (Subtype.ext e : j = i) ▸ hj
    · exact (no ⟨i.property,e ▸ j.property⟩).elim
  · refine ⟨List.Nodup.of_map _ nd.of_append_right,fun i => ?_⟩
    obtain ⟨(⟨j,hj,e⟩|⟨j,hj,e⟩),no⟩ := info i.val (.inr i.property)
    · exact (no ⟨e ▸ j.property,i.property⟩).elim
    · exact (Subtype.ext e : j = i) ▸ hj

end TwoStars.Switch.Marking
