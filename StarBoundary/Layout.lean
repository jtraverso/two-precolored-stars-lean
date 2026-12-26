/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Enumerate

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
variable {A B E : Type*} {t p : Nat}
variable (m : Marking E t p) (l : E → Option A) (r : E → Option B) (w : E → Nat)

structure Layout : Prop where
  all : Complete l r m.ports
  old : ∀ z ∈ m.old.zipIdx, aligned l r w t p z
  left : ∀ e ∈ m.left, w e = 64 ∧ r e = none ∧ l e ≠ none
  right : ∀ e ∈ m.right, w e = 256 ∧ r e ≠ none ∧ l e = none

variable {m l r w}
theorem Layout.reorder_ok (d : m.Layout l r w) {xs ys : List E}
    (hx : m.left.Perm xs) (hy : m.right.Perm ys) :
    ∀ z ∈ (m.old ++ xs ++ ys).zipIdx, aligned l r w t p z := by
  rw [List.zipIdx_append,List.zipIdx_append,List.length_append,m.ho,← hx.length_eq]
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · rcases List.mem_append.mp h with h|h
    · exact d.old _ h
    · obtain ⟨hw,hr,hl⟩ := d.left _ (hx.mem_iff.mpr (List.fst_mem_of_mem_zipIdx h))
      have lo := List.le_snd_of_mem_zipIdx h
      have hi := List.snd_lt_of_mem_zipIdx h
      have hlen := hx.length_eq.symm.trans m.hl
      have a : ¬z.2 < 6-p := by omega
      have b : z.2 < 6-p+t := by omega
      simp [aligned,weight,onLeft,a,b,hw,hr,hl,show 6-p ≤ z.2 by omega]
  · obtain ⟨hw,hr,hl⟩ := d.right _ (hy.mem_iff.mpr (List.fst_mem_of_mem_zipIdx h))
    have lo := List.le_snd_of_mem_zipIdx h
    have len := m.hl
    have a : ¬z.2 < 6-p := by omega
    have b : ¬z.2 < 6-p+t := by omega
    have e : ¬z.2 < 3-p := by omega
    simp [aligned,weight,onLeft,a,b,e,hw,hr,hl]

theorem Layout.weights (d : m.Layout l r w) : m.Weights w :=
  fun z hz => (d.reorder_ok (.refl _) (.refl _) z hz).1

theorem list_ends (c : E → Color) (a b : Color) (side : Bool) (es : List E) :
    ends t p (labels c es) a.val b.val side =
      es.zipIdx.filterMap (item c a b t p side) := by
  rw [labels,ends,List.zipIdx_map,List.filterMap_map]
  rfl

end TwoStars.Switch.Marking
