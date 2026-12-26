/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.PairEnds

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
open scoped Classical
variable {E A B : Type*} {t p : Nat}
variable (m : Marking E t p)

/-- Each paired left edge borrows the right endpoint of its partner.
The partner identifier has no incidence during the reduction. -/
structure Pairing (f : E → E) : Prop where
  inv : Function.Involutive f
  pair : (m.left.drop p).map f = m.right
  fixed : ∀ e, e ∉ m.left.drop p → e ∉ m.right → f e = e

def smallOriginals := m.left.take p ++ m.old

variable {m} {l : E → Option A} {r : E → Option B} {w : E → Nat} {f : E → E}

theorem Layout.pairing (d : m.Layout l r w) : ∃ f, m.Pairing f := by
  have nd := d.all.1
  unfold ports at nd
  rw [List.append_assoc] at nd
  have sub := nd.of_append_right
  rw [← List.take_append_drop p m.left,List.append_assoc] at sub
  obtain ⟨g,hg,eq,ext⟩ := link (m.left.drop p) m.right
    (by simp [m.hl,m.hr]) sub.of_append_right
  exact ⟨g,hg,eq,ext⟩

theorem word_mem (xs : List E) (c : E → Color) : labels c xs ∈ words xs.length := by
  induction xs with
  | nil => simp [labels,words]
  | cons e l ih =>
    rw [List.length_cons,words,List.mem_flatMap]
    exact ⟨(c e).val,by simp; omega,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem Layout.open_edges (d : m.Layout l r w) (q : m.Pairing f)
    (c : E → Color) (hl : Full l c) (hr : Full (r ∘ f) c) :
    ∃ b : E → Color, Full l b ∧ Full r b ∧
      labels b m.smallOriginals = labels c m.smallOriginals ∧
      labels b (m.left.drop p) = labels b m.right := by
  let b : E → Color := fun e => if e ∈ m.right then c (f e) else c e
  have dis := (List.nodup_append.mp d.all.1).2.2
  have stay (e) (he : e ∈ m.old ++ m.left) : b e = c e := by
    have hn : e ∉ m.right := fun hm => dis e he e hm rfl
    simp [b,hn]
  refine ⟨b,full_agree hl ?_,full_agree (transport q.inv hr) ?_,?_,?_⟩
  · intro e he
    have hn : e ∉ m.right := fun h => he (d.right e h).2.2
    simp [b,hn]
  · intro e he
    by_cases hm : e ∈ m.right
    · simp [b,hm]
    have hn : e ∉ m.left.drop p := fun h =>
      he (d.left e (List.mem_of_mem_drop h)).2.1
    simp [b,hm,q.fixed e hn hm]
  · apply List.map_congr_left
    intro e he
    apply congrArg Fin.val
    apply stay
    rcases List.mem_append.mp he with h|h
    · exact List.mem_append.mpr (.inr (List.mem_of_mem_take h))
    · exact List.mem_append.mpr (.inl h)
  · unfold labels
    rw [← q.pair,List.map_map]
    apply List.map_congr_left
    intro e he
    have mem : f e ∈ m.right := by rw [← q.pair]; exact List.mem_map_of_mem he
    have eq := stay e (List.mem_append.mpr (.inr (List.mem_of_mem_drop he)))
    change (b e).val = (b (f e)).val
    rw [eq,show b (f e) = c (f (f e)) by simp [b,mem],q.inv e]

end TwoStars.Switch.Marking
