/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Layout
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
variable {A B E : Type*} {t p : Nat}
variable {m : Marking E t p} {l : E → Option A} {r : E → Option B} {w : E → Nat}

theorem Layout.indexed (d : m.Layout l r w) (v : CutWord t p) (a b : Color)
    (ne : a ≠ b) (seen : m.Display l r v) :
    Indexed l r m.ports w t p v.word a.val b.val := by
  obtain ⟨c,hl,hr,xs,ys,hx,hy,h0,hx',hy'⟩ := seen
  let es := m.old ++ xs ++ ys
  have perm : m.ports.Perm es := ((List.Perm.refl m.old).append hx).append hy
  have lab : labels c es = v.word := by
    unfold labels at *
    simp only [es,List.map_append,h0,hx',hy',CutWord.word]
  obtain ⟨q,s,cv,e1,e2⟩ :=
    partition_ends l r w c a b ne es.zipIdx (d.reorder_ok hx hy)
  rw [List.zipIdx_map_fst] at cv
  obtain ⟨u,pu,hu⟩ := cv
  have cvo : covers m.ports l r c a b q s := ⟨u,perm.trans pu,hu⟩
  obtain ⟨hq,hs⟩ := enumerate_ends d.all cvo
  refine ⟨c,a,b,rfl,rfl,hl,hr,?_,q,s,hq,hs,cvo,?_,?_⟩
  · funext i
    have e := sum_charge w c i es 0 0 (fun z hz => (d.reorder_ok hx hy z hz).1)
    rw [Nat.zero_add] at e
    rw [← lab]
    change mass w m.ports c i = charge t p i 0 0 (labels c es)
    rw [show charge t p i 0 0 (labels c es) = mass w es c i from e]
    exact (perm.map (fun e => if (c e).val = i then w e else 0)).sum_eq
  · rw [← lab,list_ends]; exact e1
  · rw [← lab,list_ends]; exact e2

theorem Layout.readable (d : m.Layout l r w) (ht : t ≤ 3) :
    Readable l r m.ports w t p := by
  rintro ⟨z,i,j⟩ ok h
  simp [valid] at ok
  obtain ⟨⟨⟨⟨len,col⟩,hi⟩,hj⟩,ne⟩ := ok
  obtain ⟨v,rfl⟩ := split_word len
  exact d.indexed v ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ne (congrArg Fin.val e))
    (m.arrange_key d.weights ht v col h)

/-- No switch, path, or indexing hypothesis. The starting coloring supplies
a target in the reduced graph after the two vertices have been removed. -/
theorem Layout.lift [Finite E] (d : m.Layout l r w) (ht : t = 2 ∨ t = 3)
    (hp : p = 0 ∨ p = 1) (c : E → Color) (hl : Full l c) (hr : Full r c)
    (initial : (m.read c).word ∈ targets t p) :
    ∃ v : CutWord t p, v.word ∈ targets t p ∧ Restores t p v.word ∧ m.Display l r v := by
  apply m.display_lift ht hp d.weights (d.readable (by omega))
  refine ⟨_,initial,c,hl,hr,0,1,by decide,?_⟩
  rw [m.read_mass w d.weights c]
  rfl

end TwoStars.Switch.Marking
