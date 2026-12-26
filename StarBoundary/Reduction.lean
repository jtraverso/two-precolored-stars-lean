/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Virtual

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
variable {E A B : Type*} {t p : Nat}
variable {m : Marking E t p} {l : E → Option A} {r : E → Option B} {w : E → Nat} {f : E → E}

theorem initial_word (hp : p ≤ t) (b : E → Color)
    (cy : cyclic (labels b m.smallOriginals))
    (same : labels b (m.left.drop p) = labels b m.right) :
    (m.read b).word ∈ targets t p := by
  let z := labels b m.smallOriginals
  have sum : z = labels b (m.left.take p) ++ labels b m.old := List.map_append
  have len : (labels b (m.left.take p)).length = p := by simp [labels,m.hl,hp]
  have a : z.take p = labels b (m.left.take p) := by
    rw [sum]; simpa only [len] using List.take_left (l₁ := labels b (m.left.take p)) (l₂ := labels b m.old)
  have u : z.drop p = labels b m.old := by
    rw [sum]; simpa only [len] using List.drop_left (l₁ := labels b (m.left.take p)) (l₂ := labels b m.old)
  have split : labels b m.left = labels b (m.left.take p) ++ labels b m.right := by
    rw [← same]; simp only [labels,← List.map_append,List.take_append_drop]
  apply List.mem_flatMap.mpr
  refine ⟨z,by simpa [cyclic,z] using cy,List.mem_map.mpr ⟨labels b m.right,?_,?_⟩⟩
  · simpa only [m.hr] using word_mem m.right b
  · change z.drop p ++ z.take p ++ labels b m.right ++ labels b m.right =
      labels b m.old ++ labels b m.left ++ labels b m.right
    rw [a,u,split]; simp only [List.append_assoc]

/-- A coloring after virtual closure suffices. The two new vertices
and all their incident edges are present in the conclusion. -/
theorem Layout.reduce [Finite E] (d : m.Layout l r w) (ht : t = 2 ∨ t = 3)
    (hp : p = 0 ∨ p = 1) (q : m.Pairing f) (c : E → Color)
    (hl : Full l c) (hr : Full (r ∘ f) c) (cy : cyclic (labels c m.smallOriginals)) :
    ∃ g : E ⊕ Extra t p → Color,
      Full (m.putX l) g ∧ Full (m.putY r) g ∧ cyclic (labels g m.originals) := by
  obtain ⟨b,bl,br,eq,same⟩ := d.open_edges q c hl hr
  have cy' : cyclic (labels b m.smallOriginals) := eq.symm ▸ cy
  obtain ⟨v,_,ok,seen⟩ := d.lift ht hp b bl br (initial_word (by omega) b cy' same)
  exact d.insert v ok seen

end TwoStars.Switch.Marking
