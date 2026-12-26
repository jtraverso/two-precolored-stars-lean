/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Insert

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
variable {E A B : Type*} {t p : Nat}

abbrev Extra (t p : Nat) := Fin p ⊕ Fin (4-t)
def moved (t p : Nat) : List (Extra t p) := (List.finRange p).map Sum.inl
def parallel (t p : Nat) : List (Extra t p) := (List.finRange (4-t)).map Sum.inr

variable (m : Marking E t p)
noncomputable def putX (l : E → Option A) :=
  attach l m.right (fun _ : Extra t p => True)
noncomputable def putY (r : E → Option B) :=
  attach r m.left (fun e : Extra t p => e.isRight = true)
def originals : List (E ⊕ Extra t p) :=
  (moved t p).map Sum.inr ++ m.old.map Sum.inl

def cyclic (z : Word) : Prop := z = [0,1,2,1,2,0] ∨ z = [0,1,2,2,0,1]

theorem segments (v : CutWord t p) :
    cutL t p v.word = v.l ∧ cutR t p v.word = v.r ∧
    v.word.take (6-p) = v.o := by
  have e : v.word.drop (6-p) = v.l ++ v.r := by
    rw [CutWord.word,List.append_assoc,← v.ho,List.drop_left]
  unfold cutL cutR
  rw [← List.drop_drop,e]
  simp only [← v.hl,List.take_left,List.drop_left]
  rw [CutWord.word,List.append_assoc,← v.ho,List.take_left]
  exact ⟨trivial,trivial,rfl⟩

variable {m} {l : E → Option A} {r : E → Option B} {w : E → Nat}

theorem Layout.insert (d : m.Layout l r w) (v : CutWord t p)
    (ok : Restores t p v.word) (seen : m.Display l r v) :
    ∃ f : E ⊕ Extra t p → Color,
      Full (m.putX l) f ∧ Full (m.putY r) f ∧ cyclic (labels f m.originals) := by
  obtain ⟨c,hl,hr,xs,ys,hx,hy,eo,ex,ey⟩ := seen
  obtain ⟨el,er,old⟩ := segments v
  obtain ⟨n1,n2,cy,pal⟩ := ok
  have pl : (labels c m.left).Perm (cutL t p v.word) := by
    rw [el,← ex]; exact hx.map _
  have pr : (labels c m.right).Perm (cutR t p v.word) := by
    rw [er,← ey]; exact hy.map _
  obtain ⟨px,py⟩ := pal _ _ pl pr
  have bound : ∀ i ∈ returned p v.word ++ labels c m.right ++ spare t p v.word, i < 4 := by
    intro i hi
    have := px.mem_iff.mp hi
    simp at this
    omega
  obtain ⟨u,hu⟩ := assign _ n1 (fun i hi => bound i (by simp [hi]))
  obtain ⟨s,hs⟩ := assign _ n2 (fun i hi => bound i (by simp [hi]))
  let g : Extra t p → Color := Sum.elim u s
  have gu : labels g (moved t p) = returned p v.word := by
    simpa [labels,moved,g,List.map_map,Function.comp_def] using hu
  have gs : labels g (parallel t p) = spare t p v.word := by
    simpa [labels,parallel,g,List.map_map,Function.comp_def] using hs
  refine ⟨Sum.elim c g,?_,?_,?_⟩
  · apply full_attach hl m.right (fun e he => (d.right e he).2.2)
      (moved t p ++ parallel t p) (fun _ => True) _ g
    · rw [show labels g (moved t p ++ parallel t p) = returned p v.word ++ spare t p v.word by
        rw [← gu,← gs]; exact List.map_append]
      rw [← List.append_assoc]
      exact (List.perm_append_comm.append_right _).trans px
    · rintro (i|i) <;> simp [moved,parallel]
  · apply full_attach hr m.left (fun e he => (d.left e he).2.1)
      (parallel t p) (fun e => e.isRight = true) _ g
    · rw [gs]; exact py
    · rintro (i|i) <;> simp [parallel]
  · have e : labels (Sum.elim c g) m.originals = labels g (moved t p) ++ labels c m.old := by
      simp [originals,labels,List.map_map,Function.comp_def]
    rw [e,gu,eo,← old]
    exact cy

end TwoStars.Switch.Marking
