/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Shore

@[expose] public section

namespace TwoStars.Switch.Marking
variable {A B D : Type*} {t p : Nat}

/-- D indexes surviving ordinary edges. The four remaining summands
index original left, original right, cut left and cut right ends. -/
abbrev Slot (t p : Nat) := (Fin (3-p) ⊕ Fin 3) ⊕ (Fin t ⊕ Fin (t-p))
abbrev OpenEdge (D : Type*) (t p : Nat) := D ⊕ Slot t p

def oldL (i : Fin (3-p)) : OpenEdge D t p := .inr (.inl (.inl i))
def oldR (i : Fin 3) : OpenEdge D t p := .inr (.inl (.inr i))
def newL (i : Fin t) : OpenEdge D t p := .inr (.inr (.inl i))
def newR (i : Fin (t-p)) : OpenEdge D t p := .inr (.inr (.inr i))

def slots (D : Type*) (t p : Nat) (hp : p ≤ 1) : Marking (OpenEdge D t p) t p where
  old := (List.finRange (3-p)).map oldL ++ (List.finRange 3).map oldR
  left := (List.finRange t).map newL
  right := (List.finRange (t-p)).map newR
  ho := by simp; omega
  hl := by simp
  hr := by simp

def slotWeight : OpenEdge D t p → Nat
  | .inl _ => 0
  | .inr (.inl (.inl i)) => 2^i.val
  | .inr (.inl (.inr i)) => 2^(3-p+i.val)
  | .inr (.inr (.inl _)) => 64
  | .inr (.inr (.inr _)) => 256

structure Ends (A B D : Type*) (t p : Nat) where
  a : D → A
  b : D → B
  u : Fin (3-p) → A
  v : Fin 3 → B
  s : Fin t → A
  z : Fin (t-p) → B

namespace Ends
variable (q : Ends A B D t p)
def left : OpenEdge D t p → Option A
  | .inl e => some (q.a e)
  | .inr (.inl (.inl i)) => some (q.u i)
  | .inr (.inr (.inl i)) => some (q.s i)
  | _ => none
def right : OpenEdge D t p → Option B
  | .inl e => some (q.b e)
  | .inr (.inl (.inr i)) => some (q.v i)
  | .inr (.inr (.inr i)) => some (q.z i)
  | _ => none

theorem layout (hp : p ≤ 1) :
    (slots D t p hp).Layout q.left q.right slotWeight := by
  have nd {n} (f : Fin n → OpenEdge D t p) (hf : Function.Injective f) :
      ((List.finRange n).map f).Nodup := (List.nodup_finRange _).map hf
  constructor
  · constructor
    · have l := nd oldL (by intro i j e; simpa [oldL] using e)
      have r := nd oldR (by intro i j e; simpa [oldR] using e)
      have s := nd newL (by intro i j e; simpa [newL] using e)
      have z := nd newR (by intro i j e; simpa [newR] using e)
      simp only [ports,slots,List.nodup_append,l,r,s,z,true_and]
      simp [oldL,oldR,newL,newR]
    · rintro (e|((i|j)|(k|u))) <;>
        simp [ports,slots,oldL,oldR,newL,newR,left,right]
  · intro e he
    have idx := List.fst_eq_of_mem_zipIdx he
    have bound := List.snd_lt_of_mem_zipIdx he
    simp only [slots,List.length_append,List.length_map,List.length_finRange] at bound
    have lo : e.2 < 6-p := by omega
    by_cases h : e.2 < 3-p
    · have eq : e.1 = oldL ⟨e.2,h⟩ := by
        rw [idx]
        simp [slots,List.getElem_append_left,h]
      simp [aligned,eq,oldL,slotWeight,weight,onLeft,left,right,lo,h]
    · have hi : e.2-(3-p) < 3 := by omega
      have eq : e.1 = oldR ⟨e.2-(3-p),hi⟩ := by
        rw [idx]
        simp [slots,List.getElem_append_right,Nat.le_of_not_gt h]
      have add : 3-p+(e.2-(3-p)) = e.2 := by omega
      simp [aligned,eq,oldR,slotWeight,weight,onLeft,left,right,lo,h,
        Nat.not_le.mpr lo,add]
  · simp [slots,newL,slotWeight,left,right]
  · simp [slots,newR,slotWeight,left,right]
end Ends
end TwoStars.Switch.Marking
