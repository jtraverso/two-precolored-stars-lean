/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Rename
public import StarBoundary.Restore

@[expose] public section

namespace TwoStars.Switch

set_option maxHeartbeats 3000000 in
theorem target_size {t p : Nat} (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1) :
    (targets t p).all (fun w => w.length == 6-p+t+(t-p)) = true := by
  rcases ht with rfl|rfl <;> rcases hp with rfl|rfl <;> decide +kernel

theorem split_word {t p : Nat} {w : Word} (h : w.length = 6-p+t+(t-p)) :
    ∃ u : CutWord t p, u.word = w := by
  refine ⟨⟨w.take (6-p),cutL t p w,cutR t p w,?_,?_,?_⟩,?_⟩
  · rw [List.length_take]; omega
  · unfold cutL
    rw [List.length_take,List.length_drop]; omega
  · unfold cutR
    rw [List.length_drop]; omega
  · change w.take (6-p) ++ (w.drop (6-p)).take t ++ w.drop (6-p+t) = w
    rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

namespace CutWord
variable {t p : Nat}

def Realized (real : CutWord t p → Prop) (k : Nat) :=
  ∃ u, real u ∧ key t p u.word = k

/-- The live object can differ from the restored target by one global
renaming and by independent orderings of the two collections of cut ends. -/
theorem lift_realized (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1)
    (real : CutWord t p → Prop) (path : PathSwitches t p (Realized real))
    (initial : ∃ w ∈ targets t p, Realized real (key t p w)) :
    ∃ u v : CutWord t p, real u ∧ v.word ∈ targets t p ∧ Restores t p v.word ∧
      ∃ σ : Equiv.Perm (Fin 4), ∀ a : Fin 4,
        bits u.o a.val = bits v.o (σ a).val ∧
        u.l.count a.val = v.l.count (σ a).val ∧
        u.r.count a.val = v.r.count (σ a).val := by
  obtain ⟨w,hw,⟨u,hu,h⟩,ok⟩ := restored_target ht hp path initial
  have len : w.length = 6-p+t+(t-p) := eq_of_beq (List.all_eq_true.mp (target_size ht hp) w hw)
  obtain ⟨v,rfl⟩ := split_word len
  exact ⟨u,v,hu,hw,ok,key_renaming u v (by omega) h⟩

end CutWord
end TwoStars.Switch
