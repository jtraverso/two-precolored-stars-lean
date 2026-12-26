/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Profiles

@[expose] public section

namespace TwoStars.Switch

def cutL (t p : Nat) (w : Word) := (w.drop (6-p)).take t
def cutR (t p : Nat) (w : Word) := w.drop (6-p+t)
def returned (p : Nat) (w : Word) := (w.drop (6-p)).take p
def original (p : Nat) (w : Word) := returned p w ++ w.take (6-p)
def spare (t p : Nat) (w : Word) := [0,1,2,3].filter (fun i => !(cutL t p w).contains i)

def testRestore (t p : Nat) (w : Word) : Bool :=
  let extra := spare t p w
  let relocated := returned p w
  let z := original p w
  let x := relocated ++ cutR t p w ++ extra
  let y := cutL t p w ++ extra
  decide (relocated.length = p ∧ extra.length = 4-t ∧
    (z = [0,1,2,1,2,0] ∨ z = [0,1,2,2,0,1]) ∧
    x.Perm [0,1,2,3] ∧ y.Perm [0,1,2,3])

set_option maxHeartbeats 3000000 in
theorem testAll {t p : Nat} (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1) :
    ((targets t p).filter (fun w => (cutL t p w).eraseDups.length == t)).all
      (testRestore t p) = true := by
  rcases ht with rfl|rfl <;> rcases hp with rfl|rfl <;> decide +kernel

/-- No order of the two physical cut lists is prescribed. Both vertices
use the same ordered list of colors on the parallel edges between them. -/
def Restores (t p : Nat) (w : Word) : Prop :=
  (returned p w).length = p ∧ (spare t p w).length = 4-t ∧
  (original p w = [0,1,2,1,2,0] ∨ original p w = [0,1,2,2,0,1]) ∧
  ∀ L R : Word, L.Perm (cutL t p w) → R.Perm (cutR t p w) →
    (returned p w ++ R ++ spare t p w).Perm [0,1,2,3] ∧
    (L ++ spare t p w).Perm [0,1,2,3]

theorem restore {t p : Nat} (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1)
    {w : Word} (hw : w ∈ targets t p) (good : (cutL t p w).eraseDups.length = t) :
    Restores t p w := by
  have ok := List.all_eq_true.mp (testAll ht hp) w
    (List.mem_filter.mpr ⟨hw,beq_iff_eq.mpr good⟩)
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true (show decide _ = true from ok)
  refine ⟨a,b,c,?_⟩
  intro L R l r
  exact ⟨((r.append_left _).append_right _).trans d,(l.append_right _).trans e⟩

theorem restored_target {t p : Nat} (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1)
    {live : Nat → Prop} (path : PathSwitches t p live)
    (initial : ∃ w ∈ targets t p, live (key t p w)) :
    ∃ w ∈ targets t p, live (key t p w) ∧ Restores t p w := by
  obtain ⟨w,hw,h,hl⟩ := lift_target ht hp path initial
  exact ⟨w,hw,hl,restore ht hp hw h⟩

end TwoStars.Switch
