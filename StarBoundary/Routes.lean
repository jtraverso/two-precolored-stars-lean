/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Profiles
public import StarBoundary.Recolor

@[expose] public section

namespace TwoStars.Switch
open TwoStars.Paths
open scoped Classical

variable {X : Type*}

theorem zip_routes (u v : X → Move) (q : List X) :
    List.zipWith add (q.map u) (q.map v) = q.map (fun x => add (u x) (v x)) := by
  induction q <;> simp_all

/-- Equal weights can refer to different paths. Select by occurrence in the
list of actual inputs before projecting to numerical weights. -/
theorem select_routes (q : List X) (unique : q.Nodup) (w : X → Move)
    (m : List Move) (hm : m.Sublist (q.map w)) :
    ∃ pick : X → Bool, m = (q.filter pick).map w := by
  classical
  induction q generalizing m with
  | nil =>
    simp at hm
    exact ⟨fun _ => false,by simp [hm]⟩
  | cons x q ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    have tail (pick : X → Bool) (b : Bool) :
        q.filter (fun y => if y = x then b else pick y) = q.filter pick := by
      apply List.filter_congr
      intro y hy
      have h : y ≠ x := fun e => fresh (e ▸ hy)
      simp [h]
    rw [List.map_cons] at hm
    cases hm with
    | cons _ sub =>
      obtain ⟨pick,rfl⟩ := ih nd _ sub
      exact ⟨fun y => if y = x then false else pick y,by rw [List.filter_cons,tail];simp⟩
    | cons_cons _ sub =>
      obtain ⟨pick,rfl⟩ := ih nd _ sub
      exact ⟨fun y => if y = x then true else pick y,by rw [List.filter_cons,tail];simp⟩

theorem total_perm {xs ys : List Move} (h : xs.Perm ys) : total xs = total ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (add x) ih
  | swap x y xs =>
    change add y (add x (total xs)) = add x (add y (total xs))
    simp only [add,Prod.mk.injEq]
    constructor <;> omega
  | trans _ _ ih jh => exact ih.trans jh

def flip (x : Move) : Move := (x.2,x.1)

theorem route_account (q : List X) (pick : X → Bool) (u v : X → Move) :
    let old := add (total (q.map u)) (total (q.map v))
    let paid := total ((q.filter pick).map (fun x => add (u x) (v x)))
    let after := add (total (q.map (fun x => if pick x then flip (u x) else u x)))
        (total (q.map (fun x => if pick x then flip (v x) else v x)))
    paid.1 ≤ old.1 ∧ paid.2 ≤ old.2 ∧
      after = (old.1 - paid.1 + paid.2, old.2 - paid.2 + paid.1) := by
  induction q with
  | nil => exact ⟨le_rfl,le_rfl,rfl⟩
  | cons x q ih =>
    cases h : pick x <;>
      simp only [List.map_cons,List.filter_cons,h, Bool.false_eq_true, ite_false,ite_true,
        total,List.foldr_cons,add,flip,Prod.mk.injEq] at ih ⊢ <;> omega

end TwoStars.Switch
