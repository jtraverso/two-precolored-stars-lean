/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Physical

@[expose] public section

namespace TwoStars.Switch
open TwoStars.Paths
variable {A B E : Type*}
variable (w : E → Nat) (ports : List E)

def mass (c : E → Color) (i : Nat) : Nat :=
  (ports.map fun e => if (c e).val = i then w e else 0).sum

theorem two_mass (c : E → Color) (a b : Color) :
    total (ports.map (chargeAt a b w c)) =
      (mass w ports c a.val,mass w ports c b.val) := by
  induction ports with
  | nil => rfl
  | cons e es ih =>
    unfold mass at *
    change add _ (total (es.map (chargeAt a b w c))) = _
    rw [ih]
    simp [add,chargeAt,Fin.ext_iff]

theorem other_mass {a b : Color} {c d : E → Color}
    (ho : ∀ e i, i ≠ a → i ≠ b → (d e = i ↔ c e = i))
    (j : Nat) (ja : j ≠ a.val) (jb : j ≠ b.val) :
    mass w ports d j = mass w ports c j := by
  have eq (e : E) : (d e).val = j ↔ (c e).val = j := by
    by_cases hj : j < 4
    · let i : Color := ⟨j,hj⟩
      have ia : i ≠ a := fun h => ja (congrArg Fin.val h)
      have ib : i ≠ b := fun h => jb (congrArg Fin.val h)
      simpa only [Fin.ext_iff] using ho e i ia ib
    · have := (c e).isLt
      have := (d e).isLt
      omega
  simp only [mass,eq]

theorem total_join (x y : List Move) : total (x ++ y) = add (total x) (total y) := by
  induction x with
  | nil => simp [total,add]
  | cons a x ih =>
    change add a (total (x ++ y)) = add (add a (total x)) (total y)
    rw [ih]
    simp only [add,Nat.add_assoc]

variable (l : E → Option A) (r : E → Option B) (c : E → Color)
    (a b : Color) (q : List (InPort l r c a b)) (s : List (OutPort l r c a b))

def covers : Prop :=
  ∃ tail : List E, ports.Perm
    (q.map (fun x => x.val.val) ++ s.map (fun y => y.val.val) ++ tail) ∧
    ∀ e ∈ tail, c e ≠ a ∧ c e ≠ b

theorem projected (cv : covers ports l r c a b q s) (d : E → Color)
    (ho : ∀ e i, i ≠ a → i ≠ b → (d e = i ↔ c e = i)) :
    boundarySum l r c a b w q s d = (mass w ports d a.val,mass w ports d b.val) := by
  obtain ⟨tail,perm,free⟩ := cv
  have zero : total (tail.map (chargeAt a b w d)) = (0,0) := by
    clear perm
    induction tail with
    | nil => rfl
    | cons e es ih =>
      have h := free e (by simp)
      have de := (ho e (c e) h.1 h.2).mpr rfl
      have z := ih (fun x hx => free x (by simp [hx]))
      change add (chargeAt a b w d e) (total (es.map (chargeAt a b w d))) = _
      rw [z]
      simp [add,chargeAt,de,h.1,h.2]
  rw [← two_mass,total_perm (perm.map _),List.map_append,total_join,zero,List.map_append,
    total_join,List.map_map,List.map_map]
  simp only [boundarySum,add,Nat.add_zero]
  rfl

end TwoStars.Switch
