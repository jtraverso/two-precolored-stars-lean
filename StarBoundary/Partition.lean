/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Arrange

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
variable {A B E : Type*} {t p : Nat}
variable (l : E → Option A) (r : E → Option B) (w : E → Nat)
    (c : E → Color) (a b : Color)
def onLeft (t p j : Nat) :=
  decide (j < 3-p) || (decide (6-p ≤ j) && decide (j < 6-p+t))

def aligned (t p : Nat) (z : E × Nat) :=
  w z.1 = weight t p z.2 ∧
  (r z.1 = none ↔ onLeft t p z.2 = true) ∧ (l z.1 = none ↔ onLeft t p z.2 = false)

def item (t p : Nat) (side : Bool) (z : E × Nat) :=
  if (c z.1).val == a.val && onLeft t p z.2 == side then some (weight t p z.2,0)
  else if (c z.1).val == b.val && onLeft t p z.2 != side then some (0,weight t p z.2)
  else none

theorem partition_ends (ne : a ≠ b) (L : List (E × Nat))
    (h : ∀ z ∈ L, aligned l r w t p z) :
    ∃ (q : List (InPort l r c a b)) (s : List (OutPort l r c a b)),
      covers (L.map Prod.fst) l r c a b q s ∧
      q.map (incoming l r c a b w c) = L.filterMap (item c a b t p true) ∧
      s.map (outgoing l r c a b w c) = L.filterMap (item c a b t p false) := by
  induction L with
  | nil => exact ⟨[],[],⟨[],.refl _,by simp⟩,rfl,rfl⟩
  | cons z L ih =>
    obtain ⟨q,s,⟨u,perm,free⟩,eq1,eq2⟩ := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨hw,hr,hl⟩ := h z (by simp)
    by_cases use : c z.1 = a ∨ c z.1 = b
    · let x : Chosen c a b := ⟨z.1,use⟩
      have pos : (source l r c a b x = none ∧
          item c a b t p true z = some (chargeAt a b w c z.1) ∧
          item c a b t p false z = none) ∨
        (target l r c a b x = none ∧
          item c a b t p true z = none ∧
          item c a b t p false z = some (chargeAt a b w c z.1)) := by
        have nab : a.val ≠ b.val := fun e => ne (Fin.ext e)
        rcases use with ha|hb
        · simp [item,chargeAt,source,target,x,ha,ne,nab,hr,hl,hw]
        · simp [item,chargeAt,source,target,x,hb,Ne.symm ne,Ne.symm nab,hr,hl,hw]
      rcases pos with ⟨src,i,o⟩|⟨tgt,i,o⟩
      · refine ⟨⟨x,src⟩::q,s,⟨u,perm.cons _,free⟩,?_,?_⟩
        · rw [List.map_cons,eq1,List.filterMap_cons,i]; rfl
        · rw [eq2,List.filterMap_cons,o]
      · refine ⟨q,⟨x,tgt⟩::s,⟨u,?_,free⟩,?_,?_⟩
        · simp only [List.map_cons,List.append_assoc]
          rw [List.append_assoc] at perm
          exact (perm.cons _).trans List.perm_middle.symm
        · rw [eq1,List.filterMap_cons,i]
        · rw [List.map_cons,eq2,List.filterMap_cons,o]; rfl
    · obtain ⟨ha,hb⟩ := not_or.mp use
      refine ⟨q,s,⟨z.1::u,(perm.cons _).trans List.perm_middle.symm,?_⟩,?_,?_⟩
      · simpa only [List.forall_mem_cons] using And.intro (And.intro ha hb) free
      · simp [eq1,item,ha,hb, Fin.val_inj]
      · simp [eq2,item,ha,hb, Fin.val_inj]

end TwoStars.Switch.Marking
