/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Band

@[expose] public section

namespace TwoStars.Pole.Band
open Finset
open scoped Classical
noncomputable section
variable {A B E : Type*} {K : Pole A B E} {s : Finset A} {t : Finset B} (d : K.Band s t)

theorem X : K.a d.x ∈ inside s ∧ K.b d.x ∉ inside t := (d.out _).mpr (.inl rfl)
theorem Y : K.a d.y ∈ inside s ∧ K.b d.y ∉ inside t := (d.out _).mpr (.inr rfl)
theorem Z : K.b d.z ∈ inside t ∧ K.a d.z ∉ inside s := (d.inc _).mpr (.inl rfl)
theorem W : K.b d.w ∈ inside t ∧ K.a d.w ∉ inside s := (d.inc _).mpr (.inr rfl)
theorem xz : d.x ≠ d.z := fun h => d.Z.2 (h ▸ d.X.1)
theorem xw : d.x ≠ d.w := fun h => d.W.2 (h ▸ d.X.1)
theorem yz : d.y ≠ d.z := fun h => d.Z.2 (h ▸ d.Y.1)
theorem yw : d.y ≠ d.w := fun h => d.W.2 (h ▸ d.Y.1)

def perm := (Equiv.swap d.x d.z).trans (Equiv.swap d.y d.w)
def cross := (Equiv.swap d.x d.w).trans (Equiv.swap d.y d.z)
@[simp] theorem px : d.perm d.x = d.z := by simp [perm,Equiv.swap_apply_of_ne_of_ne d.yz.symm d.zw]
@[simp] theorem py : d.perm d.y = d.w := by simp [perm,Equiv.swap_apply_of_ne_of_ne d.xy.symm d.yz]
@[simp] theorem pz : d.perm d.z = d.x := by simp [perm,Equiv.swap_apply_of_ne_of_ne d.xy d.xw]
@[simp] theorem pw : d.perm d.w = d.y := by simp [perm,Equiv.swap_apply_of_ne_of_ne d.xw.symm d.zw.symm]
@[simp] theorem cx : d.cross d.x = d.w := by simp [cross,Equiv.swap_apply_of_ne_of_ne d.yw.symm d.zw.symm]
@[simp] theorem cy : d.cross d.y = d.z := by simp [cross,Equiv.swap_apply_of_ne_of_ne d.xy.symm d.yw]
@[simp] theorem cz : d.cross d.z = d.y := by simp [cross,Equiv.swap_apply_of_ne_of_ne d.xz.symm d.zw]
@[simp] theorem cw : d.cross d.w = d.x := by simp [cross,Equiv.swap_apply_of_ne_of_ne d.xy d.xz]

theorem stay {e} (ok : K.a e ∈ inside s ↔ K.b e ∈ inside t) :
    d.perm e = e ∧ d.cross e = e := by
  have a : e ≠ d.x := by intro h; subst e; exact d.X.2 (ok.mp d.X.1)
  have b : e ≠ d.y := by intro h; subst e; exact d.Y.2 (ok.mp d.Y.1)
  have c : e ≠ d.z := by intro h; subst e; exact d.Z.2 (ok.mpr d.Z.1)
  have g : e ≠ d.w := by intro h; subst e; exact d.W.2 (ok.mpr d.W.1)
  simp [perm,cross,Equiv.swap_apply_of_ne_of_ne a c,Equiv.swap_apply_of_ne_of_ne b g,
    Equiv.swap_apply_of_ne_of_ne a g,Equiv.swap_apply_of_ne_of_ne b c]

theorem cases_edge (e) : (K.a e ∈ inside s ↔ K.b e ∈ inside t) ∨ e=d.x ∨ e=d.y ∨ e=d.z ∨ e=d.w := by
  have o := d.out e
  have i := d.inc e
  tauto

def wire : K.Wire s t where
  flip := d.perm
  twist e := by
    rcases d.cases_edge e with h|rfl|rfl|rfl|rfl
    · rw [(d.stay h).1,(d.stay h).1]
    all_goals simp
  side e := by
    rcases d.cases_edge e with h|rfl|rfl|rfl|rfl
    · rw [(d.stay h).1]; exact h
    · rw [d.px]; exact iff_of_true d.X.1 d.Z.1
    · rw [d.py]; exact iff_of_true d.Y.1 d.W.1
    · rw [d.pz]; exact iff_of_false d.Z.2 d.X.2
    · rw [d.pw]; exact iff_of_false d.W.2 d.Y.2
  center := (d.stay (e := lStar none) (iff_of_false (not_in s) (not_in t))).1
  spokeL i := by
    have n : K.b (lStar (some i)) = none := rfl
    by_cases z : K.a (lStar (some i)) ∈ inside s
    · rcases (d.out _).mp ⟨z,not_in t⟩ with h|h
      · rw [h,d.px]; exact d.first.mp (h ▸ n)
      · rw [h,d.py]; exact d.second.mp (h ▸ n)
    rw [(d.stay (e := lStar (some i)) (iff_of_false z (not_in t))).1]; simp [a,lStar]
  spokeR i := by
    have n : K.a (rStar (some i)) = none := rfl
    by_cases z : K.b (rStar (some i)) ∈ inside t
    · rcases (d.inc _).mp ⟨z,not_in s⟩ with h|h
      · rw [h,d.pz]; exact fun b => d.first.mp b (h ▸ n)
      · rw [h,d.pw]; exact fun b => d.second.mp b (h ▸ n)
    rw [(d.stay (e := rStar (some i)) (iff_of_false (not_in s) z)).1]; simp [b,rStar]

end
end TwoStars.Pole.Band
