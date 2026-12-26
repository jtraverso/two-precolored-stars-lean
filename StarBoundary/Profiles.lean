/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Trace20
public import StarBoundary.Trace21
public import StarBoundary.Trace30
public import StarBoundary.Trace31
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Dedup

@[expose] public section

namespace TwoStars.Switch

theorem profiles {t p : Nat} (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1) :
    Progress t p := by
  rcases ht with rfl|rfl <;> rcases hp with rfl|rfl
  · exact progress20
  · exact progress21
  · exact progress30
  · exact progress31

/-- Every bijection of the two endpoint lists is tested, including
when different cut positions have the same contribution. -/
theorem pairing_mem (xs ys zs : List Move) (size : xs.length = zs.length)
    (perm : zs.Perm ys) : List.zipWith add xs zs ∈ pairings xs ys := by
  induction xs generalizing ys zs with
  | nil =>
    have h : zs = [] := List.length_eq_zero_iff.mp size.symm
    subst zs
    have e := List.length_eq_zero_iff.mp perm.length_eq.symm
    subst ys
    simp [pairings]
  | cons x xs ih =>
    cases zs with
    | nil => simp at size
    | cons z zs =>
      have hz : z ∈ ys := perm.mem_iff.mp (by simp)
      have sub : zs.Perm (ys.erase z) := by
        simpa using perm.erase z
      rw [pairings,List.mem_flatMap]
      exact ⟨z,by simpa using hz,List.mem_map.mpr
        ⟨List.zipWith add xs zs,ih _ zs (by simpa using size) sub,rfl⟩⟩

def total (l : List Move) := l.foldr add (0,0)

theorem options_sound (q : List Move) (m : Move) (h : m ∈ options q) :
    ∃ l : List Move, l.Sublist q ∧ total l = m := by
  induction q generalizing m with
  | nil =>
    simp [options] at h
    exact ⟨[],List.Sublist.refl _,h.symm⟩
  | cons a q ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨l,hl,e⟩ := ih m h
      exact ⟨l,hl.cons a,e⟩
    · obtain ⟨m',hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨l,hl,rfl⟩ := ih m' hm
      exact ⟨a::l,hl.cons_cons a,rfl⟩

/-- A physical pairing in any order, with arbitrary subfamilies switchable,
suffices. The order of the partners is existential and can vary by word. -/
def PathSwitches (t p : Nat) (live : Nat → Prop) : Prop :=
  ∀ s : Step, valid t p s → live (key t p s.1) →
    let xs := ends t p s.1 s.2.1 s.2.2 true
    let ys := ends t p s.1 s.2.1 s.2.2 false
    ∃ zs, List.Perm zs ys ∧ xs.length = zs.length ∧
      ∀ l : List Move, l.Sublist (List.zipWith add xs zs) → live (next t p s (total l))

theorem closed_of_paths {t p : Nat} {live : Nat → Prop}
    (h : PathSwitches t p live) : Closed t p live := by
  intro s ok h0
  obtain ⟨zs,perm,len,swap⟩ := h s ok h0
  refine ⟨_,pairing_mem _ _ _ len perm,?_⟩
  intro m hm
  obtain ⟨l,hl,rfl⟩ := options_sound _ _ hm
  exact swap l hl

theorem lift_target {t p : Nat} (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1)
    {live : Nat → Prop} (path : PathSwitches t p live)
    (initial : ∃ w ∈ targets t p, live (key t p w)) :
    ∃ w ∈ targets t p, ((w.drop (6-p)).take t).eraseDups.length = t ∧ live (key t p w) := by
  obtain ⟨v,hv,hl⟩ := profiles ht hp live (closed_of_paths path) initial
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact ⟨w,(List.mem_filter.mp hw).1,eq_of_beq (List.mem_filter.mp hw).2,hl⟩

end TwoStars.Switch
