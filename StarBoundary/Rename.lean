/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Buckets
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace TwoStars.Switch

private def bump (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

/-- Permute occurrences rather than values, so equal digits retain distinct indices. -/
theorem index_map {l r : List Nat} (h : l.Perm r) :
    ∃ f : Nat → Nat, Function.Injective f ∧ ∀ n : Nat, l[n]? = r[f n]? := by
  induction h with
  | nil => exact ⟨id,Function.injective_id,fun _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨f,inj,eq⟩ := ih
    refine ⟨bump f,?_,?_⟩
    · rintro (_|i) (_|j) h <;> simp [bump] at h ⊢
      exact inj h
    · rintro (_|i)
      · rfl
      · exact eq i
  | swap x y l =>
    refine ⟨Equiv.swap 0 1,(Equiv.swap (0:Nat) 1).injective,?_⟩
    rintro (_|(_|n))
    · simp
    · simp
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      rfl
  | trans _ _ ih jh =>
    obtain ⟨f,fi,fe⟩ := ih
    obtain ⟨g,gi,ge⟩ := jh
    exact ⟨g ∘ f,gi.comp fi,fun i => (fe i).trans (ge (f i))⟩

namespace CutWord

theorem rename_four (f g : Nat → Nat) (h : (classes f).Perm (classes g)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, f i.val = g (σ i).val := by
  obtain ⟨m,inj,eq⟩ := index_map h
  have read (k : Nat → Nat) (i : Fin 4) : (classes k)[i.val]? = some (k i.val) := by
    obtain ⟨i,h⟩ := i
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => omega
  have small (i : Fin 4) : m i.val < 4 := by
    by_contra! bad
    have no : (classes g)[m i.val]? = none := List.getElem?_eq_none (by simpa [classes] using bad)
    have e := eq i.val
    rw [read, no] at e
    contradiction
  let s : Fin 4 → Fin 4 := fun i => ⟨m i.val,small i⟩
  have inj' : Function.Injective s := fun _ _ e => Fin.ext (inj (congrArg Fin.val e))
  refine ⟨Equiv.ofBijective s ⟨inj',Finite.injective_iff_surjective.mp inj'⟩,fun i => ?_⟩
  exact Option.some.inj (((read f i).symm.trans (eq i.val)).trans (read g (s i)))

theorem key_renaming {t p : Nat} (u v : CutWord t p) (ht : t ≤ 3)
    (h : key t p u.word = key t p v.word) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ a : Fin 4,
      bits u.o a.val = bits v.o (σ a).val ∧
      u.l.count a.val = v.l.count (σ a).val ∧
      u.r.count a.val = v.r.count (σ a).val := by
  obtain ⟨σ,hs⟩ := rename_four _ _ (u.key_perm v ht h)
  exact ⟨σ,fun i => u.recover v ht _ _ (hs i)⟩

end CutWord
end TwoStars.Switch
