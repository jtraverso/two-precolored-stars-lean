/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Separate
public import StarBoundary.NoBridge

@[expose] public section

namespace TwoStars
open GalvinMultigraph Finset Pole
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]

theorem prescribe_two (a : E → A) (b : E → B) (ha : Four a) (hb : Four b) (e f : E)
    (ne : e ≠ f) (path : Linked a b e f) (i j : Fin 4) (diff : i ≠ j) :
    ∃ c : E → Fin 4, Proper a b c ∧ c e = i ∧ c f = j := by
  obtain ⟨c,hc,sep⟩ := separate a b ha hb e f ne path
  let g := Equiv.swap (c e) i
  let h := Equiv.swap (g (c f)) j
  have l : g (c e) = i := Equiv.swap_apply_left _ _
  have r : i ≠ g (c f) := by rw [← l]; exact g.injective.ne sep
  exact ⟨h ∘ g ∘ c,fun x y n z => h.injective.ne (g.injective.ne (hc x y n z)),
    by simp only [Function.comp_apply,l]; exact Equiv.swap_apply_of_ne_of_ne r diff,
    Equiv.swap_apply_left _ _⟩

omit [Fintype A] [Fintype B] [Fintype E] in
theorem four_perm (b : E → B) (hb : Four b) (σ : Equiv.Perm E) : Four (b ∘ σ) := by
  intro y
  refine Eq.trans ?_ (hb y)
  apply fiber_card _ _ σ
  · intro i; rfl
  · intro i _
    exact ⟨σ.symm i,σ.apply_symm_apply i,fun j h =>
      σ.injective (h.trans (σ.apply_symm_apply _).symm)⟩

namespace Pole
variable {K : Pole A B E} {s : Finset A} {t : Finset B}

/-- Close a balanced four-port shore by rewiring the two outgoing
identifiers to their chosen incoming ends. Only internal edges must stay fixed. -/
theorem close_four (ha : Four K.a) (hb : Four K.b) (two : K.Cut2)
    (cut : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 2)
    (outside : ∃ x, x ∉ s)
    (σ : Equiv.Perm (Edges E))
    (stay : ∀ i, K.left i ∈ s → K.right i ∈ t → σ (.inl i) = .inl i)
    (e f : Edges E) (ne : e ≠ f)
    (ae : K.a e ∈ inside s) (be : K.b e ∉ inside t) (bf : K.b f ∉ inside t)
    (z : K.b (σ e) ∈ inside t) (i j : Fin 4) (diff : i ≠ j) :
    ∃ c : Edges E → Fin 4, Proper K.a (K.b ∘ σ) c ∧ c e = i ∧ c f = j := by
  apply prescribe_two _ _ ha (four_perm _ hb σ) _ _ ne _ _ _ diff
  intro U V same
  obtain ⟨x,hx,ex⟩ := mem_image.mp ae
  obtain ⟨y,hy,ey⟩ := mem_image.mp z
  rw [Function.comp_apply,← ex,← ey]
  let u := univ.filter fun x => some x ∈ U
  let v := univ.filter fun y => some y ∈ V
  have m (k) (l : K.left k ∈ s) (r : K.right k ∈ t) : K.left k ∈ u ↔ K.right k ∈ v := by
    have out : K.b (.inl k) ∈ inside t := is_in.mpr r
    have h := same (.inl k) (fun w => be (w ▸ out)) (fun w => bf (w ▸ out))
    simpa [u,v,stay k l r,a,b] using h
  simpa [u,v] using shore_connected two cut outside u v m x y hx hy

end Pole
end TwoStars
