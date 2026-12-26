/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Boundary
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
open scoped Classical
variable {E F A : Type*}

/-- Keep every old endpoint. Only the specified missing ends are attached
to the new vertex. Each extra edge has its own identifier. -/
noncomputable def attach (l : E → Option A) (cut : List E) (add : F → Prop) :
    E ⊕ F → Option (Option A)
  | .inl e => if e ∈ cut then some none else (l e).map some
  | .inr f => if add f then some none else none

theorem unique_color (es : List E) (c : E → Color)
    (h : (labels c es).Perm [0,1,2,3]) (i : Color) :
    ∃! e, e ∈ es ∧ c e = i := by
  have nd : (labels c es).Nodup := h.nodup_iff.mpr (by decide)
  have mem : i.val ∈ labels c es :=
    h.mem_iff.mpr (by simp; omega)
  obtain ⟨e,he,hi⟩ := List.mem_map.mp mem
  refine ⟨e,⟨he,Fin.ext hi⟩,?_⟩
  rintro f ⟨hf,eq⟩
  exact List.inj_on_of_nodup_map nd hf he ((congrArg Fin.val eq).trans hi.symm)

theorem full_attach {l : E → Option A} {c : E → Color} (h : Full l c)
    (cut : List E) (miss : ∀ e ∈ cut, l e = none)
    (xs : List F) (add : F → Prop) (hx : ∀ f, f ∈ xs ↔ add f)
    (d : F → Color)
    (pal : (labels c cut ++ labels d xs).Perm [0,1,2,3]) :
    Full (attach l cut add) (Sum.elim c d) := by
  rintro (_|v) i
  · let es : List (E ⊕ F) := cut.map Sum.inl ++ xs.map Sum.inr
    have same (x) : x ∈ es ↔ attach l cut add x = some none := by
      cases x with
      | inl e => by_cases he : e ∈ cut <;> simp [es,attach,he]
      | inr f => by_cases hf : add f <;> simp [es,attach,hx,hf]
    have perm : (labels (Sum.elim c d) es).Perm [0,1,2,3] := by
      simpa [es,labels,List.map_map,Function.comp_def] using pal
    simpa only [same] using unique_color es _ perm i
  · obtain ⟨e,⟨he,hi⟩,un⟩ := h v i
    have out : e ∉ cut := fun h => by have := miss _ h; simp [he] at this
    refine ⟨.inl e,⟨by simp [attach,out,he],hi⟩,?_⟩
    rintro (f|f) ⟨hf,eq⟩
    · by_cases h : f ∈ cut
      · simp [attach,h] at hf
      · have hs : l f = some v := by simpa [attach,h] using hf
        exact congrArg Sum.inl (un f ⟨hs,eq⟩)
    · by_cases h : add f <;> simp [attach,h] at hf

theorem assign {n : Nat} (s : Word) (len : s.length = n)
    (small : ∀ x ∈ s, x < 4) : ∃ c : Fin n → Color, labels c (List.finRange n) = s := by
  subst n
  let f : Fin s.length → Color := fun i => ⟨s.get i,small _ (List.get_mem s i)⟩
  refine ⟨f,?_⟩
  unfold labels
  rw [← List.ofFn_eq_map]
  exact List.ofFn_get s

end TwoStars.Switch.Marking
