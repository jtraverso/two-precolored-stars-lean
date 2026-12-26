/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Examples
public import StarBoundary.Joins

@[expose] public section

namespace TwoStars
open Finset GalvinMultigraph
noncomputable def orderEquiv (p : Order) : Equiv.Perm I :=
  Equiv.ofBijective (act p) ⟨fun _ _ => (acts_bijectively p).1 _ _,(acts_bijectively p).2⟩

theorem encode_order (g : Equiv.Perm I) : ∃ p, ∀ i, act p i = g i := by
  obtain ⟨p,x,y,z⟩ := exhausts (g 0) (g 1) (g 2) (g.injective.ne (by decide))
    (g.injective.ne (by decide)) (g.injective.ne (by decide))
  refine ⟨p,fun i => ?_⟩
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl <;> assumption

noncomputable def code (g : Equiv.Perm I) := (encode_order g).choose
theorem code_spec (g : Equiv.Perm I) (i : I) : act (code g) i = g i :=
  (encode_order g).choose_spec i

namespace Pole
variable {A B E : Type*} (K : Pole A B E)

def relabel (u v : Equiv.Perm I) : Pole A B E :=
  ⟨K.left,K.right,K.l ∘ u,K.r ∘ v⟩

def rewire (u v : Equiv.Perm I) : Equiv.Perm (Edges E) :=
  Equiv.sumCongr (Equiv.refl E) (Equiv.sumCongr u.optionCongr v)

theorem relabel_spec (u v : Equiv.Perm I) :
    (K.relabel u v).a = K.a ∘ rewire u v ∧ (K.relabel u v).b = K.b ∘ rewire u v := by
  constructor <;> funext e <;> rcases e with e|((_|i)|j) <;> rfl

theorem relabel_four (ha : Four K.a) (hb : Four K.b) (u v : Equiv.Perm I) :
    Four (K.relabel u v).a ∧ Four (K.relabel u v).b := by
  rw [(K.relabel_spec u v).1,(K.relabel_spec u v).2]
  exact ⟨four_perm _ ha _,four_perm _ hb _⟩

theorem relabel_order (u v : Equiv.Perm I) (p q : Order)
    (eq : ∀ i, act q (u i) = v (act p i)) :
    (K.relabel u v).Realizes p ↔ K.Realizes q := by
  unfold Realizes
  rw [(K.relabel_spec u v).1,(K.relabel_spec u v).2]
  let σ : Equiv.Perm (Edges E) := rewire u v
  constructor
  · rintro ⟨c,h,m⟩
    refine ⟨c ∘ σ.symm,fun e f n a => h _ _ (σ.symm.injective.ne n) ?_,fun i => ?_⟩
    · change K.a (σ (σ.symm e)) = K.a (σ (σ.symm f)) ∨ K.b (σ (σ.symm e)) = K.b (σ (σ.symm f))
      simpa using a
    · obtain ⟨j,rfl⟩ := u.surjective i
      rw [eq]
      change c (σ.symm (σ (lStar (some j)))) = c (σ.symm (σ (rStar (some (act p j)))))
      simpa using m j
  · rintro ⟨c,h,m⟩
    refine ⟨c ∘ σ,fun e f n a => h _ _ (σ.injective.ne n) a,fun i => ?_⟩
    have e := m (u i)
    rw [eq] at e
    exact e

end Pole
end TwoStars
