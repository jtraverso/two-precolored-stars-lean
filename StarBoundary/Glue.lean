/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Labels

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph Finset
variable {A B E X Y D : Type*} (K : Pole A B E) (J : Pole X Y D)

/-- Each joining edge is described by its two ends. Agreement identifies their colors. -/
def Joined (h : Equiv.Perm I) (π f : Order) : Prop :=
  ∃ (c : Edges E → Fin 4) (d : Edges D → Fin 4),
    Proper K.a K.b c ∧ Proper J.a J.b d ∧
    (∀ i, c (lStar (some i)) = c (rStar (some (act f i)))) ∧
    (∀ i, c (rStar (some i)) = d (lStar (some (h i)))) ∧
    (∀ i, c (lStar (some i)) = d (rStar (some (act π i)))) ∧
    Function.Injective (fun i => c (rStar (some i)))

noncomputable def needed (h : Equiv.Perm I) (π : Order) : Order ≃ Order :=
  let k := fun f => code (((orderEquiv f).trans h).symm.trans (orderEquiv π))
  have eq (f i) : act (k f) (h (act f i)) = act π i := by
    unfold k; rw [code_spec]
    change orderEquiv π (((orderEquiv f).trans h).symm (((orderEquiv f).trans h) i)) = _
    rw [Equiv.symm_apply_apply]; rfl
  have inj : Function.Injective k := by
    intro f g e
    apply codes_unique
    intro i
    apply h.injective
    apply (acts_bijectively (k f)).1
    rw [eq,e,eq]
  Equiv.ofBijective k ⟨inj,Finite.surjective_of_injective inj⟩

theorem needed_spec (h : Equiv.Perm I) (π f : Order) (i : I) :
    act (needed h π f) (h (act f i)) = act π i := by
  change act (code (((orderEquiv f).trans h).symm.trans (orderEquiv π))) _ = _
  rw [code_spec]
  change orderEquiv π (((orderEquiv f).trans h).symm (((orderEquiv f).trans h) i)) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem glue (h : Equiv.Perm I) (π f : Order) (hf : f ∈ K.orders)
    (hg : needed h π f ∈ J.orders) : K.Joined J h π f := by
  obtain ⟨c,hc,m⟩ := (K.mem_orders _).mp hf
  let r := Equiv.ofBijective _ (K.stars hc).2
  let g := h.symm.optionCongr.trans r
  obtain ⟨d,hd,l,t⟩ := J.prescribe _ ((J.mem_orders _).mp hg) g
  have eq (i : I) : g (some (h i)) = c (rStar (some i)) := by
    change r (some (h.symm (h i))) = _
    rw [h.symm_apply_apply]; rfl
  refine ⟨c,d,hc,hd,m,fun i => ((l _).trans (eq i)).symm,?_,
    fun _ _ e => Option.some.inj ((K.stars hc).2.1 e)⟩
  intro i
  have a := t (h (act f i))
  rw [needed_spec,eq] at a
  exact (m i).trans a.symm

theorem joining [Fintype A] [Fintype B] [Fintype E] [Fintype X] [Fintype Y] [Fintype D]
    (ka : Four K.a) (kb : Four K.b) (kc : K.Connected)
    (ja : Four J.a) (jb : Four J.b) (jc : J.Connected) (h : Equiv.Perm I) (π : Order) :
    ∃ S : Finset Order, (∀ f ∈ S, K.Joined J h π f) ∧
      K.orders.card + J.orders.card ≤ 6 + S.card ∧ 2 ≤ S.card := by
  let σ := needed h π
  have size := join_bound K.orders J.orders σ
  have a := (K.classification ka kb kc).2.1
  have b := (J.classification ja jb jc).2.1
  refine ⟨_,?_,size,by omega⟩
  intro f hf
  obtain ⟨u,v⟩ := mem_inter.mp hf
  obtain ⟨x,hx,rfl⟩ := mem_image.mp v
  apply K.glue J h π _ u
  change σ (σ.symm x) ∈ J.orders
  simpa using hx
end TwoStars.Pole
