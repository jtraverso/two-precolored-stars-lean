/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Contract

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph Finset TwoStars.Paths
open scoped Classical
variable {A B E X : Type*} [Fintype E]

theorem colored_shore (a : E → X) (c : E → Color) (h : Four a)
    (inj : ∀ e j, e ≠ j → a e = a j → c e ≠ c j)
    (s : Finset X) (t : Color) :
    ((hit a s).filter (fun e => c e = t)).card = s.card := by
  have img : ((hit a s).filter (fun e => c e = t)).image a = s := by
    ext x
    simp only [mem_image,mem_filter,mem_hit]
    constructor
    · rintro ⟨e,⟨he,_⟩,rfl⟩; exact he
    intro hx
    let f : {e // a e = x} → Color := fun e => c e.val
    have hi : Function.Injective f := by
      intro i j eq
      exact Subtype.ext (Classical.byContradiction fun ne =>
        inj _ _ ne (i.property.trans j.property.symm) eq)
    have card : Fintype.card {e // a e = x} = Fintype.card Color := by
      simpa [Nat.card_eq_fintype_card,Color] using h x
    obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq card)).mp hi t
    exact ⟨i.val,⟨by rw [i.property]; exact hx,hi⟩,i.property⟩
  refine Eq.trans (card_image_iff.mpr ?_).symm (congrArg Finset.card img)
  intro i hi j hj eq
  exact Classical.byContradiction fun ne => inj _ _ ne eq
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

variable (K : Pole A B E)

theorem bridge_spare (ha : Four K.a) (hb : Four K.b)
    (s : Finset A) (t : Finset B) (L : ∀ i, K.l i ∈ s) (R : ∀ j, K.r j ∉ t)
    (cut : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 1)
    (c : Edges E → Color) (hc : Proper K.a K.b c) (e : E)
    (cross : ¬ (K.left e ∈ s ↔ K.right e ∈ t)) : c (.inl e) = c (lStar none) := by
  have bal := K.cut_balance ha hb s t
  have l : (hit K.l s).card = 3 := by simp [hit,L,I]
  have r : (hit K.r t).card = 0 := by simp [hit,R]
  have sz : s.card = t.card + 1 := by omega
  have out : hit K.right t \ hit K.left s = ∅ := card_eq_zero.mp (by omega)
  have sub (i : E) (h : K.right i ∈ t) : K.left i ∈ s := by
    by_contra n
    have : i ∈ hit K.right t \ hit K.left s := by simp [h,n]
    simp [out] at this
  let a := s.image some
  let b := insert (none : Option B) (t.image some)
  let w := c (.inl e)
  let U := (hit K.a a).filter fun i => c i = w
  let V := (hit K.b b).filter fun i => c i = w
  have equal : U.card = V.card := by
    unfold U V
    rw [colored_shore _ _ ha (fun i j ne eq => hc i j ne (.inl eq)),
        colored_shore _ _ hb (fun i j ne eq => hc i j ne (.inr eq))]
    simp [a,b,card_image_of_injective _ (Option.some_injective _),sz]
  by_contra neq
  have inc : V ⊆ U := by
    rintro (d|((_|i)|j)) <;> simp [V,U,mem_hit,a,b,Pole.a,Pole.b,L,R]
    · exact fun h hw => ⟨sub d h,hw⟩
    · exact Ne.symm neq
  have he : K.right e ∉ t := fun h => cross (iff_of_true (sub e h) h)
  have he' : K.left e ∈ s := by by_contra h; exact cross (iff_of_false h he)
  have z : (Sum.inl e : Edges E) ∈ V := by
    rw [eq_of_subset_of_card_le inc equal.le]
    simp [U,a,Pole.a,he',w]
  simp [V,b,Pole.b,he] at z

end TwoStars.Pole
