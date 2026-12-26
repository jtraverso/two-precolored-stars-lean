/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Seam
public import StarBoundary.Pure
public import StarBoundary.Shapes

@[expose] public section

namespace TwoStars.Pole
open Finset GalvinMultigraph TwoStars.Paths
open scoped Classical
variable {A B E : Type*} [Fintype E] {K : Pole A B E} {s : Finset A} {t : Finset B}

theorem left_exits :
    (hit K.a (inside s) \ hit K.b (inside t)).card =
    (hit K.l s).card + (hit K.left s \ hit K.right t).card := by
  have eq : hit K.a (inside s) \ hit K.b (inside t) =
      ((hit K.left s \ hit K.right t).image Sum.inl) ∪
      ((hit K.l s).image fun i => lStar (some i)) := by
    ext e
    rcases e with e|((_|i)|j) <;> simp [a,b,lStar]
  rw [eq,card_union_of_disjoint,card_image_of_injective _ (by intro i j h; exact Sum.inl.inj h),
    card_image_of_injective _ (by intro i j h; simpa [lStar] using h),Nat.add_comm]
  simp [Finset.disjoint_left,lStar]

theorem right_exits :
    (hit K.b (inside t) \ hit K.a (inside s)).card =
    (hit K.r t).card + (hit K.right t \ hit K.left s).card := by
  have eq : hit K.b (inside t) \ hit K.a (inside s) =
      ((hit K.right t \ hit K.left s).image Sum.inl) ∪
      ((hit K.r t).image fun i => rStar (some i)) := by
    ext e
    rcases e with e|((_|i)|j) <;> simp [a,b,rStar]
  rw [eq,card_union_of_disjoint,card_image_of_injective _ (by intro i j h; exact Sum.inl.inj h),
    card_image_of_injective _ (by intro i j h; simpa [rStar] using h),Nat.add_comm]
  simp [Finset.disjoint_left,rStar]

theorem Shore.seam {l r a b : Nat} (d : K.Shore s t l r a b)
    (x : l+a=1) (y : r+b=1) (pos : 0<a+b) : Nonempty (K.Seam s t) := by
  have f := left_exits (K := K) (s := s) (t := t)
  have g := right_exits (K := K) (s := s) (t := t)
  rw [d.left,d.out,x] at f
  rw [d.right,d.back,y] at g
  obtain ⟨u,hu⟩ := card_eq_one.mp f
  obtain ⟨v,hv⟩ := card_eq_one.mp g
  have U (e) : K.a e ∈ inside s ∧ K.b e ∉ inside t ↔ e=u := by
    simpa using (show e ∈ hit K.a (inside s) \ hit K.b (inside t) ↔ e=u by rw [hu,mem_singleton])
  have V (e) : K.b e ∈ inside t ∧ K.a e ∉ inside s ↔ e=v := by
    simpa using (show e ∈ hit K.b (inside t) \ hit K.a (inside s) ↔ e=v by rw [hv,mem_singleton])
  refine ⟨⟨u,v,U,V,?_⟩⟩
  by_cases z : 0 < a
  · obtain ⟨e,he⟩ := card_pos.mp (d.out.symm ▸ z : 0 < (hit K.left s \ hit K.right t).card)
    have eq : Sum.inl e = u := (U _).mp (by simpa [Pole.a,Pole.b] using he)
    right; rw [← eq]; simp [Pole.b]
  · have z' : 0 < b := by omega
    obtain ⟨e,he⟩ := card_pos.mp (d.back.symm ▸ z' : 0 < (hit K.right t \ hit K.left s).card)
    have eq : Sum.inl e = v := (V _).mp (by simpa [Pole.a,Pole.b] using he)
    left; rw [← eq]; simp [Pole.a]

namespace Seam
variable (d : K.Seam s t)

theorem twin_color (ha : Four K.a) (hb : Four K.b) (sz : s.card=t.card)
    {c : Edges E → Color} (hc : Proper K.a K.b c) : c d.u = c d.v := by
  let w := c d.u
  let U := (hit K.a (inside s)).filter fun e => c e = w
  let V := (hit K.b (inside t)).filter fun e => c e = w
  have equal : U.card = V.card := by
    unfold U V
    rw [colored_shore _ _ ha (fun i j ne eq => hc i j ne (.inl eq)),
        colored_shore _ _ hb (fun i j ne eq => hc i j ne (.inr eq))]
    simp [inside,card_image_of_injective _ (Option.some_injective _),sz]
  by_contra neq
  have sub : V ⊆ U := by
    intro e h
    obtain ⟨he,hw⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_hit.mpr ?_,hw⟩
    by_contra z
    exact neq (hw.symm.trans (congrArg c ((d.reverse e).mp ⟨mem_hit.mp he,z⟩)))
  have z : d.u ∈ V := by
    rw [eq_of_subset_of_card_le sub equal.le]
    simp [U,w,d.src.1]
  exact d.src.2 (mem_hit.mp (mem_filter.mp z).1)
end Seam
end TwoStars.Pole
