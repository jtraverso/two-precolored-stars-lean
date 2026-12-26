/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Freedom
public import StarBoundary.Shapes

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph Finset TwoStars.Paths
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
variable {K : Pole A B E} {s : Finset A} {t : Finset B}

def FreeEntries (K : Pole A B E) : Prop :=
  ∀ i j : I, ∃ c : Edges E → Color, Proper K.a K.b c ∧ c (lStar (some i)) = c (rStar (some j))

theorem free_or_mixed (K : Pole A B E) (ha : Four K.a) (hb : Four K.b) (hc : K.Connected) :
    K.FreeEntries ∨ K.PairAvoidance := by
  by_cases h : ∃ i j, K.MixedAt i j
  · obtain ⟨i,j,m⟩ := h
    exact .inr (K.mixed_avoidance ha hb hc m)
  left
  intro i j
  have ex : ¬ ∀ p ∈ K.orders, act p i ≠ j :=
    fun z => h ⟨i,j,(K.forbidden_iff_mixed ha hb hc i j).mp z⟩
  push Not at ex
  obtain ⟨p,hp,rfl⟩ := ex
  obtain ⟨c,ok,eq⟩ := (K.mem_orders _).mp hp
  exact ⟨c,ok,eq i⟩

omit [Fintype A] [Fintype B] in
theorem Shore.only_left (d : K.Shore s t 2 0 2 0) (ha : Four K.a) (hb : Four K.b)
    (give : K.FreeEntries) : K.PairAvoidance := by
  have h := K.cut_balance ha hb s t
  rw [d.left,d.right,d.out,d.back] at h
  have sz : (s.image some).card = (t.image some).card + 1 := by
    rw [card_image_of_injective _ (Option.some_injective _),card_image_of_injective _ (Option.some_injective _)]
    omega
  have closed : ∀ e, K.b e ∈ t.image some → K.a e ∈ s.image some := by
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp d.back)
    have R := card_eq_zero.mp d.right
    rintro (e|((_|i)|j)) <;> simp [a,b]
    · exact fun z => mem_hit.mp (sub (mem_hit.mpr z))
    · exact fun z => (show j ∉ hit K.r t by simp [R]) (mem_hit.mpr z)
  intro p
  refine side_avoid K.a K.b ha hb _ _ sz closed (fun i => lStar (some i))
    (fun j => rStar (some (act p j))) ?_ (by simp [lStar,b]) (fun _ _ => rfl)
      (by simp [rStar,a]) ?_
  · have e : hit (K.a ∘ fun i => lStar (some i)) (s.image some) = hit K.l s := by
      ext; simp [a,lStar]
    rw [e,d.left]
  · intro k i
    obtain ⟨c,ok,m⟩ := give k (act p i)
    exact ⟨c,ok,m,fun _ _ eq => Option.some.inj ((K.stars ok).1.1 eq),
      fun _ _ eq => (acts_bijectively p).1 _ _ (Option.some.inj ((K.stars ok).2.1 eq))⟩

omit [Fintype A] [Fintype B] in
theorem Shore.only_right (d : K.Shore s t 0 2 0 2) (ha : Four K.a) (hb : Four K.b)
    (give : K.FreeEntries) : K.PairAvoidance := by
  have h := K.cut_balance ha hb s t
  rw [d.left,d.right,d.out,d.back] at h
  have sz : (t.image some).card = (s.image some).card + 1 := by
    rw [card_image_of_injective _ (Option.some_injective _),card_image_of_injective _ (Option.some_injective _)]
    omega
  have closed : ∀ e, K.a e ∈ s.image some → K.b e ∈ t.image some := by
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp d.out)
    have L := card_eq_zero.mp d.left
    rintro (e|((_|i)|j)) <;> simp [a,b]
    · exact fun z => mem_hit.mp (sub (mem_hit.mpr z))
    · exact fun z => (show i ∉ hit K.l s by simp [L]) (mem_hit.mpr z)
  intro p
  let g := Equiv.ofBijective (act p) ⟨fun _ _ => (acts_bijectively p).1 _ _,(acts_bijectively p).2⟩
  have cnt : (hit (K.b ∘ fun i => rStar (some i)) (t.image some)).card = 2 := by
    have e : hit (K.b ∘ fun i => rStar (some i)) (t.image some) = hit K.r t := by
      ext; simp [b,rStar]
    rw [e,d.right]
  obtain ⟨c,hc,ne⟩ := side_avoid K.b K.a hb ha _ _ sz closed (fun i => rStar (some i))
    (fun j => lStar (some (g.symm j))) cnt (by simp [rStar,a]) (fun _ _ => rfl)
      (by simp [lStar,b]) (by
        intro k i
        obtain ⟨c,ok,m⟩ := give (g.symm i) k
        exact ⟨c,fun e f h z => ok e f h z.symm,m.symm,
          fun _ _ eq => Option.some.inj ((K.stars ok).2.1 eq),
          fun _ _ eq => g.symm.injective (Option.some.inj ((K.stars ok).1.1 eq))⟩)
  refine ⟨c,fun e f h z => hc e f h z.symm,fun i => ?_⟩
  have z := (ne (g i)).symm
  rw [g.symm_apply_apply] at z
  exact z

end TwoStars.Pole
