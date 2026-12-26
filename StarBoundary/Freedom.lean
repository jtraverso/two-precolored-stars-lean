/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Straight

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph Finset TwoStars.Paths
open scoped Classical
variable {A B E : Type*} [Fintype E]

/-- A one-sided cut with one more vertex on its emitting side has all
four colors on its four exits. Each color appears exactly once. -/
theorem sole_exit (a : E → A) (b : E → B) (ha : Four a) (hb : Four b)
    (s : Finset A) (t : Finset B) (sz : s.card = t.card + 1)
    (closed : ∀ e, b e ∈ t → a e ∈ s)
    {c : E → Color} (hc : Proper a b c)
    {e j : E} (le : a e ∈ s) (re : b e ∉ t) (lj : a j ∈ s) (rj : b j ∉ t)
    (eq : c e = c j) : e = j := by
  let U := (hit a s).filter fun i => c i = c j
  let V := (hit b t).filter fun i => c i = c j
  have sub : V ⊆ U := by
    intro i hi
    obtain ⟨hx,hc⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_hit.mpr (closed i (mem_hit.mp hx)),hc⟩
  have size : (U \ V).card = 1 := by
    rw [card_sdiff_of_subset sub]
    unfold U V
    rw [colored_shore _ _ ha (fun i j ne h => hc i j ne (.inl h)),
        colored_shore _ _ hb (fun i j ne h => hc i j ne (.inr h))]
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp size
  have je : j ∈ U \ V := by simp [U,V,lj,rj]
  have ee : e ∈ U \ V := by simp [U,V,le,re,eq]
  rw [hx,mem_singleton] at je ee
  exact ee.trans je.symm

theorem swap_inside (a : E → A) (b : E → B) (ha : Four a) (hb : Four b)
    (s : Finset A) (t : Finset B) (sz : s.card = t.card + 1)
    (closed : ∀ e, b e ∈ t → a e ∈ s)
    {c : E → Color} (hc : Proper a b c)
    {i j : E} (li : a i ∈ s) (ri : b i ∉ t) (lj : a j ∈ s) (rj : b j ∉ t)
    (same : b i = b j) :
    ∃ d, Proper a b d ∧ d i = c j ∧ d j = c i ∧ ∀ e, a e ∉ s → d e = c e := by
  let σ := Equiv.swap (c i) (c j)
  let d := fun e => if a e ∈ s then σ (c e) else c e
  refine ⟨d,?_,by simp [d,li,σ],by simp [d,lj,σ],fun e h => ite_eq_right h⟩
  have one (e) (x : a e ∈ s) (y : b e ∉ t) (z : e ≠ i) (w : e ≠ j) :
      σ (c e) = c e :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => z (sole_exit a b ha hb s t sz closed hc x y li ri eq))
      (fun eq => w (sole_exit a b ha hb s t sz closed hc x y lj rj eq))
  have aux (e f) (ne : e ≠ f) (h : b e = b f) (x : a e ∈ s) (y : a f ∉ s) : d e ≠ d f := by
    have out : b e ∉ t := fun H => y (closed f (h ▸ H))
    rw [show d e = σ (c e) from ite_eq_left x,show d f = c f from ite_eq_right y]
    by_cases ei : e = i
    · subst e
      rw [show σ (c i) = c j from Equiv.swap_apply_left _ _]
      exact hc j f (fun z => y (z ▸ lj)) (.inr (same.symm.trans h))
    by_cases ej : e = j
    · subst e
      rw [show σ (c j) = c i from Equiv.swap_apply_right _ _]
      exact hc i f (fun z => y (z ▸ li)) (.inr (same.trans h))
    rw [one e x out ei ej]
    exact hc e f ne (.inr h)
  intro e f ne h
  unfold d
  by_cases x : a e ∈ s <;> by_cases y : a f ∈ s <;> simp only [x,y,ite_true,ite_false]
  · exact σ.injective.ne (hc e f ne h)
  · have w : b e = b f := h.resolve_left (fun eq => y (eq ▸ x))
    simpa only [d,x,y,ite_true,ite_false] using aux e f ne w x y
  · have w : b f = b e := (h.resolve_left (fun eq => x (eq.symm ▸ y))).symm
    simpa only [d,x,y,ite_true,ite_false] using (aux f e ne.symm w y x).symm
  · exact hc e f ne h


/-- Choose a coloring matching the outside port k to the opposite port i.
If j still agrees with its forbidden partner, swap i and j on the shore. -/
theorem side_avoid (a : E → A) (b : E → B) (ha : Four a) (hb : Four b)
    (s : Finset A) (t : Finset B) (sz : s.card = t.card + 1)
    (closed : ∀ e, b e ∈ t → a e ∈ s)
    (u v : I → E) (cnt : (hit (a ∘ u) s).card = 2)
    (out : ∀ h, b (u h) ∉ t) (same : ∀ i j, b (u i) = b (u j))
    (away : ∀ h, a (v h) ∉ s)
    (give : ∀ k i, ∃ c : E → Color, Proper a b c ∧ c (u k) = c (v i) ∧
      Function.Injective (c ∘ u) ∧ Function.Injective (c ∘ v)) :
    ∃ c : E → Color, Proper a b c ∧ ∀ h, c (u h) ≠ c (v h) := by
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp cnt
  have hit_iff (h) : a (u h) ∈ s ↔ h = i ∨ h = j := by
    change (a ∘ u) h ∈ s ↔ _
    rw [← mem_hit,eq,mem_insert,mem_singleton]
  have three : ∀ i j : I, i ≠ j → ∃ k : I, k ≠ i ∧ k ≠ j ∧ ∀ h : I, h=i ∨ h=j ∨ h=k := by decide
  obtain ⟨k,ki,kj,all⟩ := three i j ij
  obtain ⟨c,hc,ok,U,V⟩ := give k i
  have kn : c (u k) ≠ c (v k) := fun e => ki (V (e.symm.trans ok))
  by_cases h : c (u j) = c (v j)
  · obtain ⟨d,hd,I',J',D⟩ := swap_inside a b ha hb s t sz closed hc
      ((hit_iff i).mpr (.inl rfl)) (out i) ((hit_iff j).mpr (.inr rfl)) (out j) (same i j)
    refine ⟨d,hd,fun r => ?_⟩
    rw [D _ (away r)]
    rcases all r with rfl|rfl|rfl
    · rw [I']; exact fun e => kj (U (ok.trans e.symm))
    · rw [J']; exact fun e => ij (U (e.trans h.symm))
    · rw [D _ (fun z => ((hit_iff _).mp z).elim ki kj)]; exact kn
  · refine ⟨c,hc,fun r => ?_⟩
    rcases all r with rfl|rfl|rfl
    · exact fun e => ki (U (ok.trans e.symm))
    · exact h
    · exact kn

end TwoStars.Pole
