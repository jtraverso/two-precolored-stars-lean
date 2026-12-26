/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Bridge

@[expose] public section

namespace TwoStars.Pole
open Finset
open scoped Classical
variable {A B E : Type*} [Fintype E]
variable (K : Pole A B E)

def SingleCut (s : Finset A) (t : Finset B) : Prop :=
  ∃! e, ¬ (K.left e ∈ s ↔ K.right e ∈ t)

theorem single_cut (s : Finset A) (t : Finset B)
    (h : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 1) :
    K.SingleCut s t := by
  let l := hit K.left s \ hit K.right t
  let r := hit K.right t \ hit K.left s
  have d : Disjoint l r := disjoint_left.mpr fun _ hl hr =>
    (mem_sdiff.mp hl).2 (mem_sdiff.mp hr).1
  obtain ⟨e,he⟩ := card_eq_one.mp ((card_union_of_disjoint d).trans h)
  have iff (f : E) : (¬ (K.left f ∈ s ↔ K.right f ∈ t)) ↔ f = e := by
    rw [← mem_singleton,← he]
    simp only [l,r,mem_union,mem_sdiff,mem_hit]
    tauto
  exact ⟨e,(iff e).mpr rfl, fun f => (iff f).mp⟩

omit [Fintype E] in
theorem internal_crossing [Fintype A] [Fintype B] (hc : K.Connected)
    {s u : Finset A} {t v : Finset B} (cut : K.SingleCut s t)
    {x : A} {y : B} (hx : x ∈ s) (hy : y ∈ t) (diff : ¬ (x ∈ u ↔ y ∈ v)) :
    ∃ f, K.left f ∈ s ∧ K.right f ∈ t ∧ ¬ (K.left f ∈ u ↔ K.right f ∈ v) := by
  classical
  obtain ⟨e,he,uniq⟩ := cut
  let z : Prop := (K.left e ∈ s ∧ K.left e ∈ u) ∨ (K.right e ∈ t ∧ K.right e ∈ v)
  by_contra! bad
  have same : ∀ f, K.left f ∈ s.filter (fun a => ¬ (a ∈ u ↔ z)) ↔
      K.right f ∈ t.filter (fun b => ¬ (b ∈ v ↔ z)) := by
    intro f
    simp only [mem_filter]
    by_cases cf : K.left f ∈ s ↔ K.right f ∈ t
    · by_cases l : K.left f ∈ s
      · have r := cf.mp l
        simp [l,r,bad f l r]
      · simp [l,mt cf.mpr l]
    · have fe := uniq f cf
      subst f
      unfold z
      tauto
  have eq := hc _ _ same x y
  simp only [mem_filter,hx,hy,true_and] at eq
  exact diff (by tauto)

theorem mixed_unique [Fintype A] [Fintype B] (hc : K.Connected)
    {i j k m : I} (h : K.MixedAt i j) (h' : K.MixedAt k m) : i = k ∧ j = m := by
  classical
  obtain ⟨s,t,hl,hr,c⟩ := h
  obtain ⟨u,v,hu,hv,c'⟩ := h'
  have cut := K.single_cut s t c
  have other := K.single_cut u v c'
  have back : K.SingleCut sᶜ tᶜ := by
    have dual (e : E) : (¬ (K.left e ∈ sᶜ ↔ K.right e ∈ tᶜ)) ↔
        ¬ (K.left e ∈ s ↔ K.right e ∈ t) := by
      simp only [mem_compl]
      tauto
    unfold SingleCut
    simp_rw [dual]
    exact cut
  have third : ∀ a b : I, ∃ c : I, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨w,wi,wk⟩ := third i k
  obtain ⟨z,zj,zm⟩ := third j m
  have contra (a b : I) (ha : a ≠ i) (hb : b ≠ j)
      (d1 : ¬ (a ≠ k ↔ j = m)) (d2 : ¬ (i ≠ k ↔ b = m)) : False := by
    obtain ⟨e,l,_,ce⟩ := K.internal_crossing (u := u) (v := v) hc cut
      ((hl a).mpr ha) ((hr j).mpr rfl) (by rw [hu,hv]; exact d1)
    obtain ⟨f,r,_,cf⟩ := K.internal_crossing (u := u) (v := v) hc back
      (x := K.l i) (y := K.r b) (by simp [hl]) (by simp [hr,hb])
      (by rw [hu,hv]; exact d2)
    have ef := other.unique ce cf
    exact (mem_compl.mp r) (ef ▸ l)
  by_cases eq : i = k
  · refine ⟨eq,?_⟩
    by_contra ne
    exact contra w m wi (Ne.symm ne) (by simp [wk,ne]) (by simp [eq])
  by_cases je : j = m
  · exact (contra k z (Ne.symm eq) zj (by simp [je]) (by simp [eq,zm])).elim
  exact (contra w z wi zj (by simp [wk,je]) (by simp [eq,zm])).elim

end TwoStars.Pole
