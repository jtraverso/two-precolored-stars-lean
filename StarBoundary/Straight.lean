/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Pure

@[expose] public section

namespace TwoStars.Pole
open GalvinMultigraph Finset TwoStars.Paths
open scoped Classical
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] (K : Pole A B E)

theorem pure_all (ha : Four K.a) (hb : Four K.b)
    (s : Finset A) (t : Finset B) (L : ∀ i, K.l i ∈ s) (R : ∀ j, K.r j ∉ t)
    (cut : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 1)
    (p : Order) : K.Realizes p := by
  obtain ⟨c,_,hc⟩ := galvin_of_degree_bound K.a K.b 4
    (fun x => (ha x).le) (fun y => (hb y).le) (fun _ => (univ : Finset Color)) (by simp)
  obtain ⟨hl,hr⟩ := K.stars hc
  let P := (Equiv.ofBijective (act p) ⟨fun _ _ => (acts_bijectively p).1 _ _,(acts_bijectively p).2⟩).optionCongr
  let g := Equiv.ofBijective _ hl
  let k := Equiv.ofBijective _ hr
  let σ := g.symm.trans (P.trans k)
  have matchcol (i : Option I) : σ (c (lStar i)) = c (rStar (i.map (act p))) := by
    change k (P (g.symm (g i))) = _
    rw [g.symm_apply_apply]
    rfl
  have fix : σ (c (lStar none)) = c (lStar none) := matchcol none
  let f (x : Option A) : Equiv.Perm Color := if x ∈ s.image some then σ else Equiv.refl _
  let j (y : Option B) : Equiv.Perm Color := if y ∈ insert none (t.image some) then σ else Equiv.refl _
  have compat (e : Edges E) : f (K.a e) (c e) = j (K.b e) (c e) := by
    rcases e with d|((_|i)|i)
    · by_cases h : K.left d ∈ s ↔ K.right d ∈ t
      · simp [f,j,a,b,h]
      · have z := K.bridge_spare ha hb s t L R cut c hc d h
        simp only [z]
        unfold f j
        split <;> split <;> simp [fix]
    · simpa [f,j,a,b,lStar] using fix.symm
    · simp [f,j,a,b,L]
    · simp [f,j,a,b,R]
  refine ⟨fun e => f (K.a e) (c e),?_,?_⟩
  · intro e d ne adj eq
    apply hc e d ne adj
    change f (K.a e) (c e) = f (K.a d) (c d) at eq
    rcases adj with h|h
    · rw [h] at eq
      exact (f _).injective eq
    · rw [compat,compat,h] at eq
      exact (j _).injective eq
  · intro i
    simpa [f,lStar,rStar,a,L] using matchcol (some i)

theorem pure_avoidance (ha : Four K.a) (hb : Four K.b)
    (s : Finset A) (t : Finset B) (L : ∀ i, K.l i ∈ s) (R : ∀ j, K.r j ∉ t)
    (cut : (hit K.left s \ hit K.right t).card + (hit K.right t \ hit K.left s).card = 1) :
    K.PairAvoidance := by
  intro p
  have other : ∀ p : Order, ∃ q : Order, ∀ i, act q i ≠ act p i := by decide +kernel
  obtain ⟨q,nq⟩ := other p
  obtain ⟨c,hc,hq⟩ := K.pure_all ha hb s t L R cut q
  refine ⟨c,hc,fun i h => nq i ?_⟩
  exact Option.some.inj ((K.stars hc).2.1 ((hq i).symm.trans h))

end TwoStars.Pole
