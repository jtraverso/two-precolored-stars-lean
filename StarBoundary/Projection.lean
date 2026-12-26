/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Compact

@[expose] public section

namespace TwoStars.Pole.Choice
open TwoStars.Switch TwoStars.Switch.Marking TwoStars.Paths
open scoped Classical
variable {A B E : Type*} [Fintype E] {K : Pole A B E} {o : Order} (s : K.Choice o)
variable {f : s.H → s.H}

theorem paired_tail (q : s.marking.Pairing f) (j : Fin (s.t-s.p)) :
    f (newL (s.tail j)) = newR j := by
  have eq := q.pair
  have ht : j.val < ((s.marking.left.drop s.p).map f).length := by simp [s.marking.hl]
  have z := List.getElem_of_eq eq ht
  simpa [marking, slots,tail,Nat.add_comm] using z

theorem project_b (q : s.marking.Pairing f) (i : s.H) :
    s.small.b (s.project i) = s.chart.right (f i) := by
  rcases i with d|((j|k)|(u|v))
  · rw [q.fixed _ (fun h => by have := List.mem_of_mem_drop h; simp [marking,slots,newL] at this)
        (by simp [marking,slots,newR])]
    rfl
  · rw [q.fixed _ (fun h => by have := List.mem_of_mem_drop h; simp [marking,slots,newL] at this)
        (by simp [marking,slots,newR])]
    rfl
  · rw [q.fixed _ (fun h => by have := List.mem_of_mem_drop h; simp [marking,slots,newL] at this)
        (by simp [marking,slots,newR])]
    rfl
  · change _ = s.chart.right (f (newL u))
    by_cases h : u.val < s.p
    · have a : newL u ∈ s.marking.left.take s.p := by
        apply List.mem_iff_getElem.mpr
        exact ⟨u.val,by simp [s.marking.hl,h],by simp [marking,slots]⟩
      have nod := (List.nodup_append.mp (List.nodup_append.mp s.layout.all.1).1).2.1
      have dis := (List.nodup_append.mp (show (s.marking.left.take s.p ++
          s.marking.left.drop s.p).Nodup by simpa using nod)).2.2
      rw [q.fixed _ (fun he => dis _ a _ he rfl) (by simp [marking,slots,newL,newR])]
      simp [project,newL,h,lStar,b,Ends.right]
    · let j : Fin (s.t-s.p) := ⟨u.val-s.p,by omega⟩
      have he : s.tail j = u := Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt h))
      rw [← he,s.paired_tail q]
      simp [project,tail,b,small,newR,Ends.right]
  · change _ = s.chart.right (f (newR v))
    rw [← s.paired_tail q v,q.inv]
    rfl

theorem small_connected (q : s.marking.Pairing f)
    (hc : connected s.chart.left (s.chart.right ∘ f)) : s.small.Connected := by
  intro a b same x y
  obtain ⟨z,L,R⟩ := hc (fun u => decide (u ∈ a)) (fun v => decide (v ∈ b)) (by
    intro e u v hu hv
    have l := (s.project_a e).trans hu
    have r := (s.project_b q e).trans hv
    cases he : s.project e with
    | inl d =>
      rw [he] at l r
      have lu : s.small.left d = u := Option.some.inj l
      have rv : s.small.right d = v := Option.some.inj r
      simp [← lu,← rv,same d]
    | inr i =>
      rw [he] at l r
      rcases i with (_|i)|j <;> simp [Pole.a,Pole.b] at l r)
  simpa using (L x).trans (R y).symm

end TwoStars.Pole.Choice
