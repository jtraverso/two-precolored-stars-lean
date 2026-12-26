/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Reinsert

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
open scoped Classical
variable {E A B : Type*} {t p : Nat}

/-- Pair in list order. The order of the two lists can be chosen before
this construction, for example to join different components. -/
theorem link (xs ys : List E) (same : xs.length = ys.length) (nd : (xs ++ ys).Nodup) :
    ∃ f : E → E, Function.Involutive f ∧ xs.map f = ys ∧
      ∀ e, e ∉ xs → e ∉ ys → f e = e := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨id,fun _ => rfl,rfl,fun _ _ _ => rfl⟩
    | cons => simp at same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have d := (List.perm_middle.cons x).nodup_iff.mp nd
      simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at d
      obtain ⟨⟨ne,nx,ny⟩,⟨yx,yy⟩,h⟩ := d
      obtain ⟨f,inv,eq,out⟩ := ih ys (by simpa using same) h
      let g := fun e => if e = x then y else if e = y then x else f e
      have gx : g x = y := by simp [g]
      have gy : g y = x := by simp [g,Ne.symm ne]
      refine ⟨g,?_,?_,?_⟩
      · intro e
        by_cases ex : e = x
        · rw [ex,gx,gy]
        by_cases ey : e = y
        · rw [ey,gy,gx]
        have fx : f e ≠ x := fun he => ex (inv.injective (he.trans (out x nx ny).symm))
        have fy : f e ≠ y := fun he => ey (inv.injective (he.trans (out y yx yy).symm))
        simp [g,ex,ey,fx,fy,inv e]
      · rw [List.map_cons,gx,← eq]
        apply congrArg (List.cons y)
        apply List.map_congr_left
        intro e he
        have ex : e ≠ x := fun h => nx (h ▸ he)
        have ey : e ≠ y := fun h => yx (h ▸ he)
        simp [g,ex,ey]
      · intro e hx hy
        simp only [List.mem_cons,not_or] at hx hy
        simp [g,hx.1,hy.1,out e hx.2 hy.2]

theorem transport {r : E → Option B} {c : E → Color} {f : E → E} (inv : Function.Involutive f)
    (hr : Full (r ∘ f) c) : Full r (c ∘ f) := by
  intro u i
  obtain ⟨e,⟨he,hi⟩,one⟩ := hr u i
  refine ⟨f e,⟨he,by simp [inv e,hi]⟩,?_⟩
  rintro j ⟨hj,hc⟩
  have eq := one (f j) ⟨by simpa only [Function.comp_apply,inv j] using hj,hc⟩
  exact (inv j).symm.trans (congrArg f eq)

theorem full_agree {l : E → Option A} {c d : E → Color}
    (h : Full l c) (agree : ∀ e, l e ≠ none → d e = c e) : Full l d := by
  intro u i
  have he (e : E) : (l e = some u ∧ d e = i) ↔ l e = some u ∧ c e = i := by
    by_cases he : l e = some u
    · rw [agree e (by simp [he])]
    · simp [he]
  simp only [he]
  exact h u i

end TwoStars.Switch.Marking
