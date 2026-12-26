/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.OddCut

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
open scoped Classical
variable {A B E : Type*} {t p : Nat}

/-- Each nonconstant vertex cut needs at least three edge identifiers
to cover its crossing edges. Edges missing an endpoint do not cross. -/
def Strong (l : E → Option A) (r : E → Option B) : Prop :=
  ∀ a b, ¬ monochrome a b → ∀ S : List E,
    (∀ e x y, l e = some x → r e = some y → a x ≠ b y → e ∈ S) →
    3 ≤ S.length

theorem tag_length (u : E → Bool) (z : Bool) (xs : List E) :
    (xs.filter (fun e => u e == z)).length = (xs.map u).count z := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases h : u e = z <;> simp [h,ih]

variable {m : Marking E t p} {l : E → Option A} {r : E → Option B} {w : E → Nat}

theorem Layout.three_ends (d : m.Layout l r w) (h : Strong (m.putX l) (m.putY r)) :
    m.ThreeEnds l r := by
  intro a b same nc z
  let a' : Option A → Bool := fun x => (x.map a).getD (!z)
  let b' : Option B → Bool := fun x => (x.map b).getD (!z)
  have bad : ¬ monochrome a' b' := by
    rintro ⟨u,ha,hb⟩
    exact nc ⟨u,fun x => ha (some x),fun y => hb (some y)⟩
  let S := (m.left.filter (fun e => tag l a e == z) ++
    m.right.filter (fun e => tag r b e == z)).map (Sum.inl : E → E ⊕ Extra t p)
  have cross : ∀ e x y, m.putX l e = some x → m.putY r e = some y →
      a' x ≠ b' y → e ∈ S := by
    rintro (e|e) x y hx hy neq
    · by_cases he : e ∈ m.left
      · obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (d.left e he).2.2
        have out : e ∉ m.right := fun h => by have := (d.right e h).2.2; simp [hu] at this
        have ex : some u = x := by simpa [putX,attach,out,hu] using hx
        have ey : none = y := by simpa [putY,attach,he] using hy
        subst x; subst y
        have hit : a u = z := by cases z <;> simpa [a',b'] using neq
        simp [S,he,tag,hu,hit]
      by_cases hf : e ∈ m.right
      · obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (d.right e hf).2.1
        have ex : none = x := by simpa [putX,attach,hf] using hx
        have ey : some u = y := by simpa [putY,attach,he,hu] using hy
        subst x; subst y
        have hit : b u = z := by cases z <;> simpa [a',b'] using (Ne.symm neq)
        simp [S,hf,tag,hu,hit]
      cases hl : l e with
      | none => simp [putX,attach,hf,hl] at hx
      | some u =>
        cases hr : r e with
        | none => simp [putY,attach,he,hr] at hy
        | some v =>
          have ex : some u = x := by simpa [putX,attach,hf,hl] using hx
          have ey : some v = y := by simpa [putY,attach,he,hr] using hy
          subst x; subst y
          exact (neq (same e u v hl hr)).elim
    · cases e with
      | inl i => simp [putY,attach] at hy
      | inr i =>
        simp [putX,putY,attach] at hx hy
        subst x; subst y
        exact (neq rfl).elim
  simpa only [S,List.length_map,List.length_append,tag_length] using h a' b' bad S cross

theorem Layout.strong_step [Finite E] (d : m.Layout l r w)
    (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1)
    (h : Strong (m.putX l) (m.putY r))
    (smaller : ∀ f, m.Pairing f → connected l (r ∘ f) →
      ∃ c, Full l c ∧ Full (r ∘ f) c ∧ cyclic (labels c m.smallOriginals)) :
    ∃ g : E ⊕ Extra t p → Color,
      Full (m.putX l) g ∧ Full (m.putY r) g ∧ cyclic (labels g m.originals) :=
  d.connected_step ht hp (d.three_ends h) smaller

end TwoStars.Switch.Marking
