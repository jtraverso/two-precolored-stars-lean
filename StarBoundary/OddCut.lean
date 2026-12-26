/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Reduction

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
variable {A B E : Type*} {t p : Nat}

def monochrome (a : A → Bool) (b : B → Bool) : Prop :=
  ∃ z, (∀ x, a x = z) ∧ (∀ y, b y = z)

def respects (l : E → Option A) (r : E → Option B) (a : A → Bool) (b : B → Bool) :=
  ∀ e x y, l e = some x → r e = some y → a x = b y

def connected (l : E → Option A) (r : E → Option B) :=
  ∀ a b, respects l r a b → monochrome a b

def tag (l : E → Option A) (a : A → Bool) (e : E) := ((l e).map a).getD false

/-- Each nonempty shore of a separation in Q sent at least three ordinary
edges to the removed pair. The two lists count edge identifiers. -/
def ThreeEnds (m : Marking E t p) (l : E → Option A) (r : E → Option B) :=
  ∀ a b, respects l r a b → ¬ monochrome a b → ∀ z : Bool,
    3 ≤ (m.left.map (tag l a)).count z + (m.right.map (tag r b)).count z

theorem count_both (xs : List Bool) :
    xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp <;> omega

/-- If both shores have at least three cut positions, closing all but
the relocated position cannot leave the shores separated. -/
theorem odd_cut (xs ys : List Bool) (hx : xs.length = t) (hy : ys.length = t-p)
    (ht : t ≤ 3) (lower : ∀ z : Bool, 3 ≤ xs.count z + ys.count z)
    (eq : xs.drop p = ys) : False := by
  have a := count_both xs
  have b := count_both ys
  have u := lower true
  have v := lower false
  have zero : p = 0 := by omega
  rw [zero,List.drop_zero] at eq
  subst ys
  omega

variable {m : Marking E t p} {l : E → Option A} {r : E → Option B}
    {f : E → E} {w : E → Nat}

theorem Layout.connected_closure (d : m.Layout l r w) (q : m.Pairing f)
    (ht : t ≤ 3) (h : m.ThreeEnds l r) : connected l (r ∘ f) := by
  intro a b same
  by_contra bad
  have base : respects l r a b := by
    intro e x y hx hy
    have he : e ∉ m.left.drop p := fun he => by
      have := (d.left e (List.mem_of_mem_drop he)).2.1
      simp [hy] at this
    have hg : e ∉ m.right := fun he => by
      have := (d.right e he).2.2
      simp [hx] at this
    exact same e x y hx (by simp [q.fixed e he hg,hy])
  apply odd_cut _ _ (by simpa using m.hl : (m.left.map (tag l a)).length = t)
    (by simpa using m.hr : (m.right.map (tag r b)).length = t-p) ht (h a b base bad)
  rw [← List.map_drop,← q.pair,List.map_map]
  apply List.map_congr_left
  intro e he
  have hf : f e ∈ m.right := by rw [← q.pair]; exact List.mem_map_of_mem he
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp (d.left e (List.mem_of_mem_drop he)).2.2
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (d.right (f e) hf).2.1
  simpa [tag,hx,hy] using same e x y hx hy

theorem Layout.connected_step [Finite E] (d : m.Layout l r w)
    (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1) (h : m.ThreeEnds l r)
    (smaller : ∀ f, m.Pairing f → connected l (r ∘ f) →
      ∃ c, Full l c ∧ Full (r ∘ f) c ∧ cyclic (labels c m.smallOriginals)) :
    ∃ g : E ⊕ Extra t p → Color,
      Full (m.putX l) g ∧ Full (m.putY r) g ∧ cyclic (labels g m.originals) := by
  obtain ⟨f,q⟩ := d.pairing
  obtain ⟨c,hl,hr,cy⟩ := smaller f q (d.connected_closure q (by omega) h)
  exact d.reduce ht hp q c hl hr cy

end TwoStars.Switch.Marking
