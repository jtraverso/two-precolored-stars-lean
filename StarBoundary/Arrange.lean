/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Decode

@[expose] public section

namespace TwoStars.Switch.Marking
open TwoStars.Paths
variable {A B E : Type*} {t p : Nat}

theorem full_rename {l : E → Option A} {c : E → Color} (h : Full l c) (σ : Equiv.Perm Color) :
    Full l (σ ∘ c) := by
  intro v i
  simpa only [Function.comp_apply,Equiv.eq_symm_apply] using h v (σ.symm i)

def labels (c : E → Color) (l : List E) := l.map (fun e => (c e).val)

theorem old_match (σ : Equiv.Perm Color) (c : E → Color) (l : List E) (y : Word)
    (len : l.length = y.length)
    (h : ∀ i : Color, bits (labels c l) i.val = bits y (σ i).val) :
    labels (σ ∘ c) l = y := by
  induction l generalizing y with
  | nil => simp [labels,← List.length_eq_zero_iff,len.symm] at *
  | cons x l ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      simp only [bits,labels,List.map_cons,List.cons.injEq] at h
      have eq := (h (c x)).1
      simp at eq
      exact congrArg₂ List.cons eq.symm (ih y (by simpa using len) (fun i => (h i).2))

theorem label_count (σ : Equiv.Perm Color) (c : E → Color) (l : List E) (i : Color) :
    (labels (σ ∘ c) l).count (σ i).val = (labels c l).count i.val := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [labels,List.map_cons,List.count_cons,Function.comp_apply,beq_iff_eq,
      Fin.val_inj,EmbeddingLike.apply_eq_iff_eq] at *
    rw [ih]

theorem reorder {X Y : Type*} (f : X → Y) {a b : List Y} (h : a.Perm b)
    (l : List X) (ha : l.map f = a) : ∃ r, l.Perm r ∧ r.map f = b := by
  induction h generalizing l with
  | nil => exact ⟨l,.refl _,ha⟩
  | cons x h ih =>
    cases l with
    | nil => simp at ha
    | cons e l =>
      obtain ⟨a,b⟩ := List.cons.inj ha
      obtain ⟨r,hr,e'⟩ := ih l b
      exact ⟨e::r,hr.cons _,congrArg₂ List.cons a e'⟩
  | swap x y s =>
    match l with
    | [] | [_] => simp at ha
    | e::d::l =>
      simp only [List.map_cons,List.cons.injEq] at ha
      exact ⟨d::e::l,.swap _ _ _,by simp [ha]⟩
  | trans _ _ ih jh =>
    obtain ⟨r,hr,e⟩ := ih l ha
    obtain ⟨s,hs,e'⟩ := jh r e
    exact ⟨s,hr.trans hs,e'⟩

theorem cut_match (σ : Equiv.Perm Color) (c : E → Color) (l : List E) (y : Word)
    (small : ∀ i ∈ y, i < 4)
    (h : ∀ i : Color, (labels c l).count i.val = y.count (σ i).val) :
    ∃ r, l.Perm r ∧ labels (σ ∘ c) r = y := by
  have perm : (labels (σ ∘ c) l).Perm y := by
    apply List.perm_iff_count.mpr
    intro j
    by_cases hj : j < 4
    · obtain ⟨i,e⟩ := σ.surjective ⟨j,hj⟩
      simpa only [e] using (label_count σ c l i).trans (h i)
    · have ny : j ∉ y := fun hy => hj (small j hy)
      have nl : j ∉ labels (σ ∘ c) l := by
        intro m
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
        exact hj (σ (c e)).isLt
      simp [List.count_eq_zero_of_not_mem ny,List.count_eq_zero_of_not_mem nl]
  exact reorder _ perm l rfl

variable (m : Marking E t p)

def Display (l : E → Option A) (r : E → Option B) (v : CutWord t p) :=
  ∃ c : E → Color, Full l c ∧ Full r c ∧
  ∃ xs ys : List E, m.left.Perm xs ∧ m.right.Perm ys ∧
    labels c m.old = v.o ∧ labels c xs = v.l ∧ labels c ys = v.r

theorem arrange_key {l : E → Option A} {r : E → Option B} {w : E → Nat}
    (hw : m.Weights w) (ht : t ≤ 3) (v : CutWord t p)
    (ok : ∀ i ∈ v.word, i < 4)
    (h : GraphKey l r m.ports w (key t p v.word)) : m.Display l r v := by
  obtain ⟨c,hl,hr,σ,hs⟩ := m.decode_key hw ht v h
  obtain ⟨xs,hx,ex⟩ := cut_match σ c m.left v.l
    (fun i hi => ok i (by simp [CutWord.word,hi])) (fun i => (hs i).2.1)
  obtain ⟨ys,hy,ey⟩ := cut_match σ c m.right v.r
    (fun i hi => ok i (by simp [CutWord.word,hi])) (fun i => (hs i).2.2)
  exact ⟨σ ∘ c,full_rename hl σ,full_rename hr σ,xs,ys,hx,hy,
    old_match σ c m.old v.o (m.ho.trans v.ho.symm) (fun i => (hs i).1),ex,ey⟩

set_option maxHeartbeats 3000000 in
theorem target_colors (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1) :
    (targets t p).all (fun z => z.all (· < 4)) = true := by
  rcases ht with rfl|rfl <;> rcases hp with rfl|rfl <;> decide +kernel

theorem display_lift [Finite E] {l : E → Option A} {r : E → Option B} {w : E → Nat}
    (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1) (hw : m.Weights w)
    (hr : Readable l r m.ports w t p)
    (h : ∃ z ∈ targets t p, GraphKey l r m.ports w (key t p z)) :
    ∃ v : CutWord t p, v.word ∈ targets t p ∧ Restores t p v.word ∧ m.Display l r v := by
  obtain ⟨z,hz,k,good⟩ := graph_lift l r m.ports w ht hp hr h
  have len : z.length = 6-p+t+(t-p) := eq_of_beq (List.all_eq_true.mp (target_size ht hp) z hz)
  obtain ⟨v,rfl⟩ := split_word len
  have ok := List.all_eq_true.mp (target_colors ht hp) v.word hz
  refine ⟨v,hz,good,m.arrange_key hw (by omega) v ?_ k⟩
  simpa using ok

end TwoStars.Switch.Marking
