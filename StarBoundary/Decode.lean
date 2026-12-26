/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Interface

@[expose] public section

namespace TwoStars.Switch
open TwoStars.Paths CutWord
variable {A B E : Type*} {t p : Nat}

theorem order_perm : ∀ a b : Color, a ≠ b →
    [a.val,b.val,(rest a.val b.val)[0]!, (rest a.val b.val)[1]!].Perm [0,1,2,3] := by
  decide +kernel

theorem digits_permuted (a b : Color) (ne : a ≠ b) (f : Nat → Nat) :
    [f a.val,f b.val,f (rest a.val b.val)[0]!, f (rest a.val b.val)[1]!].Perm (classes f) :=
  (order_perm a b ne).map f

theorem unpack (a b : Color) (ne : a ≠ b) (u v : CutWord t p) (ht : t ≤ 3)
    (h : packed a.val b.val (bucket t p u.word) = key t p v.word) :
    ∃ σ : Equiv.Perm Color, ∀ i : Color,
      bits u.o i.val = bits v.o (σ i).val ∧ u.l.count i.val = v.l.count (σ i).val ∧
      u.r.count i.val = v.r.count (σ i).val := by
  have q := digits_permuted a b ne (bucket t p u.word)
  have e := q.symm.trans (encode_perm (fun j hj => u.small ht j (q.mem_iff.mp hj)) (v.small ht) h)
  obtain ⟨σ,hs⟩ := rename_four _ _ e
  exact ⟨σ,fun i => u.recover v ht _ _ (hs i)⟩

structure Marking (E : Type*) (t p : Nat) where
  old : List E
  left : List E
  right : List E
  ho : old.length = 6-p
  hl : left.length = t
  hr : right.length = t-p

namespace Marking
variable (m : Marking E t p)
def ports := m.old ++ m.left ++ m.right

def read (c : E → Color) : CutWord t p :=
  ⟨m.old.map (fun e => (c e).val),m.left.map (fun e => (c e).val),
   m.right.map (fun e => (c e).val), by simp [m.ho],by simp [m.hl],by simp [m.hr]⟩

def Weights (w : E → Nat) :=
  ∀ x ∈ m.ports.zipIdx, w x.1 = weight t p x.2

theorem sum_charge (w : E → Nat) (c : E → Color) (i : Nat) (l : List E) (j v : Nat)
    (hw : ∀ x ∈ l.zipIdx j, w x.1 = weight t p x.2) :
    charge t p i v j (l.map (fun e => (c e).val)) = v + mass w l c i := by
  induction l generalizing v j with
  | nil => simp [charge,mass]
  | cons e l ih =>
    have h := hw (e,j) (by simp)
    have b : ∀ x ∈ l.zipIdx (j+1), w x.1 = weight t p x.2 :=
      fun x hx => hw x (by simp [hx])
    simp only [List.map_cons,charge,List.zipIdx_cons,List.foldl_cons]
    rw [← charge,ih _ _ b]
    change w e = weight t p j at h
    simp only [mass,List.map_cons,List.sum_cons,h,beq_iff_eq]
    split <;> omega

theorem read_mass (w : E → Nat) (hw : m.Weights w) (c : E → Color) :
    mass w m.ports c = bucket t p (m.read c).word := by
  funext i
  have e := sum_charge w c i m.ports 0 0 hw
  rw [Nat.zero_add] at e
  rw [← e]
  simp only [ports,List.map_append,read,CutWord.word]
  rfl

/-- The graph produced by switching has the required original positions and
cut multisets up to a single permutation of the four colors. -/
theorem decode_key {l : E → Option A} {r : E → Option B} {w : E → Nat}
    (hw : m.Weights w) (ht : t ≤ 3) (v : CutWord t p)
    (h : GraphKey l r m.ports w (key t p v.word)) :
    ∃ c : E → Color, Full l c ∧ Full r c ∧ ∃ σ : Equiv.Perm Color, ∀ i : Color,
      bits (m.read c).o i.val = bits v.o (σ i).val ∧
      (m.read c).l.count i.val = v.l.count (σ i).val ∧
      (m.read c).r.count i.val = v.r.count (σ i).val := by
  obtain ⟨c,hl,hr,a,b,ne,e⟩ := h
  rw [m.read_mass w hw c] at e
  exact ⟨c,hl,hr,unpack a b ne (m.read c) v ht e⟩

theorem marked_lift [Finite E] {l : E → Option A} {r : E → Option B} {w : E → Nat}
    (ht : t = 2 ∨ t = 3) (hp : p = 0 ∨ p = 1) (hw : m.Weights w)
    (hr : Readable l r m.ports w t p)
    (h : ∃ z ∈ targets t p, GraphKey l r m.ports w (key t p z)) :
    ∃ v : CutWord t p, v.word ∈ targets t p ∧ Restores t p v.word ∧
      ∃ c : E → Color, Full l c ∧ Full r c ∧ ∃ σ : Equiv.Perm Color, ∀ i : Color,
        bits (m.read c).o i.val = bits v.o (σ i).val ∧
        (m.read c).l.count i.val = v.l.count (σ i).val ∧
        (m.read c).r.count i.val = v.r.count (σ i).val := by
  obtain ⟨z,hz,k,good⟩ := graph_lift l r m.ports w ht hp hr h
  have len : z.length = 6-p+t+(t-p) := eq_of_beq (List.all_eq_true.mp (target_size ht hp) z hz)
  obtain ⟨v,rfl⟩ := split_word len
  exact ⟨v,hz,good,m.decode_key hw (by omega) v k⟩

end Marking
end TwoStars.Switch
