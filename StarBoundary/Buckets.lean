/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.Encoding

@[expose] public section

namespace TwoStars.Switch

def bits (w : Word) (a : Nat) := w.map (· == a)

def value : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2 * value bs

theorem value_lt (w : List Bool) : value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [value,Nat.pow_succ] <;> omega

theorem value_inj {u v : List Bool} (len : u.length = v.length)
    (e : value u = value v) : u = v := by
  induction u generalizing v with
  | nil => simpa using len.symm
  | cons b bs ih =>
    cases v with
    | nil => simp at len
    | cons d ds =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      cases b <;> cases d <;> simp [value] at e <;>
        first | omega | exact congrArg _ (ih len (by omega))

def charge (t p a v j : Nat) (w : Word) :=
  (w.zipIdx j).foldl (fun v z => if z.1 == a then v + weight t p z.2 else v) v

theorem old_charge (t p a v j : Nat) (w : Word) (len : j + w.length ≤ 6-p) :
    charge t p a v j w = v + 2^j * value (bits w a) := by
  induction w generalizing j v with
  | nil => simp [charge,bits,value]
  | cons b bs ih =>
    simp only [List.length_cons] at len
    have h : j < 6-p := by omega
    unfold charge
    rw [List.zipIdx_cons,List.foldl_cons]
    change charge t p a _ (j+1) bs = _
    rw [ih _ _ (by omega)]
    by_cases he : b = a
    · simp [bits,value,weight,h,he,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    · have e : (b == a) = false := by simpa using he
      simp [bits,value,e,Nat.pow_succ,Nat.mul_assoc]

theorem cut_charge (t p a v j k : Nat) (w : Word)
    (h : ∀ i, j ≤ i → i < j + w.length → weight t p i = k) :
    charge t p a v j w = v + k*w.count a := by
  induction w generalizing j v with
  | nil => simp [charge]
  | cons b bs ih =>
    simp only [List.length_cons] at h
    unfold charge
    rw [List.zipIdx_cons,List.foldl_cons]
    change charge t p a _ (j+1) bs = _
    rw [ih _ _ (by intro i hi lt; apply h <;> omega)]
    by_cases he : b = a <;> simp [he,h j (by omega) (by omega),Nat.mul_add]
    omega

theorem split_bucket (t p a : Nat) (o l r : Word) (ho : o.length = 6-p) (hl : l.length = t) :
    bucket t p (o ++ l ++ r) a = value (bits o a) + 64*l.count a + 256*r.count a := by
  unfold bucket
  rw [List.zipIdx_append,List.zipIdx_append,List.foldl_append,List.foldl_append]
  change charge t p a (charge t p a (charge t p a 0 0 o) _ l) _ r = _
  rw [old_charge _ _ _ _ _ o (by omega)]
  rw [cut_charge _ _ _ _ _ 64 l (by intro i h k; unfold weight; split_ifs <;> omega)]
  rw [cut_charge _ _ _ _ _ 256 r (by intro i h k; simp only [List.length_append] at h; unfold weight; split_ifs <;> omega)]
  simp

structure CutWord (t p : Nat) where
  o : Word
  l : Word
  r : Word
  ho : o.length = 6-p
  hl : l.length = t
  hr : r.length = t-p

namespace CutWord

variable {t p : Nat} (u : CutWord t p)

def word := u.o ++ u.l ++ u.r

def classes (f : Nat → Nat) := [f 0,f 1,f 2,f 3]

theorem digit_bounds (ht : t ≤ 3) (a : Nat) :
    value (bits u.o a) < 64 ∧ u.l.count a < 4 ∧ u.r.count a < 4 := by
  have ho := value_lt (bits u.o a)
  rw [show (bits u.o a).length = 6-p by simp [bits,u.ho]] at ho
  have b : 2^(6-p) ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
  have l := List.count_le_length (a := a) (l := u.l)
  have r := List.count_le_length (a := a) (l := u.r)
  rw [u.hl] at l
  rw [u.hr] at r
  omega

theorem small (ht : t ≤ 3) : ∀ i ∈ classes (bucket t p u.word), i < 1024 := by
  have bound (a : Nat) : bucket t p u.word a < 1024 := by
    unfold word
    rw [split_bucket t p a _ _ _ u.ho u.hl]
    have h := u.digit_bounds ht a
    omega
  simp only [classes,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨bound 0,bound 1,bound 2,bound 3⟩

theorem key_perm (v : CutWord t p) (ht : t ≤ 3)
    (h : key t p u.word = key t p v.word) :
    (classes (bucket t p u.word)).Perm (classes (bucket t p v.word)) :=
  encode_perm (u.small ht) (v.small ht) h

theorem recover (v : CutWord t p) (ht : t ≤ 3) (a b : Nat)
    (h : bucket t p u.word a = bucket t p v.word b) :
    bits u.o a = bits v.o b ∧ u.l.count a = v.l.count b ∧ u.r.count a = v.r.count b := by
  unfold word at h
  rw [split_bucket _ _ _ _ _ _ u.ho u.hl,split_bucket _ _ _ _ _ _ v.ho v.hl] at h
  have x := u.digit_bounds ht a
  have y := v.digit_bounds ht b
  exact ⟨value_inj (by simp [bits,u.ho,v.ho]) (by omega),by omega,by omega⟩

end CutWord
end TwoStars.Switch
