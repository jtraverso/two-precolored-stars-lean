/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import StarBoundary.PairPaint
public import StarBoundary.RedBlue

@[expose] public section

namespace TwoStars.Palette
open Finset GalvinMultigraph
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (a b : E → V)

noncomputable def pal (c : E → Paint) (v : V) := (incident a b univ v).image c

omit [Fintype V] in
theorem distinct_mix (S : Finset E) (f g : E → Bit) (p q : V → Bit)
    (W : Finset V) (x y : V) (U : Finset V)
    (rest : ∀ v ∈ W, v ≠ x → v ≠ y → v ∈ U)
    (shape : ∀ v ∈ W,
      ((incident a b S v).Nonempty ↔ v ≠ y) ∧ ((incident a b Sᶜ v).Nonempty ↔ v ≠ x))
    (pq : Pairing U p q)
    (red : ∀ v ∈ U, ∀ e ∈ incident a b S v, f e = p v)
    (blue : ∀ v ∈ U, ∀ e ∈ incident a b Sᶜ v, g e = q v) :
    Set.InjOn (pal a b (fun i => if i ∈ S then .inl (f i) else .inr (g i))) W := by
  let c : E → Paint := fun i => if i ∈ S then .inl (f i) else .inr (g i)
  have r (v t) : Sum.inl t ∈ pal a b c v ↔ ∃ i ∈ incident a b S v, f i = t := by
    simp only [pal,mem_image,incident,mem_filter,mem_univ,true_and,c]
    constructor
    · rintro ⟨i,m,h⟩
      split at h
      · exact ⟨i,⟨by assumption,m⟩,Sum.inl.inj h⟩
      contradiction
    · rintro ⟨i,⟨hi,m⟩,rfl⟩; exact ⟨i,m,by simp [hi]⟩
  have s (v t) : Sum.inr t ∈ pal a b c v ↔ ∃ i ∈ incident a b Sᶜ v, g i = t := by
    simp only [pal,mem_image,incident,mem_filter,mem_univ,true_and,mem_compl,c]
    constructor
    · rintro ⟨i,m,h⟩
      split at h
      · contradiction
      exact ⟨i,⟨by assumption,m⟩,Sum.inr.inj h⟩
    · rintro ⟨i,⟨hi,m⟩,rfl⟩; exact ⟨i,m,by simp [hi]⟩
  have R (v) (h : v ∈ W) : v ≠ y ↔ ∃ t, Sum.inl t ∈ pal a b c v := by
    rw [← (shape v h).1]
    simp only [r,Finset.Nonempty]
    exact ⟨fun ⟨i,m⟩ => ⟨_,i,m,rfl⟩,fun ⟨_,i,m,_⟩ => ⟨i,m⟩⟩
  have B (v) (h : v ∈ W) : v ≠ x ↔ ∃ t, Sum.inr t ∈ pal a b c v := by
    rw [← (shape v h).2]
    simp only [s,Finset.Nonempty]
    exact ⟨fun ⟨i,m⟩ => ⟨_,i,m,rfl⟩,fun ⟨_,i,m,_⟩ => ⟨i,m⟩⟩
  intro u hu v hv eq
  change pal a b c u = pal a b c v at eq
  have X : u ≠ x ↔ v ≠ x := by rw [B u hu,B v hv,eq]
  have Y : u ≠ y ↔ v ≠ y := by rw [R u hu,R v hv,eq]
  by_cases ux : u = x
  · exact ux.trans (of_not_not (mt X.mpr (not_not.mpr ux))).symm
  by_cases uy : u = y
  · exact uy.trans (of_not_not (mt Y.mpr (not_not.mpr uy))).symm
  have l := rest u hu ux uy
  have k := rest v hv (X.mp ux) (Y.mp uy)
  apply pq _ l _ k
  · obtain ⟨t,m⟩ := (R u hu).mp uy
    obtain ⟨i,hi,e⟩ := (r u t).mp m
    rw [eq] at m
    obtain ⟨j,hj,d⟩ := (r v t).mp m
    exact (red u l i hi).symm.trans (e.trans (d.symm.trans (red v k j hj)))
  · obtain ⟨t,m⟩ := (B u hu).mp ux
    obtain ⟨i,hi,e⟩ := (s u t).mp m
    rw [eq] at m
    obtain ⟨j,hj,d⟩ := (s v t).mp m
    exact (blue u l i hi).symm.trans (e.trans (d.symm.trans (blue v k j hj)))

theorem construct (W : Finset V) (h : Profile a b W) (size : W.card = 6) (conn : Linked a b)
    (L : Finset V) (l : ∀ i, a i ∈ L) (r : ∀ i, b i ∉ L) (odd : Fintype.card V % 2 = 1) :
    ∃ c : E → Paint, Proper a b c ∧ Set.InjOn (pal a b c) W := by
  obtain ⟨x,hx,y,hy,n,same,side⟩ := choose_four size L (side_even a b h size L l r odd)
  let U := (W.erase x).erase y
  have card : U.card = 4 := by
    unfold U; rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,hy⟩),card_erase_of_mem hx,size]
  have m : (∀ i, a i ∉ U) ∨ (∀ i, b i ∉ U) :=
    side.elim (fun t => .inr fun i hi => r i (t hi)) (fun t => .inl fun i hi => t _ hi (l i))
  obtain ⟨S,hs⟩ := split_degree a b h conn L l r hx hy n same
  have D (v) : (incident a b S v).card ≤ 2 ∧ (incident a b Sᶜ v).card ≤ 2 := by
    rw [(hs v).1,(hs v).2]; split_ifs <;> decide
  have one (v) (hv : v ∈ U) :
      (incident a b S v).card = 1 ∧ (incident a b Sᶜ v).card = 1 := by
    simp only [U,mem_erase] at hv
    simp [(hs v).1,(hs v).2,hv.1,hv.2.1,hv.2.2]
  obtain ⟨p,q,hp⟩ := pair_up card
  obtain ⟨f,t,pt,pr,red⟩ := paint_pairs hp (fun v => (D v).1) (fun v hv => (one v hv).1) m
  obtain ⟨g,u,tu,pb,blue⟩ := paint_pairs (show Pairing U t p from
    fun i hi j hj e z => pt i hi j hj z e) (fun v => (D v).2) (fun v hv => (one v hv).2) m
  refine ⟨_,?_,distinct_mix a b S f g t u W x y U ?_ ?_ tu red blue⟩
  · intro i j ne meet
    by_cases s : i ∈ S <;> by_cases z : j ∈ S <;> simp [s,z]
    · exact pr i s j z ne meet
    · exact pb i (mem_compl.mpr s) j (mem_compl.mpr z) ne meet
  · exact fun v hv vx vy => mem_erase.mpr ⟨vy,mem_erase.mpr ⟨vx,hv⟩⟩
  · intro v hv
    rw [← card_pos,← card_pos,(hs v).1,(hs v).2]
    by_cases e : v = x
    · simp [e,n]
    by_cases d : v = y
    · simp [d,n.symm]
    simp [e,d,hv]
end TwoStars.Palette
