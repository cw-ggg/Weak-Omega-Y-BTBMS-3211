import R5ZChainBillStop

/-! 最早按份不够支付的普通列以前，旧词仍足以覆盖。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open R5TriProbe (R)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open TBMS.Native (Column)
open Ordinal
noncomputable section
variable {T U : Table} {r a p j i n d f : ℕ} {g : Addr} {q : T.Peak p g a}
  {c : Column} {z x t s : Cut} {α : Ordinal.{0}}

theorem Surface.first (b : Surface i j T p c α z r q) (bad : R z < wt 4 T) :
    ∃ n, (∀ k ≤ n, wt 4 (term q k) ≤ R (child z (k+1))) ∧ R (child z (n+2)) < wt 4 (term q (n+1)) := by
  classical
  obtain ⟨w,_,_,h⟩ := b.cross bad
  have m : ∃ k, R (child z (k+1)) < wt 4 (term q k) := ⟨_,h _⟩
  have u := Nat.find_spec m
  have p : Nat.find m ≠ 0 := by intro e;rw [e] at u;exact u.not_ge b.old
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero p
  rw [e] at u
  exact ⟨n,fun k l => le_of_not_gt (Nat.find_min m (by omega)),u⟩

abbrev activeRoot (r a p n : ℕ) := if r = a then border p a n else r

theorem Surface.entry (b : Surface i j T p c α z r q) (n : ℕ) :
    let h := activeRoot r a p n
    let d := cutoff r a p n
    4 ≤ h ∧ h < d ∧ d ≤ (term q (n+1)).n ∧ Grove h (term q (n+1)) ∧
      (h+1 < d → d < (term q (n+1)).n → (term q (n+1)).Peak d (bare h 1) h) ∧
      (h+1 < d → (term q (n+1)).take d = term q n) := by
  have l := b.left
  have v := q.left
  have f := border_ge p a n
  have w := border_strict q.left (Nat.lt_succ_self n)
  rcases b.root.eq_or_lt with e|e
  · obtain ⟨_,o,_⟩ := b.restart e (n+1)
    subst a;rw [next_root v] at o
    simp only [activeRoot,cutoff,↓reduceIte,term_n]
    exact ⟨by omega,by omega,w,o,by omega,by omega⟩
  obtain ⟨_,_,_,_,y⟩ := b.back e
  simp only [activeRoot,cutoff,if_neg e.ne,add_zero]
  have k := renewed q e (b.control e) b.low.2.le (n+1)
  rw [next_root v] at k
  exact ⟨l,by omega,by rw [term_n];exact w.le,(y _).1,fun _ _ => k,fun _ => term_head q n⟩

theorem Surface.outside (b : Surface i j T p c α z r q) (l : 0 < j) (bad : R z < wt 4 T) :
    ∃ n U d y u, (∀ k ≤ n, wt 4 (term q k) ≤ R (child z (k+1))) ∧
      Stop (activeRoot r a p n) (cutoff r a p n) U (child z (n+1)) d (j+1+(n+1)) y u ∧
      Reach (cutoff r a p n) U (term q (n+1)) ∧ R u ≤ R (child z (n+2)) := by
  obtain ⟨n,v,k⟩ := b.first bad
  obtain ⟨_,_,_,h⟩ := b.slots l
  obtain ⟨m,f,w,g,e,a⟩ := b.entry n
  obtain ⟨U,y,u,i,j,r⟩ := stop (h n) m f w g e (fun h => by rw [a h];exact v n le_rfl) k
  exact ⟨_,_,_,_,_,v,i,j,r⟩
end
end R5ZChainBill
