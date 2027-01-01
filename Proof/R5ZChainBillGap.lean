import R5ZChainBillRoll

/-! 任意超价在本表以下、同一个普通预算内必有一处单列超价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open TBMS.Native (Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
noncomputable section
variable {T U V : Table} {r p j n i : ℕ} {x y z t : Cut} {c : Column} {α β : Ordinal.{0}}

structure Gap (i j : ℕ) (T : Table) (r : ℕ) (c : Column) (α : Ordinal.{0}) (z : Cut) : Prop where
  book : Book i j T r c α
  moved : 4 < r
  bareHead : code z = blank j c
  small : R z < cap j
  path : Reach 4 T (Blocks.B 0 (i+1))
  over : R z < wt 4 T

def Missing (i j : ℕ) := ∃ T r c α z, Gap i j T r c α z

theorem find (h : rho (row 0 i) < R (child C j)) (b : Active i j T r c α x z)
    (over : R z < wt 4 T) : ∃ U s d β t, Gap i j U s d β t ∧ Reach 4 U T ∧ R t ≤ R z ∧
      ∀ W, Edge 4 W U → Solvent i j (R t) W := by
  induction T using (R5Series.wf 4).induction generalizing r c α x z with
  | h T ih =>
    by_cases k : ∀ W, Edge 4 W T → Solvent i j (R z) W
    · have l := b.grove.width
      obtain w|w := l.eq_or_lt
      · have u := b.head;rw [take_long w.ge] at u
        rcases u.bounds.1.eq_or_lt with e|e
        · subst r;exact (over.not_ge ((u.base h).le.trans (lower b.word))).elim
        exact ⟨_,_,_,_,_,⟨u,e,clear_last b.word (b.label.trans (wt_empty w.ge)),b.small,b.path,over⟩,
          .refl,le_rfl,k⟩
      exact (over.not_ge (simplify b w le_rfl k)).elim
    unfold Solvent at k;push Not at k
    obtain ⟨W,e,r',c',α',x',z',b',v,u⟩ := k
    obtain ⟨U,s,d,β,t,g,f,m,y⟩ := ih W e b' u
    exact ⟨_,_,_,_,_,g,f.tail e,m.trans v,y⟩

theorem pay (h : rho (row 0 i) < R (child C j)) (ok : ¬ Missing i j)
    (b : Active i j T r c α x z) : wt 4 T ≤ R z := by
  by_contra! v
  obtain ⟨_,_,_,_,_,g,_⟩ := find h b v
  exact ok ⟨_,_,_,_,_,g⟩

theorem open_active (m : 2 ≤ j) (h : rho (row 0 i) < R (child C j)) :
    ∃ x z, Active i j (Blocks.B 0 (i+1)) 4 (startCol j) (rho (row 0 i)) x z := by
  obtain ⟨x,z,b,d⟩ := open_bill m h
  exact ⟨x,z,.start,of_forest (forest (i:=i) .refl),b.tag,(b.tag.trans (lower_exact i)).le,b.word,d,.refl⟩

theorem advance (m : 2 ≤ j) (h : rho (row 0 i) < R (child C j)) (ok : ¬ Missing i j) :
    rho (row 0 (i+1)) < R (child C (j+1)) := by
  obtain ⟨x,z,b⟩ := open_active m h
  rw [← (Segment.cut 0 (i+1)).2.1];exact (pay h ok b).trans_lt b.small
end
end R5ZChainBill
