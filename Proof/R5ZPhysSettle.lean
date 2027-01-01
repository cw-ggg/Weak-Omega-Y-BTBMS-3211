import R5ZPhysDebit

/-! 先按尚未用尽的真槽数归纳，再用 Loc 初段有限性枚举被消去的整价。
    下一段可用、实际父字、位置和换父判据均由计算产生。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc)
open R5Z.OY.Physical (Pricing pick tag decode Runs)
variable {E : Forest} {c : ColAddr} {A : Table} {S : Stack} {q p n k : ℕ} {b h : Addr}
  {fee : ℕ → Addr → Key} {ok : Addr → Prop} {a y : Key} {T D C : List (Token Key)}

theorem next_loc (v : Loc A q b) : ∃ g, Loc A q g ∧ b < g := by
  refine ⟨Table.bare q (b.deg+1),Loc.head _ _ _,lt_of_not_ge ?_⟩
  intro u
  exact Nat.not_succ_le_self _ (Table.bare_bound v.valid v.size v.pos u)

theorem after_pick (m : Upward ok) (r : pick A q ok = some b) (g : ∃ h, Loc A p h ∧ b < h) :
    ∃ h, Loc A p h ∧ (ok h ∧ b < h) := by
  obtain ⟨h,l,t⟩ := g
  exact ⟨h,l,m (OY.Physical.pick_iff.mp r).2.1 t,t⟩

theorem Charged.trim (t : Charged A fee n ok q D) : Charged A fee (q+1) ok q D := by
  obtain ⟨h,L,X,y,r,u,g⟩ := t
  obtain ⟨_,b,V,z,w,e⟩ := OY.Physical.decode_cons.mp u
  exact ⟨_,_,_,y,r,OY.Physical.decode_cons.mpr ⟨Nat.lt_succ_self _,b,V,z,w,e⟩,g⟩

theorem settle (std : IsStd E) (s : StackAt E c S) (old : Previous A fee S)
    (o : A.Ordered) (full : FullHigh fee) (graded : Graded E c) (check : Checks A fee S E c)
    (l : q < n) (m : Upward ok) (start : ∃ g, Loc A q g ∧ ok g)
    (w : Seen A fee (tokens (row E c)) ok (tag q a :: T)) :
    Charged A fee n ok q (tag q a :: T) := by
  induction T generalizing n q ok a with
  | nil =>
    refine reach_charge (P := fun ok => Charged A fee n ok q [tag q a]) m
      (ceiling_row full graded w.suffix m start) ?_ ?_
    · intro u _ b r h
      apply Charged.stop l r
      rcases h.eq_or_lt with e|e
      · rw [e]
      exact le_of_lt (List.Lex.rel (OY.Physical.tag_lt e))
    intro u _ b r h d
    have t := Charged.same l r d.trim
    rw [OY.credit,if_pos (OY.Physical.tag_lt h)] at t;exact t
  | cons t T ih =>
    obtain ⟨p,y⟩ := t
    refine reach_charge (P := fun u => Seen A fee (tokens (row E c)) u (tag q a :: tag p y :: T) →
      Charged A fee n u q (tag q a :: tag p y :: T)) m (ceiling_row full graded w.suffix m start) ?_ ?_ w
    · intro u up b r h seen
      rcases h.eq_or_lt with eq|lt
      · subst a
        have z := seen.next std
        have tr := Seen.exactFee seen r
        have le : ¬tag q (fee q b) < tag p y := ((seen.sorted std).le List.mem_cons_self).not_gt
        have data : OY.credit [tag q (fee q b)] (tag p y :: T) = tag q (fee q b) :: tag p y :: T := by
          rw [OY.credit,if_neg le];rfl
        rw [← data]
        rcases z.eq_or_lt with rfl|lt
        · exact Charged.same l r (ih (Nat.lt_succ_self _) (up.above b)
            (after_pick up r (next_loc (OY.Physical.pick_iff.mp r).1)) tr)
        obtain ⟨k,a,d,e,f⟩ := switched seen r lt check
        have g := after_pick up r (local_available std s old a d lt f)
        rw [← e]
        exact Charged.turn std s old o l up r a d lt f (by
          rw [e];exact ih (Nat.lt_succ_of_le z) (up.above b) g tr)
      exact Charged.stop l r (le_of_lt (List.Lex.rel (OY.Physical.tag_lt lt)))
    intro u _ b r h d seen
    have t := Charged.same l r (d (.lower seen r h)).trim
    rw [OY.credit,if_pos (OY.Physical.tag_lt h)] at t;exact t

end R5Z.Phys
