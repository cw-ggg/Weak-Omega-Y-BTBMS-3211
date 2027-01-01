import R5ZChainBillColumn

/-! 新份首列的峰只可能是前一标记的零次行或同一标记的一条内行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChainContinue
variable {T V : Table} {p i s r d a : ℕ} {h g : Addr}

theorem interval (v : h.Valid) (lo : bare r 0 ≤ h) (hi : h < bare r 1) :
    h = bare r 0 ∨ ∃ i, r < i ∧ h = (bare r 1).tip i 0 := by
  induction h with
  | sky => exact (hi.not_ge (Addr.le_sky _)).elim
  | tip P i u ih =>
    by_cases e : P = .sky
    · subst P
      rcases lt_trichotomy i r with w|rfl|w
      · exact ((Addr.tip_left .sky w u 0).not_ge lo).elim
      · have l : u < 1 := (bare_mono i).lt_iff_lt.mp hi
        exact .inl (by rw [show u = 0 by omega];rfl)
      exact (hi.asymm (Addr.tip_left .sky w 1 u)).elim
    have l := lo.trans (Addr.tip_lt P i u).le
    rcases lt_trichotomy P (bare r 1) with w|w|w
    · rcases ih v.1 l w with rfl|⟨_,_,rfl⟩ <;> exact (Nat.not_lt_zero _ v.2.2).elim
    · subst P
      have k : u < 1 := v.2.2
      exact .inr ⟨i,v.2.1,by rw [show u = 0 by omega]⟩
    have m : bare r 1 < P.tip i u := by
      by_cases y : r < i
      · exact Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩) y w u
      have z := v.2.1.trans (le_of_not_gt y)
      exact (w.asymm (Addr.lt_tip v.1 z (Addr.lt_sky e) 1)).elim
    exact (hi.asymm m).elim

theorem lowered (q : T.Peak p (bare r 1) r) :
    ∃ h a, q.down.Peak p h a ∧ r ≤ a ∧
      (h = bare r 0 ∨ ∃ i, r < i ∧ i ≤ a ∧ h = (bare r 1).tip i 0) := by
  have b : q.down (bare r 0) r p := q.edge_iff.mpr ⟨Loc.head _ _ _,bare_mono r (Nat.zero_lt_one)⟩
  obtain ⟨g,i,f⟩ := (split_last q.down p).resolve_left (fun y => y b)
  have m := (f.high b).1
  have u : r ≤ i := by
    by_contra! l
    exact (Addr.lt_tip (valid f.bit) ((Table.size f.bit).trans l) (Addr.lt_sky (Table.pos f.bit)) 0).not_ge m
  have w := ((q.right_iff u).mp f.bit).2
  refine ⟨_,_,f,u,?_⟩
  rcases interval (valid f.bit) m w with e|⟨k,l,e⟩
  · exact .inl e
  subst g;exact .inr ⟨_,l,f.root_le,rfl⟩
end R5ZChainBill
