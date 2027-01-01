import R5ZSelfWideAddress
/-! 实际连续区间并的验史序型，包括全部消歧码。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZSelfWide
open R5ZSelfReverse (Ticket screen pick send pick_send earlier_iff)
open R5ZFullPairRank.Height (relation)
open R5ZSelfPeak (row)
open R5TriProbe (R)
open OneY.Normalization (rank)
open Ordinal
noncomputable section
variable {n i : ℕ}
attribute [local instance] R5ZSelfReverse.order

instance order (n i : ℕ) : IsWellOrder (Window n i) (prior n i) :=
  inferInstanceAs (IsWellOrder _ (Subrel (relation (screen n).order) (fun u => Near n i (pick u))))

theorem limit_cost (u : Window n i) : cost u < rank (row i) * ω := by
  apply lt_of_lt_of_le (add_lt_add_right (tail_small u) _)
  rw [←R5ZSelfReverse.Mixed.edge]
  exact mul_le_mul_right (natCast_lt_omega0 _).le _

theorem upper_order (n i : ℕ) : type (prior n i) ≤ rank (row i) * ω := by
  have f (u : Window n i) : typein (prior n i) u ≤ cost u := by
    induction u using (IsWellFounded.wf (r:=prior n i)).induction with
    | h u ih =>
      apply le_of_forall_lt
      intro a l
      obtain ⟨v,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ u))
      have e := (typein_lt_typein (prior n i)).mp l
      exact (ih v e).trans_lt (advance_cost e)
  apply le_of_forall_lt
  intro a l
  obtain ⟨u,rfl⟩ := typein_surj _ l
  exact (f u).trans_lt (limit_cost _)

def At (n i : ℕ) (a : O) (u : Window n i) := ∃ (m : ℕ) (r : O), r < rank (row i) ∧
  a = rank (row i) * (m : O) + r ∧ R (pick u.val) = R (origin n m) + r

theorem enter (h : rank (row i) ≤ A (n+1)) {a : O} (l : a < rank (row i) * ω) :
    ∃ u, At (n+1) i a u := by
  have p := (omega0_pos.trans (omega_small (row_fixed i))).ne'
  obtain ⟨m,e⟩ := lt_omega0.mp ((lt_mul_iff_div_lt p).mp l)
  have r := mod_lt a p
  obtain ⟨x,t⟩ := realize (r.trans_le (tail_rank _).ge)
  obtain ⟨y,_,f,g,q⟩ := attach h m (t.trans_lt r)
  have eq := pick_send y g
  rw [t] at f
  refine ⟨⟨send y g,eq.symm ▸ q⟩,m,_,r,?_,(congrArg R eq).trans f⟩
  rw [←e,div_add_mod]

theorem left_order (h : rank (row i) ≤ A (n+1)) {a b : O} {u v : Window (n+1) i}
    (s : At (n+1) i a u) (t : At (n+1) i b v) (l : a < b) : prior (n+1) i u v := by
  obtain ⟨m,r,p,rfl,f⟩ := s
  obtain ⟨k,z,q,rfl,g⟩ := t
  apply (earlier_iff _ _).mpr
  left
  rw [f,g]
  rcases lt_trichotomy m k with e|rfl|e
  · exact ((add_lt_add_right p _).trans (cutoff h _)).trans_le
      (((origin_inc _).monotone e).trans (self_le_add_right _ _))
  · exact add_lt_add_right ((add_lt_add_iff_left _).mp l) _
  apply (l.not_ge _).elim
  apply le_trans (add_le_add_right q.le _)
  rw [←R5ZSelfReverse.Mixed.edge]
  exact (mul_le_mul_right (Nat.cast_le.mpr e) _).trans (self_le_add_right _ _)

theorem exact_order (h : rank (row i) ≤ A (n+1)) : type (prior (n+1) i) = rank (row i) * ω := by
  have f {a : O} (ha : a < rank (row i) * ω) (u : Window (n+1) i) (e : At (n+1) i a u) :
      a ≤ typein (prior (n+1) i) u := by
    induction a using Ordinal.lt_wf.induction generalizing u with
    | h a ih =>
      apply le_of_forall_lt
      intro b l
      obtain ⟨v,t⟩ := enter h (l.trans ha)
      exact (ih b l (l.trans ha) v t).trans_lt ((typein_lt_typein _).mpr (left_order h t e l))
  refine le_antisymm (upper_order _ _) (le_of_forall_lt ?_)
  intro a l
  obtain ⟨u,e⟩ := enter h l
  exact (f l u e).trans_lt (typein_lt_type _ _)
end
end R5ZSelfWide
