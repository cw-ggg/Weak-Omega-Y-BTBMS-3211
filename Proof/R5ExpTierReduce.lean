import R5ExpTierRun

/-! 再排除较高层中局部指数严格低于前一层 J 的整个初段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Exponents.Tier
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data tierB)
open R5Global.Power (tag Can Window low)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Forest)
variable (g : Translation) {p : Data} {s t : GeneratedExpr} {K : ℕ}

def Lower (w : List ℕ) := Can w ∧ 0 < tag w ∧ w < stop (tag w-1)

def Rest (w : List ℕ) := Exponents.Rest w ∧ ¬ Lower w

def Solves := ∀ s : GeneratedExpr, Rest s.val.val → ∃ x, g.toOrdinary s.val.val = some x

instance (w : List ℕ) : Decidable (Lower w) := by unfold Lower;infer_instance

theorem below (h : Lower s.val.val) : ∃ t : GeneratedExpr,
    Can t.val.val ∧ s.val.val = changeY (tag t.val.val+1) t.val.val ∧ massY t.val.val < massY s.val.val := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero h.2.1.ne'
  have a : Window (k+1) s.val.val := by rw [← Nat.succ_eq_add_one,← e];exact h.1
  have z := h.2.2
  rw [e,Nat.succ_sub_one] at z
  obtain ⟨t,b,u⟩ := lower a z
  have d : tag t.val.val = k := Power.tier b
  have w : Can t.val.val := by unfold Can;rw [d];exact b
  refine ⟨t,w,by rw [d,u],?_⟩
  have q : EqualRank t.val.val (R5WEquality.iso t).val.val :=
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso t).symm⟩
  have m := (size_move (p:=(t.val.val,_)) q w).1
  change massY (changeY (tag t.val.val+1) t.val.val) = massY t.val.val+1 at m
  rw [d,← u] at m;omega

theorem moved (a : EqualRank p.1 p.2) (w : Can p.1) : Lower (move p).1 := by
  obtain ⟨_,u,v⟩ := sound a w
  unfold Lower Can;rw [tag_up,Nat.add_sub_cancel];exact ⟨u,by omega,v⟩
theorem complete_atom (h : Solves g) (s : GeneratedExpr) (a : Atom s.val.val) :
    ∃ x, Range g (s.val.val,x) := by
  induction s using (measure (fun v : GeneratedExpr => massY v.val.val)).wf.induction with
  | h s ih =>
    by_cases e : s.val.val = [1]
    · rw [e];exact ⟨.node [[]],inherit_range g (Exponents.inherit_range g (.start ((Translation.merge_iff g (after nil) [1] (.node [[]])).mpr (.inr rfl))))⟩
    by_cases v : ∃ t, s.val.val = t ++ [2]
    · obtain ⟨t,v⟩ := v
      let y : GeneratedExpr := ⟨_,s.property.take t.length⟩
      have b : y.val.val = t := by change s.val.val.take _ = _;rw [v,List.take_left]
      have u : t ≠ [] := by
        obtain ⟨l,w⟩ := first_one a.1
        intro z;rw [z,List.nil_append,w] at v;simp at v
      have d : massY y.val.val < massY s.val.val := by
        have m := (size_cap (y.val.val,.empty)).1
        change massY (y.val.val ++ [2]) = massY y.val.val+1 at m
        rw [b,← v] at m;rw [b];omega
      have f : Atom y.val.val := by
        rw [v,Atom,List.tail_append_of_ne_nil u] at a
        rw [b];exact ⟨u,fun j => a.2 (List.mem_append_left _ j)⟩
      obtain ⟨x,r⟩ := ih y d f
      rw [v,← b];exact ⟨_,Range.cap r f⟩
    by_cases k : Band s.val.val
    · obtain ⟨t,u,c,w,m,n⟩ := Exponents.below k
      have eq (u : GeneratedExpr) : EqualRank u.val.val (R5WEquality.iso u).val.val :=
        ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso u).symm⟩
      obtain ⟨l,z,_⟩ := size_put (p:=(t.val.val,_)) (q:=(u.val.val,_)) (eq _) (eq _) c
      change massY t.val.val < massY (putY t.val.val u.val.val) at l
      change massY u.val.val < massY (putY t.val.val u.val.val) at z
      rw [← w] at l z
      obtain ⟨x,r⟩ := ih t l c.1.1
      obtain ⟨y,q⟩ := ih u z c.2.1.1
      rw [w];exact ⟨_,Range.put r q c⟩
    by_cases u : s.val.val = low (tag s.val.val)
    · rw [u];exact ⟨_,seed g (tag s.val.val)⟩
    by_cases z : Lower s.val.val
    · obtain ⟨t,b,f,m⟩ := below z
      obtain ⟨x,r⟩ := ih t m b.1
      rw [f];exact ⟨_,Range.move r b⟩
    obtain ⟨x,r⟩ := h s ⟨⟨⟨a,e,not_exists.mp v⟩,k,u⟩,z⟩
    exact ⟨x,base g (p:=(s.val.val,x)) r⟩

theorem necessary (h : Domain g p) (c : Rest p.1) : g.toOrdinary p.1 = some p.2 := by
  have v := (power_graph g (p:=p)).mp (Closure.only _ h c.1.1)
  cases v with
  | start e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · rcases (Translation.merge_iff _ _ _ _).mp u with q|q
      · exact q
      obtain ⟨a,t,_⟩ := (endY_iff _ _ _ _ _).mp q
      have z : p.1 = a.1 ++ [1] := congrArg Prod.fst t
      exact (Closure.omit_up (s:=a.1) (z ▸ c.1.1)).elim
    obtain ⟨k,d⟩ := (seed_graph _ _).mp u
    have f : p = stamp k := d
    exact (c.1.2.2 (by rw [f,tag_stamp];rfl)).elim
  | @cap a _ _ => exact (c.1.1.2.2 a.1 rfl).elim
  | put a b l => exact (c.1.2.1 (band_put (rank g a) (rank g b) l)).elim
  | move a l => exact (c.2 (moved (rank g a) l)).elim

theorem total_iff : Total (run g) ↔ Solves g := by
  constructor
  · intro h s c
    let x := R5WEquality.iso s
    have u : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩
    exact ⟨_,necessary g (p:=(s.val.val,x.val.val)) ((graph g _ _).mp ((h _ _).mpr u)) c⟩
  intro h
  apply (Closure.total_iff _).mpr
  intro s c
  obtain ⟨x,e⟩ := complete_atom g h s c.1
  exact ⟨x,(power_graph g (p:=(s.val.val,x))).mpr e⟩

end R5Global.Exponents.Tier
