import R5ZLetterOrder

/-! 原生强列在实际展开下的二分。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {s : Expr} {A : Table} {x i j a : ℕ} {h : Addr}

/-- 在 1 上高于最低行，或在更晚位置付款。 -/
def High (A : Table) (j : ℕ) := ∃ g i, A g i j ∧ 1 ≤ i ∧ (1 < i ∨ G < g)

def Upper (A : Table) := ∀ ⦃j⦄, 1 < j → j < A.n → High A j

theorem one_link (u : Upper A) (v : A G 0 1) : Linked A 1 A.n := by
  intro i l b
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨g,j,z,k,_⟩ := u l b
    rcases k.eq_or_lt with rfl|w
    · exact lower z (Loc.of_bit v) (minG z)
    exact Table.trans (ih j (lt z) w ((lt z).trans b)) z (minG z)

theorem low_peak (v : A G 1 j) (f : ¬High A j) {g : Addr} (s : 1 ≤ i) :
    A g i j ↔ g = G ∧ i = 1 := by
  refine ⟨fun t => ⟨?_,?_⟩,?_⟩
  · exact le_antisymm (le_of_not_gt (fun w => f ⟨_,_,t,s,.inr w⟩)) (minG t)
  · exact (s.eq_or_lt.resolve_right fun w => f ⟨_,_,t,s,.inl w⟩).symm
  rintro ⟨rfl,rfl⟩;exact v

theorem one_down (u : Upper A) (v : A G 0 1) (p : A.Peak x h a) (l : 1 ≤ a) :
    p.down G 1 x := by
  rcases l.eq_or_lt with rfl|b
  · apply p.edge_iff.mpr
    refine ⟨Loc.of_bit v,?_⟩
    obtain ⟨g,i,t,y,k⟩ := u p.left p.bound
    rcases k with k|k
    · exact (minG t).trans_lt (p.above t k)
    exact k.trans_le (p.high t).1
  exact (p.left_iff b).mpr (one_link u v b (p.left.trans p.bound))

theorem high_terms (u : Upper A) (p : A.Peak x h a) (l : 1 ≤ a)
    (k : High p.down x) (n : ℕ) : Upper (term p n) := by
  have ax := p.left
  have pre (m j : ℕ) (b : 1 < j) (r : j < x) : High (term p m) j := by
    obtain ⟨g,i,z,y,e⟩ := u b (r.trans p.bound)
    exact ⟨g,i,(term_pre p m r).mpr z,y,e⟩
  induction n with
  | zero =>
    intro j b r
    simp only [term_n,border,zero_mul,add_zero] at r
    exact pre _ _ b r
  | succ n ih =>
    intro j b r
    rcases lt_trichotomy j x with e|rfl|e
    · exact pre _ _ b e
    · obtain ⟨g,i,z,y,f⟩ := k
      rw [term_n] at r
      exact ⟨g,i,take_bit.mpr ⟨r,((tiles p _).start (Nat.lt_succ_self _)).mpr z⟩,y,f⟩
    have t : j-(x-a) < (term p n).n := by
      rw [term_n,border,Nat.succ_mul] at r
      rw [term_n,border];omega
    obtain ⟨g,i,z,y,f⟩ := ih (by omega) t
    have w := (periodic p n).carry t z
    rw [push_right (by omega : a ≤ j-(x-a)),Nat.sub_add_cancel (by omega : x-a ≤ j)] at w
    have m := (pushMono a (x-a)).le_apply (x:=i)
    exact ⟨_,_,w,y.trans m,f.imp (fun b => b.trans_le m) (fun c => c.trans_le (Failure.raised _ _ _))⟩

theorem peak_value (w : len s = x+1) (p : (code s).Peak x G 0) :
    s.val = s.val.take x ++ [2] := by
  have b : p.down.Blank x := by
    intro g i z
    obtain ⟨v,u⟩ := (p.right_iff (Nat.zero_le _)).mp z
    exact u.not_ge (minG v)
  obtain ⟨t,m,e,v,r⟩ := R5Global.last_peak w p
  have a : len t = x+1 := by rw [← code_n,← e,p.down_n]
  rw [e] at b
  have eq := congrArg List.getLast? (v.symm.trans (R5Global.last_blank a b))
  simp at eq
  subst m;exact r

theorem peak_three (w : len s = x+1) (p : (code s).Peak x G 1)
    (v : (code s) G 0 1) (c : Cross (code s) 1 1) : s.val = s.val.take x ++ [3] := by
  have b : p.down.Peak x G 0 := by
    refine ⟨(p.left_iff Nat.one_pos).mpr v,?_⟩
    intro h i z
    rcases lt_or_ge i 1 with f|f
    · exact ⟨(c f le_rfl ((p.left_iff f).mp z)).1.le,fun _ => Nat.le_of_lt_succ f⟩
    obtain ⟨u,e⟩ := (p.right_iff f).mp z
    exact (e.not_ge (minG u)).elim
  obtain ⟨t,m,e,v,r⟩ := R5Global.last_peak w p
  have a : len t = x+1 := by rw [← code_n,← e,p.down_n]
  rw [e] at b
  have eq := congrArg List.getLast? (v.symm.trans (peak_value a b))
  simp at eq
  subst m;exact r

theorem Thin.cross (u : Thin s) : Cross (code s) 1 1 :=
  fun ⦃_ _ _⦄ t v z => ⟨((u.attached (Nat.zero_le _) t v (bound z)).mp z).1,Nat.one_pos⟩

theorem Strong.upper (u : Strong s) : Upper (code s) := by
  intro j b w
  have z := u.link (by omega : 0 < j) w
  rw [code_n] at w
  let t := Dynamics.take s (j+1)
  have f : len t = j+1 := List.length_take.trans (min_eq_left w)
  have a : Same (code t) (code s) (j+1) := by
    unfold t;rw [code_take];exact take_same _ _
  have v : Cross (code t) 1 1 := by unfold t;rw [code_take];exact u.cross.take _
  obtain ⟨g,i,p⟩ := (split_last (code t) j).resolve_left
    (fun e => e ((a (Nat.lt_succ_self j)).mpr z))
  have hi := u.high b w
  have low (k : ℕ) (e : t.val = t.val.take j ++ [k]) : 4 ≤ k := by
    have r : s.val.take (j+1) = (s.val.take (j+1)).take j ++ [k] := e
    rw [List.take_take,min_eq_left (Nat.le_succ j),List.take_succ_eq_append_getElem w] at r
    exact (List.cons.inj (List.append_cancel_left r)).1 ▸ hi
  rcases Nat.eq_zero_or_pos i with rfl|q
  · obtain rfl := (v (by decide : 0 < 1) b.le p.bit).1
    exact (by decide : ¬4 ≤ 2) (low 2 (peak_value f p)) |>.elim
  refine ⟨g,i,(a (Nat.lt_succ_self _)).mp p.bit,q,?_⟩
  rcases (minG p.bit).eq_or_lt with rfl|h
  · rcases (show 1 ≤ i from q).eq_or_lt with rfl|l
    · have m : (code t) G 0 1 := (a (by omega : 1 < j+1)).mpr (u.pre (by decide : 1 < 2) |>.mpr (base_peak 0).bit)
      exact ((by decide : ¬4 ≤ 3) (low 3 (peak_three f p m v))).elim
    exact .inl l
  exact .inr h
end R5Z.Letter
