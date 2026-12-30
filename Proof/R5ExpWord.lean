import R5ExpShift

/-! 同一高位根下的局部无交叉平移不改变原始数字。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Exponents.Shift
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Affine (align)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
noncomputable section
variable {A B C : Table} {K x a d : ℕ} {h : Addr} {s t : GeneratedExpr}

theorem down (v : Shift K d C A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) :
    ∃ q : B.Peak (mv 2 d x) (h.map (mv 2 d)) (mv 2 d a), Shift K d C p.down q.down := by
  obtain ⟨q,u,z⟩ := align v.left v.right v.len w v.up v.back p l
  have y := v.len
  have m := p.left
  have r := mv_ge (e:=d) l
  have b := v.wide.trans r
  have f : B.n = mv 2 d x + 1 := by unfold mv;split <;> omega
  refine ⟨q,⟨Power.real_down v.source.real w p,by rw [Power.pre p (l.trans m.le),v.source.base],
    Power.down v.source.attached p l⟩,
    ⟨Power.real_down v.target.real f q,by rw [Power.pre q (b.trans q.left.le),v.target.base],
    Power.down v.target.attached q b⟩,v.wide,
    by rw [Peak.down_n,Peak.down_n];unfold mv;split <;> omega,
    by rw [Power.pre q (r.trans q.left.le),v.head],?_,u,z⟩
  intro g i j e k a t
  rw [← Power.lower q] at t
  have u := (take_bit.mp t).2
  obtain ⟨_,f,_,c⟩ := inherited q r a ((bound u).trans_eq (term_n q 1))
  exact v.gap e k f ((c k).mp u)

theorem last (v : Shift K d C (board s) (board t)) (w : (board s).n = x+1) (l : 2 ≤ x)
    (b : ∀ {g i}, 2 ≤ i → ¬ board s g i x) :
    (board s).Peak x G 0 ∧ (board t).Peak (mv 2 d x) G 0 := by
  have y := v.len
  have e := v.wide.trans (mv_ge (e:=d) l)
  have f : (board t).n = mv 2 d x + 1 := by unfold mv;split <;> omega
  constructor
  · refine ⟨(v.source.attached le_rfl (by decide) l (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
    intro h i u
    rcases lt_or_ge i 2 with o|o
    · obtain ⟨rfl,rfl⟩ := (v.source.attached (Nat.zero_le _) o l (bound u)).mp u
      exact ⟨le_rfl,fun _ => le_rfl⟩
    exact (b o u).elim
  refine ⟨(v.target.attached le_rfl (by decide) e (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
  intro h i u
  rcases lt_or_ge i 2 with o|o
  · obtain ⟨rfl,rfl⟩ := (v.target.attached (Nat.zero_le _) o e (bound u)).mp u
    exact ⟨le_rfl,fun _ => le_rfl⟩
  rcases lt_or_ge i d with r|r
  · exact (v.gap o r (mv_ge l) u).elim
  have z := v.back r (bound u) u
  rw [mv_cancel l] at z;exact (b (mv_ge r) z).elim

theorem raw_two (w : (board s).n = x+1) (p : (board s).Peak x G 0) :
    s.val.val = s.val.val.take x ++ [2] := by
  let s0 : GeneratedExpr := ⟨_,s.property.take x⟩
  have z : (board s0).n = x := by
    rw [board,code_n];change (s.val.val.take _).length = _
    rw [List.length_take];rw [board,code_n,OmegaY.Normalization.Scale.len] at w;omega
  have e : WeakRoom s0 s := ⟨by rw [z];exact (code_take _ _).symm,
    by rw [z,w],by rw [z];exact p⟩
  exact e.raw

theorem words (v : Shift K d C (board s) (board t)) : t.val.val.drop d = s.val.val.drop 2 := by
  induction s using (InvImage.wf board Table.wellFounded.transGen).induction generalizing t with
  | h s ih =>
    have y := v.len
    rcases le_or_gt (board s).n 2 with a|a
    · rw [board,code_n,board,code_n,OmegaY.Normalization.Scale.len,OmegaY.Normalization.Scale.len] at y;rw [board,code_n,OmegaY.Normalization.Scale.len] at a
      rw [List.drop_eq_nil_of_le (by omega : t.val.val.length ≤ d),List.drop_eq_nil_of_le a]
    obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (board s).n ≠ 0)
    have l : 2 ≤ x := by omega
    have c : (board t).n = mv 2 d x + 1 := by unfold mv;split <;> omega
    have m : 2 ≤ (s.val.val.take x).length := by rw [List.length_take];rw [board,code_n,OmegaY.Normalization.Scale.len] at w;omega
    have n : d ≤ (t.val.val.take (mv 2 d x)).length := by
      rw [List.length_take];rw [board,code_n,OmegaY.Normalization.Scale.len] at c;have := mv_ge (e:=d) l;omega
    rcases active_or (board s) 2 x with b|⟨g,i,r,f⟩
    · obtain ⟨p,q⟩ := v.last w l b
      let s0 : GeneratedExpr := ⟨_,s.property.take x⟩
      let t0 : GeneratedExpr := ⟨_,t.property.take (mv 2 d x)⟩
      have e : board s0 = (board s).take x := code_take _ _
      have u : board t0 = (board t).take (mv 2 d x) := code_take _ _
      have k := v.take l
      rw [← e,← u] at k
      have z := ih s0 (show Table.Desc (board s0) (board s) by rw [e];exact desc_take (by omega)) k
      rw [raw_two w p,raw_two c q,List.drop_append_of_le_length n,List.drop_append_of_le_length m]
      exact congrArg (· ++ [2]) z
    obtain ⟨h,a,p⟩ := (split_last (board s) x).resolve_left fun u => u f
    obtain ⟨q,u⟩ := v.down w p (v.left.active p r f)
    obtain ⟨s',e⟩ := u.source.real
    obtain ⟨t',k⟩ := u.target.real
    have h1 := p.desc w
    rw [← e,← k] at u
    rw [← e] at h1
    have z := ih s' h1 u
    obtain ⟨s0,j,h0,b0,r0⟩ := last_peak ((code_n s.val).symm.trans w) p
    obtain ⟨t0,i,h2,b2,r2⟩ := last_peak ((code_n t.val).symm.trans c) q
    obtain rfl : s0 = s'.val := code_injective (h0.symm.trans e.symm)
    obtain rfl : t0 = t'.val := code_injective (h2.symm.trans k.symm)
    rw [b0,b2,List.drop_append_of_le_length n,List.drop_append_of_le_length m] at z
    have eq : i = j := by have y := congrArg List.getLast? z;simpa using y
    subst i
    rw [r0,r2,List.drop_append_of_le_length n,List.drop_append_of_le_length m,List.append_cancel_right z]

end
end R5Global.Exponents.Shift
