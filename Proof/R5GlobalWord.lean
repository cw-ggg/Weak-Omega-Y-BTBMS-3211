import R5GlobalMove

/-! 降一读回数字。原始输入无需标准性，合法即可。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
noncomputable section
variable {s t : Expr} {A B : Table} {d x a : ℕ} {h : Addr}

theorem last_blank (w : len s = x+1) (z : (code s).Blank x) :
    s.val = s.val.take x ++ [1] := by
  rcases Nat.eq_zero_or_pos x with rfl|x0
  · simpa using single_word w
  obtain ⟨m,r,e⟩ := snoc_split w x0
  cases m with
  | zero => exact congrArg Subtype.val e
  | succ m =>
    have v : len (OmegaY.Expansion.Dynamics.take s x) = x := by
      change (s.val.take x).length = _;rw [List.length_take];unfold len at w;omega
    obtain ⟨_,_,p,_⟩ := snoc_down r m
    rw [← e,v] at p
    exact (z p.bit).elim

theorem last_peak (w : len s = x+1) (p : (code s).Peak x h a) :
    ∃ t : Expr, ∃ m, p.down = code t ∧ t.val = s.val.take x ++ [m+1] ∧
      s.val = s.val.take x ++ [m+2] := by
  obtain ⟨m,r,e⟩ := snoc_split w (Nat.zero_lt_of_lt p.left)
  have v : len (OmegaY.Expansion.Dynamics.take s x) = x := by
    change (s.val.take x).length = _;rw [List.length_take];unfold len at w;omega
  cases m with
  | zero =>
    have f := snoc_blank r
    rw [← e,v] at f
    exact (f p.bit).elim
  | succ m =>
    have u := snoc_down r m
    rw [← e,v] at u
    obtain ⟨g,b,q,k⟩ := u
    obtain ⟨rfl,rfl⟩ := q.unique p
    exact ⟨_,m,k,rfl,congrArg Subtype.val e⟩

theorem words (f : Free d (code s) (code t)) : t.val.drop d = s.val := by
  induction s using (InvImage.wf code Table.wellFounded.transGen).induction generalizing t with
  | h s ih =>
    have v := f.len
    rw [code_n,code_n] at v
    rcases Nat.eq_zero_or_pos (len s) with z|z
    · rw [List.drop_eq_nil_of_le (by change len t ≤ d;omega),List.length_eq_zero_iff.mp z]
    obtain ⟨i,w⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
    have w' : len t = i+d+1 := by omega
    have y : d ≤ (t.val.take (i+d)).length := by
      rw [List.length_take];unfold len at w';omega
    rcases split_last (code s) i with b|⟨g,a,p⟩
    · have u := f.cut i
      rw [← code_take,← code_take] at u
      have e := ih _ (show Table.Desc (code (OmegaY.Expansion.Dynamics.take s i)) (code s) by
        rw [code_take];exact desc_take (by rw [code_n,w];omega)) u
      change (t.val.take (i+d)).drop d = s.val.take i at e
      rw [last_blank w b,last_blank w' (f.blank b),List.drop_append_of_le_length y,e]
    have q : (code t).Peak (i+d) (g.map (mv 0 d)) (mv 0 d a) := by
      simpa only [mv,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero] using f.peak p
    obtain ⟨s',m,c,l,r⟩ := last_peak w p
    obtain ⟨t',n,k,o,u⟩ := last_peak w' q
    have j := f.down p
    rw [c,(Free.unique q (f.peak p) (by simp [mv])).1,k] at j
    have e := ih s' (show Table.Desc (code s') (code s) by
      rw [← c];exact p.desc ((code_n s).trans w)) j
    rw [o,l,List.drop_append_of_le_length y] at e
    have en : n = m := by
      have b := congrArg List.getLast? e
      simpa using b
    subst n
    rw [r,u,List.drop_append_of_le_length y,List.append_cancel_right e]

end
end R5Global
