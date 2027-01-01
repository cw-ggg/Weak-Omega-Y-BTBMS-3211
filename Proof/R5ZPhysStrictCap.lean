import R5ZPhysExists

/-! (6.8) 本列在右额上的唯一直接例外。经过严格较高的第一孩子时，
    首个真实孩子的付款严格超过本次 Q。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E : Forest} {c o u v : ColAddr} {x p q i k : ℕ} {Q : List Key}
    {S : Stack} {C : Column}

theorem through_some (a : Through S x Q p) (l : p < S.length) :
    ∃ q, x < q ∧ q < S.length ∧ Over (PhysBT.read S q) x Q := by
  induction a with
  | first h u => exact ⟨_,h,l,u⟩
  | next h _ _ ih => exact ih (h.trans l)

theorem through_pays (std : IsStd E) (s : StackAt E c S) (d : v.num 0 = x+1)
    (b : (parents E v)[0]? = some x) (vis : c = v ∨ c.resolve 0 (x+1) = some v)
    (a : Through S x Q p) (l : p < S.length) : ∃ W, Q < W ∧ Pays (row E v) x W := by
  obtain ⟨q,h,t,y⟩ := through_some a l
  obtain ⟨u,r,_⟩ := s.slot _ t
  rw [s.earlier r] at y
  obtain ⟨j,f,k⟩ := y
  have step : (parents E u)[j]? = some x := (parent_row _ _ _).symm.trans (f j le_rfl)
  have o : u = v ∨ u.resolve 0 (x+1) = some v := by
    have lt := t.trans_eq s.len
    rcases vis with rfl|z
    · omega
    rcases (show x+1 ≤ q from h).eq_or_lt with e|e
    · subst q;exact .inl (Option.some.inj (r.symm.trans z))
    exact .inr ((ColAddr.resolve_of_resolve_lt r e).trans z)
  exact ⟨_,k,pays_first std step d b o⟩

theorem strict_top (std : IsStd E) (s : StackAt E c S) (r : c.resolve 0 x = some o)
    (no : o.container c = none) (first : (parents E c)[0]? = some p) (a : Through S x Q p)
    (cap : TopAt x (raw E o) (body E o)) : Cleared (row E o) Q := by
  let v : ColAddr := ⟨o.path,o.col+1⟩
  have h := std_inL std
  have l := (parent_lt h.1 first).trans_eq s.len.symm
  obtain ⟨q,k,t,y⟩ := through_some a l
  obtain ⟨u,g,_⟩ := s.slot _ t
  rw [s.earlier g] at y
  obtain ⟨j,e,_⟩ := y
  have step : (parents E u)[j]? = some x := (parent_row _ _ _).symm.trans (e j le_rfl)
  obtain ⟨d,vis⟩ := next_visible r no
  have see : u = v ∨ u.resolve 0 (x+1) = some v := by
    have lt := t.trans_eq s.len
    rcases vis with z|z
    · rw [z] at lt;omega
    rcases (show x+1 ≤ q from k).eq_or_lt with u|u
    · subst q;exact .inl (Option.some.inj (g.symm.trans z))
    exact .inr ((ColAddr.resolve_of_resolve_lt g u).trans z)
  have b := nearest_direct h step .refl d see
  obtain ⟨L,f⟩ := body_first rfl b (ColAddr.resolve_num r)
  obtain ⟨W,lt,U,pre,pay⟩ := through_pays std s d b vis a l
  unfold row at pre ⊢
  rw [ColAddr.resolve_num r]
  rw [d] at pre
  exact fun i m => lt.trans_le (pay.trans (cap i m _ _ f U pre))

theorem no_top_equal (std : IsStd E) (s : StackAt E c S) (get : E.colAt c = some C)
    (r : c.resolve 0 x = some o) (e : Exit S C i x) (n : Needed S C i x)
    (cap : TopAt x (raw E o) (body E o))
    (direct : (parents E c)[0]? = some x → ∀ j, mark (row E o) = some j →
      due (row E o) j ≠ query E c (i+1)) :
    ∀ j, mark (row E o) = some j → due (row E o) j ≠ query E c (i+1) := by
  simp only [Exit,Needed,s.equation get,s.earlier r,parent_row] at e n
  rcases n with a|⟨p,f,_,t⟩|n
  · exact direct a
  · obtain ⟨q,g,l,v,_,eq⟩ := e
    have h := std_inL std
    have y := s.walk h (query_pos g) l v
    have start : cutStart E c (i+1) = q := by simp [cutStart,g]
    have no := no_owner h (mem_colAddrs_of_parents g) (List.getElem?_eq_some_iff.mp g).1
      (query_pos g) (start.symm ▸ y) r eq
    exact fun j m => (strict_top std s r no f t cap j m).ne'
  intro j _ eq
  apply n
  change Early x (query E c (i+1))
  rw [← eq,row,ColAddr.resolve_num r];exact due_early _

end R5Z.Phys
