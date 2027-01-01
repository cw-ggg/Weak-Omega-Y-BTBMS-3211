import R5ZHistoryClock
/-! 中间表的首费上界只检查付给 x 的实槽。原生入口在同出口的实际栈上自动满足。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x i p q : ℕ} {A S : Stack} {D H E : Forest} {Q : List Key} {c : Column} {L : Log}
    {z o : ColAddr}

def Covers (x : ℕ) (H : Forest) (S : Stack) (c : Column) :=
  ∀ p, x < p → p ≤ S.length → ∀ j, PhysBT.parent (PhysBT.read (S ++ [c]) p) j = some x →
    FirstPay x H (due (PhysBT.read (S ++ [c]) p) j)

theorem Covers.earlier (h : Covers x H S c) (l : x < p) (k : p < S.length)
    (a : PhysBT.parent (PhysBT.read S p) i = some x) : FirstPay x H (due (PhysBT.read S p) i) := by
  have e : PhysBT.read (S ++ [c]) p = PhysBT.read S p := by
    rw [PhysBT.read,List.getElem?_append_left k];rfl
  rw [← e] at a ⊢;exact h _ l k.le _ a

theorem Covers.walk (h : Covers x H S c) (n : Noninc Q) (k : p < S.length)
    (w : Walk S Q x p) : p = x ∨ FirstPay x H Q := by
  induction w with
  | stop => exact .inl rfl
  | @next p q l a _ ih =>
    rcases ih (l.trans k) with rfl|t
    · obtain ⟨j,b,le⟩ := send_witness n a
      obtain ⟨v,U,e,pay⟩ := h.earlier l k b
      exact .inr ⟨_,_,e,pay.weaken le⟩
    exact .inr t

theorem Covers.exit (h : Covers x H S c) (e : Exit S c i x) :
    FirstPay x H (due (priceRow S.length c) i) := by
  obtain ⟨p,a,l,w,_⟩ := e
  rcases h.walk (cutQuery_noninc _ _) l w with rfl|k
  · have eq : PhysBT.read (S ++ [c]) S.length = priceRow S.length c := by
      rw [PhysBT.read,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
    rw [← eq];exact h _ l le_rfl _ (by rw [eq];exact a)
  exact k

theorem Covers.high (h : Covers x H S c) (k : p < S.length) (t : Through S x Q p) :
    ∃ U, Q < U ∧ FirstPay x H U := by
  obtain ⟨q,l,b,j,u,f⟩ := through_some t k
  exact ⟨_,f,h.earlier l b (u _ le_rfl)⟩

theorem native_covers (std : IsStd E) (a : StackAt E z S) (g : E.colAt z = some c)
    (r : z.resolve 0 x = some o) (e : Exit S c i x) : Covers x (Phys.body E o) S c := by
  simp only [Exit,a.equation g,a.earlier r,parent_row] at e
  obtain ⟨p,f,k,w,_,eq⟩ := e
  have h := std_inL std
  have start : cutStart E z (i+1) = p := by simp [cutStart,f]
  have path := a.walk h (query_pos f) k w
  have no := no_owner h (mem_colAddrs_of_parents f) (List.getElem?_eq_some_iff.mp f).1
    (query_pos f) (start.symm ▸ path) r eq
  let v : ColAddr := ⟨o.path,o.col+1⟩
  obtain ⟨d,vis⟩ := next_visible r no
  have b := nearest_direct h f path d vis
  obtain ⟨U,u⟩ := body_first rfl b (ColAddr.resolve_num r)
  intro q lo hi j pay
  refine ⟨_,_,u,?_⟩
  rw [← d]
  rcases hi.eq_or_lt with rfl|lt
  · have y : PhysBT.read (S ++ [c]) S.length = Phys.row E z := by
      rw [PhysBT.read,List.getElem?_append_right le_rfl,Nat.sub_self];exact a.equation g
    rw [y,parent_row] at pay;rw [y]
    exact pays_first std pay d b vis
  obtain ⟨t,m,_⟩ := a.slot _ lt
  have y : PhysBT.read (S ++ [c]) q = Phys.row E t := by
    rw [PhysBT.read,List.getElem?_append_left lt];exact a.earlier m
  rw [y,parent_row] at pay;rw [y]
  refine pays_first std pay d b ?_
  have len := lt.trans_eq a.len
  rcases vis with eq|vr
  · rw [eq] at len;omega
  rcases (show x+1 ≤ q from lo).eq_or_lt with eq|eq
  · subst q;exact .inl (Option.some.inj (m.symm.trans vr))
  exact .inr ((ColAddr.resolve_of_resolve_lt m eq).trans vr)

end R5Z.History
