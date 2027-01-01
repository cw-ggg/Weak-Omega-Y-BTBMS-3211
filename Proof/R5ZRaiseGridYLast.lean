import R5ZRaiseGridYPlain
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
variable {s t : Expr} {p r l u v w y : Word} {m d i j : ℕ}

/-- 比较到新末片时，旧末列较大一格，故预测不能与新片首列相等。 -/
theorem last_exit (e : s.val = p ++ [m+2]) (f : t.val = p ++ (m+1) :: r)
    (a : Failure.Local (code s) 2) (b : 2 ≤ i) (h : i+d < p.length) (x : (code t).Over i d j) : False := by
  have q : Same (code t) (code s) p.length := code_front f e
  have ls : p.length < len s := by simp [len,e]
  have lt : p.length < len t := by simp [len,f]
  have k : Short (code t) p.length (code s) p.length p.length := by
    rcases q.tri with k|k|k
    · exact k
    · have z := same_num (q.column k) lt ls (Nat.lt_succ_self _)
      rw [at_append e,at_append f] at z;omega
    have z : s.val < t.val := short_lex ls lt q.symm k
    rw [e,f,R5Z.Thin.lex_left,List.cons_lt_cons_iff] at z;omega
  have n := x.width
  rcases lt_trichotomy (j+d) p.length with z|z|z
  · exact a b (x.change (q.symm.restrict z))
  · obtain ⟨B,o,y,g⟩ := x.failed
    rw [←z] at q k
    exact a b ⟨n,x.start,B,o.source (q.symm.restrict (by omega)),y.trans q,g.trans_dom k.1⟩
  obtain ⟨c,z'⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ p.length)
  rw [z'] at q k
  exact a b ⟨n,(by omega : i < c),code t,(x.prior.restrict (by omega)).source (q.symm.restrict (by omega)),q,k⟩

theorem terminal_low (a : Internal (4 :: (u ++ [m+2]))) (k : 7 ≤ m) (q : Point y) (n : y ≠ [])
    (o : owner (base u) (m+1) = some m) (b : R5ZRenameY.Prepared (4 :: (u ++ lowOut m y))) :
    Internal (4 :: (u ++ lowOut m y)) := by
  obtain ⟨_,s,e,safe⟩ := a
  obtain ⟨t,f,_⟩ := R5ZRenameY.expr b.shape
  refine ⟨b.shape,t,f,?_⟩
  intro i d j l x
  have v := (R5ZRenameY.visible b f l x).2
  have hit := input_raw f b.shape
  obtain ⟨r,g⟩ := R5ZRenameY.start q n m
  have h := (low_out q m).1;rw [g] at h f
  have f' : t.val = base u ++ (m+1)::r := f
  apply last_exit (p:=base u) (m:=m) e f' safe l _ x
  by_contra! z
  have l' := bound v;rw [code_n,len,f'] at l'
  exact weak_cell (pre:=4::u) (u:=r) (v:=[]) hit List.mem_cons_self k o
    (by rw [List.append_nil];exact f') (fun _ a => h _ (.tail _ a)) z l' v

variable {g : Zones}

theorem prepared_legal (h : Legal false [1,2,4] g) (z : Above 4 (render g)) :
    R5ZRenameY.Prepared (4 :: render g) := by
  obtain ⟨zs,r,t,k⟩ := R5ZRenameY.legal_sweep (pre:=[4]) List.mem_cons_self z h
  have sh : Double (4::render g) := ⟨_,rfl,z⟩
  have m := (scan_iff sh).mp r
  refine ⟨sh,by unfold R5ZRenameY.ValidZones;rw [←m];exact k,?_⟩
  rw [names,at_four,h.scan le_rfl,←m];exact t
end R5ZRaiseGridY
