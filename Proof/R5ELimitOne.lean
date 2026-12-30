import R5ELimitStack
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Global.Layers.ELimit
open R5Series
open R5Series.Figure (Data raw width)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
variable {a b u : Expr} {c d : Column} {p n j : ℕ} {x y z : Cut} {cs ds ts : List Column}

theorem narrow {s : List Entry} (n j : ℕ) (d : Column) :
    let f := fun k => Column.ofEntries ((c.entries.map (raised p (k*1))) ++
      s.map (fun a => (a.1,raise p ((k+1)*1) a.2)))
    let t := loop ⟨p,p+1,c,0,false⟩ (Expr.nil.snoc d) s j n
    ∀ k, k < t.length → t[k]? = some (f (j+k)) := by
  induction n generalizing j with
  | zero => simp [loop]
  | succ n ih =>
    dsimp only
    rw [loop,prepend,if_neg (by simp)]
    simp only [replace,TBMSY.Band.list_columns,raised_columns,Expr.columns,List.map_nil,List.nil_append,Nat.add_sub_cancel_left]
    intro k h;cases k with
    | zero => rfl
    | succ k =>
      rw [List.getElem?_cons_succ,show j+k.succ=j+1+k by omega]
      exact ih _ _ (Nat.lt_of_succ_lt_succ h)

theorem flat_duo {s : List Entry} (h : s.map (fun a => (a.1,raise p n a.2)) = duo.entries) :
    s = duo.entries := by
  have f : ∀ a ∈ s, (a.1,raise p n a.2) = a := by
    intro a l
    have t := List.mem_map_of_mem (f:=fun a : Entry => (a.1,raise p n a.2)) l
    rw [h] at t
    obtain ⟨i,b⟩ := a
    cases b with
    | nil => rfl
    | snoc => simp [duo,bare,Column.entries,raise] at t
  simpa using (List.map_congr_left f).symm.trans h

theorem oneStep (e : p = b.columns.length)
    (g : Generated (b.snoc (c.snoc p a)))
    (h : 1 < (code x).columns.length) (m : (code x).columns.getLast? ≠ some duo)
    (v : (code x).columns ++ [duo] <+: (code y).columns) (k : b.columns.length ≤ (code x).columns.length)
    (t : (code y).columns = b.columns ++ loop ⟨p,p+1,c,0,false⟩ (Expr.nil.snoc (c.snoc p a))
      (retain p 1 (b.columns[p-1]?.getD .nil).entries c.entries) 0 n) : False := by
  let i := (code x).columns.length-p
  let u := (b.columns[p-1]?.getD .nil)
  let f := fun j => Column.ofEntries (c.entries.map (raised p (j*1)) ++
      (retain p 1 u.entries c.entries).map (fun a => (a.1,raise p ((j+1)*1) a.2)))
  let ds := loop ⟨p,p+1,c,0,false⟩ (Expr.nil.snoc (c.snoc p a)) (retain p 1 u.entries c.entries) 0 n
  have atPos (j) (l : j < ds.length) : (code y).columns[p+j]? = some (f j) := by
    rw [t,List.getElem?_append_right (by omega),← e,Nat.add_sub_cancel_left]
    exact (narrow (c:=c) (p:=p) (s:=retain p 1 u.entries c.entries) n 0 _ j l).trans (by rw [Nat.zero_add])
  have eq : (code y).columns[p+i]? = some duo := by
    obtain ⟨s,d⟩ := v
    rw [← d,show p+i=(code x).columns.length by unfold i;omega,List.getElem?_append_left (by simp)]
    exact List.getElem?_concat_length
  have l : i < ds.length := by
    have q := (List.getElem?_eq_some_iff.mp eq).1
    rw [t,List.length_append] at q;change p+i < _ + ds.length at q;omega
  have a0 := congrArg Column.entries (Option.some.inj ((atPos i l).symm.trans eq))
  unfold f at a0;rw [TBMS.Geometry.entries_of_list] at a0
  cases d : c.entries with
  | cons q ts =>
    have lim := (Scope.last_fits (Scope.ok_snoc.mp (Scope.generated_ok g)).2).2.2.1
    rw [Scope.headP,Scope.baseOf,Column.entries,d] at lim
    change p ≤ q.1 at lim
    rw [d,List.map_cons,List.cons_append] at a0
    have j := congrArg Prod.fst (List.cons.inj a0).1
    change bump p (i*1) q.1 = 1 at j
    rw [bump,if_neg lim.not_gt,Nat.mul_one] at j;unfold i at j;omega
  | nil =>
    have q : retain p 1 u.entries [] = u.entries := by cases u.entries <;> rw [retain]
    rw [d,List.map_nil,List.nil_append,q] at a0
    have h0 := flat_duo a0
    have w : u = duo := column_eq h0
    apply m
    rw [List.getLast?_eq_getElem?]
    obtain ⟨ts,t0⟩ := v
    have v0 : (code y).columns[(code x).columns.length-1]? = (code x).columns[(code x).columns.length-1]? := by
      rw [← t0,List.getElem?_append_left (by simp),List.getElem?_append_left (by omega)]
    rw [← v0]
    rcases k.eq_or_lt with k|k
    · rw [← k,t,List.getElem?_append_left (by omega)]
      unfold u at w;rw [e,List.getElem?_eq_getElem (by omega),Option.getD_some] at w
      rw [List.getElem?_eq_getElem (by omega),w]
    rw [show (code x).columns.length-1=p+(i-1) by unfold i;omega,atPos (i-1) (by unfold i at *;omega)]
    congr 1;apply column_eq;unfold f;rw [TBMS.Geometry.entries_of_list,d,q,h0];rfl

end R5Global.Layers.ELimit
