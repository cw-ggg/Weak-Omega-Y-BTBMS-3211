import R5ZHistStartSingle
/-! 第二个匹配冠及其高正文必在第一次新段内。即使尚不知它能退号，也可先在字面实表取界。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem higher_part (lo : Low x t) (lt : t.fee < s) (k : KeyOK x s)
    (lay : (t.result x).cols = P ++ crown x b s P :: R) (sc : Scanned x s P) :
    P ++ crown x b s P :: top (x+1+P.length) s R <+: t.new.cols := by
  let H := top (x+1+P.length) s R
  have high := more_high (b := b) lt k.2.2 k.1 sc (scanned (x+1+P.length) s R)
  have v : P ++ crown x b s P :: H <+: (t.result x).cols :=
    ⟨_,by rw [lay,List.append_assoc,List.cons_append];exact congrArg (fun L => P ++ crown x b s P :: L) (divide _ _ _)⟩
  rcases List.prefix_or_prefix_of_prefix v (t.starts x) with y|y
  · exact y
  obtain ⟨T,u⟩ := y
  cases T with
  | nil => rw [List.append_nil] at u;rw [u]
  | cons c T =>
    obtain ⟨U,e⟩ := v
    exact (lo _ (T ++ U) (by rw [← e,← u,List.append_assoc,List.cons_append]) (high _ _ _ u.symm)).elim

theorem high_bound (h : Host A b) (cur : Current A b (t.result A.length))
    (ret : Returns A b t.before (log A.length [t]) t.new) (lt : t.fee < s) (k : KeyOK A.length s)
    (gate : port (priceRow A.length b) s = true) (sc : Scanned A.length s P)
    (lay : (t.result A.length).cols = P ++ crown A.length b s P :: R)
    (sub : P ++ crown A.length b s P :: top (A.length+1+P.length) s R <+: t.new.cols) :
    forest (top (A.length+1+P.length) s R) ≤ shift A.length (1+P.length) (forest P) := by
  obtain ⟨i,e,q,first⟩ := crown_exit h.ear k P
  have clear := gate_clear cur.cap (first_payment cur.fit.2 lay sc k.2.2) gate
  let X := top (A.length+1+P.length) s R
  obtain ⟨W,u⟩ := sub
  have v : Place (A ++ [b]).length t.new P (crown A.length b s P)
      (PhysBT.body ((A ++ [b]).length+P.length) (X ++ W)) := by
    rw [← unpack t.new,← u,List.append_assoc,List.cons_append];exact here _ _ _ _
  have y := ret _ _ _ _ v e (.inl first) (by
    intro _ j m
    rw [q,PhysBT.read,read_prefix (List.prefix_append _ _)]
    rw [PhysBT.read,read_prefix (List.prefix_append _ _)] at m
    exact (clear _ m).ne')
  unfold PhysBT.Bound PhysBT.row at y
  rw [q,show (A ++ [b] ++ P).length-A.length=1+P.length by simp;omega,
    List.length_append,List.length_singleton] at y
  have z : history t.before (log A.length [t]) s = t.result A.length :=
    history_take _ _ [] lt.le
  rw [z,PhysBT.body,List.takeWhile_append_of_pos (high_below (scanned _ _ _))] at y
  exact cut_raw h.ear h.sorted k cur.fit.2 lay ((forest_prefix (D := forest X)
    (H := forest (X ++ _)) (List.prefix_append _ _)).trans y)

end R5Z.HistStart
