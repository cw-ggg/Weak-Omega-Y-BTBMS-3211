import R5ZFrontYReturnFork

/-! §11.3. Literal retained columns, including ordinary packets, and the first early head. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontYReturn
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion
open R5Z.Letter.SupportY (input_raw)
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Failure R5Z.Fee R5Z.Outer R5ZZoneYRun
open OneY.Normalization (push push_right)
variable {H f : Letter.Word} {s t : Expr} {x d i k : ℕ} {g : Addr}

theorem take_after (l : 3+k ≤ len t) :
    after (code (Dynamics.take t (3+k))) 2 = (after (code t) 2).take k := by
  have e : len (Dynamics.take t (3+k)) = 3+k := List.length_take.trans (min_eq_left l)
  refine List.ext_getElem (by rw [List.length_take,after_len,after_len,code_n,code_n,e];omega) ?_
  intro j a _
  rw [List.getElem_take,real,real,code_take]
  rw [after_len,code_n,e] at a
  exact Pieces.records_before (take_same _ _) (by omega)

theorem decode (a : 3+k ≤ len t) (b : 3+k ≤ len s) (e : t.val.take 3 = s.val.take 3)
    (u : (forecast (code t) 2 d).take k = (forecast (code s) 2 d).take k) :
    t.val.take (3+k) = s.val.take (3+k) := by
  rw [forecast,forecast,← List.map_take,← List.map_take] at u
  have h := (map_strict (map_strict (moved_strict 2 d))).injective u
  rw [← take_after a,← take_after b] at h
  have y := digit_iff (s:=Dynamics.take t (3+k)) (t:=Dynamics.take s (3+k)) (p:=2)
    (by change 2 < (t.val.take _).length;rw [List.length_take];unfold len at a;omega)
    (by change 2 < (s.val.take _).length;rw [List.length_take];unfold len at b;omega)
    (by change (t.val.take _).take 3 = (s.val.take _).take 3;rw [List.take_take,List.take_take,min_eq_left (by omega),e])
  have p := le_of_not_gt (mt y.mpr h.not_lt)
  by_contra m
  have v := p.lt_of_ne (Ne.symm m)
  have z := digit_strict (s:=Dynamics.take s (3+k)) (t:=Dynamics.take t (3+k)) (p:=2)
    (by change 2 < (s.val.take _).length;rw [List.length_take];unfold len at b;omega)
    (by change 2 < (t.val.take _).length;rw [List.length_take];unfold len at a;omega)
    (by change (s.val.take _).take 3 = (t.val.take _).take 3;rw [List.take_take,List.take_take,min_eq_left (by omega),e]) v
  exact h.not_gt z

/-- Only the case in which the ordinary packet actually starts in both words needs a price. -/
def Packet (s t : Expr) (x : ℕ) := t.val.take (x+1) = s.val.take (x+1) →
  ∃ m, (t.val.drop x).head? = some (m+1) ∧
    Outer.Y.packet m (s.val.drop x) < Outer.Y.packet m (t.val.drop x)

theorem price {α : Type} (B : Outer.Y.Book α) (m : ℕ) {n h : ℕ} {u v : Charge.Layer α}
    (start : (t.val.drop x).head? = some (m+1))
    (b : sizeOf (Charge.Layer.tree h u v) ≤ n)
    (p : B.value m (Outer.Y.packet m (t.val.drop x)) = some (B.T.eval (Charge.encode n (.tree h u v))))
    (o : t.val.take (x+1) = s.val.take (x+1) →
      ∃ l, B.value m (Outer.Y.packet m (s.val.drop x)) = some (B.T.old l)) : Packet s t x := by
  intro e
  obtain ⟨l,r⟩ := o e
  rw [Charge.Table.eval_encode _ b,Charge.Table.val_tree] at p
  exact ⟨m,start,B.mono r p (((B.sorted.low l).trans_le (Charge.Table.lower B.sorted h u)).trans_le le_self_add)⟩

/-- The trace may end before the true or compressed word ends. -/
def Rehang (s t : Expr) (d k : ℕ) := ∀ x, 2 < x → x < 3+k →
  records (code s) (x+d) = (records (code t) x).map (moved 2 d)

theorem rehang (a : (code t).Slide (code s) 2 d (3+k)) : Rehang s t d k :=
  fun _ y z => record_slide a y z

inductive Layout (s t : Expr) (d : ℕ) : Prop where
  | endAt (k : ℕ) : len t = 3+k → len t+d ≤ len s → Rehang s t d k →
      Written.LowEnd (code s) (2+d) (3+k+d) → Layout s t d
  | charged (k i : ℕ) : 3+k < len t → 3+k+d < len s → Rehang s t d k →
      records (code t) (3+k) = [entry i ground] →
      EarlyTail (code s) (2+d) (push 2 d i) (3+k+d) → Packet s t (3+k) → Layout s t d

theorem match_prefix (a : 3+k ≤ len t) (b : 3+k+d ≤ len s) (p : Rehang s t d k) :
    (after (code s) (2+d)).take k = (forecast (code t) 2 d).take k := by
  refine List.ext_getElem (by rw [List.length_take,List.length_take,after_len,forecast_len,code_n,code_n];omega) ?_
  intro j h _
  rw [List.getElem_take,List.getElem_take,Outer.actual,expected]
  rw [List.length_take] at h
  exact p _ (by omega) (by omega)

theorem reading (w : Written s H) (head : t.val.take 3 = [1,2,4]) (p : Layout s t d) :
    after (code s) (2+d) < forecast (code s) 2 d ↔ t.val < s.val := by
  have e := head.trans w.input.first.symm
  have ord := map_strict (map_strict (moved_strict 2 d))
  have b := w.input.strong.wide
  have a : 2 < len t := by
    have y := congrArg List.length head
    rw [List.length_take] at y;change min 3 t.val.length = 3 at y;unfold len;omega
  rw [← digit_iff a b e]
  conv => rhs;rw [← ord.lt_iff_lt]
  change _ ↔ forecast (code t) 2 d < forecast (code s) 2 d
  cases p with
  | endAt k h l u m =>
    rw [stop_iff (w.stop k m),match_prefix h.ge (by omega) u,List.take_of_length_le
      (by rw [forecast_len,code_n,h];omega : (forecast (code t) 2 d).length ≤ k)]
  | charged k i h l u z tail packet =>
    obtain ⟨y,c,n,early⟩ := tail
    refine fork (k:=k) (by rw [after_len,code_n];omega) (by rw [forecast_len,code_n];omega)
      (by rw [forecast_len,code_n];omega) (match_prefix h.le l.le u) ?_ ?_ ?_
    · rw [expected,Outer.actual,z,c,List.map_singleton]
      obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil n
      exact List.Lex.cons .nil
    · rw [expected,Outer.actual,expected,z,c,List.map_singleton]
      exact fork_column w (by omega) n early
    intro r
    have y := decode (by omega) (by omega) e r
    rw [← Nat.add_assoc] at y
    obtain ⟨m,_,g⟩ := packet y
    have less := Outer.Y.packet_lt g
    have pre := congrArg (List.take (3+k)) y
    rw [List.take_take,List.take_take,min_eq_left (Nat.le_succ _)] at pre
    apply ord
    apply digit_strict b a e.symm
    conv => lhs;rw [← List.take_append_drop (3+k) s.val]
    conv => rhs;rw [← List.take_append_drop (3+k) t.val,pre]
    exact List.Lex.append_left _ less _

/-- (11.5), including a first packet with a head and arbitrary later material. -/
theorem anchor_iff (w : Written s H) (r : (code s) secondRow 2 (2+d))
    (e : t.val = fullHead f) (v : Letter.Double f) (p : Layout s t d) :
    (∀ j, ¬ (code s).Over 2 d j) ↔ f < H := by
  have l := Table.lt r
  rw [Outer.anchor (code_order _) (root (Fee.relative w.input.first) (code_order _) r) (by omega)
    (Table.bound r),reading w (input_raw e v).first p,e,w.eq]
  simp [fullHead]
end R5ZFrontYReturn
