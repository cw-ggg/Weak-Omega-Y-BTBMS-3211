import R5ZRaiseImageYScan
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseImageY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5ZZoneYRun R5ZYZone
open R5Z.Outer.Y (State initial hidden advance delta)
variable {s t : Expr} {i j k n m : ℕ} {g h : Addr} {u v x y d pre : Word} {ds : Blocks}
variable {r L : ℕ}

theorem predict_second (b : Input t) (g : Good t) (z : (code t).Over r L j) (a : 2 ≤ r)
    {B : Table} (v : (code t).Slide B r L (j+1)) (p : Same B (code t) (j+L))
    (u : B second 1 (j+L)) : B second 2 (j+L) := by
  have w := z.width;have l := z.start
  have y := z.bound_end;rw [code_n] at y
  have h := g (a.trans_lt l) (by omega) ((v.late (Nat.lt_succ_self _) l.le (by omega : 1 < r)).mp u)
  rcases a.eq_or_lt with rfl|k
  · have c := g (by omega : 2 < 2+L) (by omega)
      ((R5Z.Thin.over_return z Nat.one_lt_two).mp (slot_four b.strong b.first).1)
    have d := v.carry (Nat.lt_succ_self _) h
    rw [push_at,push_right l.le] at d
    exact Table.trans ((p (by omega : 2+L < j+L)).mpr c) d
  exact (v.late (Nat.lt_succ_self _) l.le k).mpr h

theorem repair (a : Internal (4 :: (u ++ [m]))) (hi : Above 6 (u ++ [m]))
    (n : ¬ Scan initial (u ++ [m])) (v : Scan initial (u ++ [m+1])) :
    Internal (4 :: (u ++ [m+1])) := by
  have z := above_append.mp hi
  have h : Above 6 (u ++ [m+1]) := above_append.mpr ⟨z.1,List.forall_mem_singleton.mpr
    ((z.2 _ List.mem_cons_self).trans (Nat.lt_succ_self _))⟩
  have d : Double (4 :: (u ++ [m+1])) := ⟨_,rfl,fun _ l => (by decide : 4 < 6).trans (h _ l)⟩
  obtain ⟨t,e,_⟩ := R5ZRenameY.expr d
  have b := input_raw e d
  have q := good_of_scan b e h v
  have old := a
  obtain ⟨_,s,f,safe⟩ := a
  let p := R5ZRaisedY.base u
  change s.val = p ++ [m] at f
  change t.val = p ++ [m+1] at e
  have y := code_front e f
  refine ⟨d,t,e,?_⟩
  intro r L j l bad
  have end₀ := bad.bound_end
  rw [code_n,len,e,List.length_append,List.length_singleton] at end₀
  rcases (Nat.le_of_lt_succ end₀).eq_or_lt with m₀|j₀
  case inr => exact safe l (bad.change (y.symm.restrict j₀))
  have u₀ : len t = j+L+1 := by simp [len,e,m₀]
  have t₀ : t.val.take (j+L) = p := by rw [m₀,e,List.take_left]
  obtain ⟨_,_,pk⟩ := (split_last (code t) (j+L)).resolve_left (by
    intro z
    have k := R5Global.last_blank u₀ z
    rw [t₀,e] at k
    have := (List.cons.inj (List.append_cancel_left k)).1
    have := hi _ (List.mem_append_right _ List.mem_cons_self);omega)
  obtain ⟨v,m',h₀,v₀,t₁⟩ := R5Global.last_peak u₀ pk
  rw [t₀,e] at t₁
  have eq := (List.cons.inj (List.append_cancel_left t₁)).1
  have same : v = s := Subtype.ext (by rw [v₀,t₀,f,show m'+1=m by omega])
  subst v
  obtain ⟨B,o⟩ := move_last bad.prior bad.start
  obtain ⟨X,z,h',u'⟩ := bad.failed
  have eq₀ := slide_same o.slide z bad.start.le ((o.pre.trans h'.symm).restrict (by have := bad.start;omega))
  have sh := eq₀.symm.short u'
  have dom := pk.no_between o.pre (o.ordered (code_order _) (code_order _)) sh
  rw [h₀] at dom
  rw [←m₀] at y
  have w := bad.width
  have sm : Same B (code s) (j+L+1) := by
    apply (o.pre.trans y).column
    by_contra k
    exact safe l ⟨w,bad.start,B,o.slide.source (y.symm.restrict (by omega)),o.pre.trans y,dom,k⟩
  apply n;apply (no_children old f hi ?_).1
  intro i h r u
  rw [len,f,List.length_append,List.length_singleton] at r
  rcases (Nat.le_of_lt_succ r).eq_or_lt with rfl|i₀
  · rw [←m₀] at u ⊢
    exact (sm (Nat.lt_succ_self _)).mp (predict_second b q bad l o.slide o.pre ((sm (Nat.lt_succ_self _)).mpr u))
  exact (y (by omega : i < j+L)).mp (q h (by omega) ((y (by omega : i < j+L)).mpr u))

theorem seek_parts (c : State) (w : Word) :
    (∃ u, w = seek c w ++ u ∧ R5ZZoneYRun.Stop 7 u) ∨
    ∃ v m u, w = v ++ m :: u ∧ seek c w = v ++ [m+1] ∧ 7 < m ∧ ¬Scan c (v ++ [m]) := by
  induction w generalizing c with
  | nil => exact .inl ⟨[],rfl,by simp [R5ZZoneYRun.Stop]⟩
  | cons x w ih =>
    rw [seek_cons];split
    · next e => exact .inl ⟨_,rfl,by simpa [R5ZZoneYRun.Stop]⟩
    next e =>
      split
      · next y => exact .inr ⟨[],x,w,rfl,rfl,by omega,fun r => (scan_cons.mp r).1 y⟩
      rcases ih (advance c x) with ⟨u,z,k⟩|⟨v,m,u,z,f,y,n⟩
      · exact .inl ⟨u,congrArg _ z,k⟩
      exact .inr ⟨x::v,m,u,congrArg _ z,congrArg _ f,y,fun r => n (scan_cons.mp r).2⟩

theorem seek_internal (a : Internal (4 :: u)) : Internal (4 :: seek initial u) := by
  have h := (seek_spec gap_start (.inl rfl) u).1
  rcases seek_parts initial u with ⟨w,e,_⟩|⟨v,m,w,e,f,l,n⟩
  · exact internal_prefix (t:=w) (by rw [List.cons_append,←e];exact a) (high_double h.1)
  rw [f] at h ⊢
  have b : Above 6 (v ++ [m]) := above_append.mpr
    ⟨fun _ y => (by decide : 6 < 7).trans ((above_append.mp h.1).1 _ y),by simp [Above];omega⟩
  apply repair _ b n h.2
  exact internal_prefix (t:=w) (by rw [List.cons_append,List.append_assoc];rw [e] at a;exact a)
    ⟨_,rfl,fun _ y => (by decide : 4 < 6).trans (b _ y)⟩

theorem cap_iff (h : R5ZRaisedY.High initial u) : Internal (cap u) ↔ Internal (4 :: u) := by
  constructor
  · intro i;have k := seek_internal i;rwa [(hat_data h (by decide)).2.2] at k
  intro i;exact (native_cap (t:=[]) (by rwa [List.append_nil]) h).1.1
end R5ZRaiseImageY
