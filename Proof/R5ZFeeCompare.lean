import R5ZFeeParse
/-! 对应副列的字序来自整份原生返回。在同字时，第一低接不会晚于首败。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q r d j x i m : ℕ} {H h g : Addr}
  {S T : List Word} {X U V Y : Word} {s : Symbol}

def moveWord (q d : ℕ) : Word → Word := List.map (List.map (moved q d))

theorem unroll_map (q d : ℕ) (s : Symbol) (S : List Word) :
    moveWord q d (unroll s S) = unroll (s.map (moved q d)) (S.map (moveWord q d)) := by
  induction S with
  | nil => rfl
  | cons u S ih =>
    simp only [unroll,moveWord,List.flatMap_cons,List.map_append,List.map_cons] at *
    rw [ih]

theorem Spread.move (b : Spread s S X) (q d : ℕ) :
    Spread (s.map (moved q d)) (S.map (moveWord q d)) (moveWord q d X) := by
  have u := FeeStar.list_strict (moved_strict q d)
  constructor
  · intro W t a y
    obtain ⟨L,z,rfl⟩ := List.mem_map.mp t
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp y
    exact u (b.body _ z _ h)
  intro a W e
  cases X with
  | nil => contradiction
  | cons i X =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact u (b.exit _ _ rfl)

theorem Segment.forecasted (p : Entry A q d j r m H) (l : Segment A r H S X) :
    predicted A q d r = splice (sep H (r+d)) (S.map (moveWord q d)) (moveWord q d X) ∧
    Spread (sep H (r+d)) (S.map (moveWord q d)) (moveWord q d X) := by
  have t := l.well.move q d
  rw [sep_move p] at t
  refine ⟨?_,t⟩
  change moveWord q d (after A (r+1)) = _
  rw [l.split]
  change (unroll _ _ ++ X).map _ = _
  rw [List.map_append]
  change moveWord q d (unroll (sep H r) S) ++ _ = _
  rw [unroll_map,sep_move p];rfl

theorem section_order (v : First A q d j) (o : A.Ordered) (p : Entry A q d j r m H)
    (b : r+1 < j) (a : 0 < H.deg) (l : Quiet A q r ground (initial H r))
    (u : Quiet A (q+d) (r+d) ground (initial H (r+d))) :
    (sections A r H).map (moveWord q d) ≤ sections A (r+d) H := by
  obtain ⟨_,c⟩ := sections_spec p.left a l
  obtain ⟨_,e⟩ := sections_spec p.right a u
  obtain ⟨m,y⟩ := c.forecasted p
  have t := at_failure v o p.fromQ b
  rw [m,e.split] at t
  exact ((Spread.unpack y e.well).mp t).elim le_of_lt (fun z => z.1.le)

theorem first_diff (v : First A q d j) (o : A.Ordered) (p : Entry A q d j r m H)
    (b : r+1 < j) (l : Segment A r H S X) (u : Segment A (r+d) H (S.map (moveWord q d)) Y) :
    offset r (unroll (sep H r) S) ≤ j := by
  have t := v.over.bound_end
  obtain ⟨i,k⟩ := Nat.exists_eq_add_of_le b
  have z : r+1+1+i = j := k.symm
  obtain ⟨_,_,_,w⟩ := (over_iff o (over_root v.over).1 v.over.width).mp v.over
  have hl : i < (after A (r+1)).length := by rw [after_len];omega
  have hr : i < (after A (r+d+1)).length := by rw [after_len];omega
  have h : (predicted A q d r)[i]'(by rw [predicted,List.length_map];exact hl) < (after A (r+d+1))[i] := by
    unfold predicted
    rw [List.getElem_map,real,real,z,show r+d+1+1+i = j+d by omega];exact w
  by_contra! n
  let W := unroll (sep H r) S
  have ni : i < W.length := by unfold W;unfold offset at n;omega
  have e : i < (unroll (sep H (r+d)) (S.map (moveWord q d))).length := by
    rw [← sep_move p,← unroll_map,moveWord,List.length_map];exact ni
  unfold unroll at e
  simp only [(l.forecasted p).1,u.split,splice,List.getElem_append_left e,lt_self_iff_false] at h

theorem same_link (v : First A q d j) (o : A.Ordered) (p : Entry A q d j r m H)
    (b : r+1 < j) (a : 0 < H.deg) (l : Quiet A q r ground (initial H r))
    (u : Quiet A (q+d) (r+d) ground (initial H (r+d)))
    (e : (sections A r H).map (moveWord q d) = sections A (r+d) H)
    (w : Forecast A B q d j) (y : link A r H = some x) :
    x ≤ j ∧ LowLink A r x H ground ∧ LowLink A (r+d) (x+d) H ground ∧
    link A (r+d) H = some (x+d) := by
  obtain ⟨_,c⟩ := sections_spec p.left a l
  obtain ⟨_,f⟩ := sections_spec p.right a u
  rw [← e] at f
  obtain ⟨eq,k⟩ := c.locate p.left a o l y
  have z := eq.trans_le (first_diff v o p b c f)
  have eq' : offset (r+d) (unroll (sep H (r+d)) ((sections A r H).map (moveWord q d))) = x+d := by
    rw [← sep_move p,← unroll_map,offset,moveWord,List.length_map,eq,offset];omega
  have h := v.over.bound_end
  have t := f.out (by omega)
  rw [eq'] at t
  have r' := recover_exit w p a z k t
  exact ⟨z,k,r',link_move w p z y r'⟩
end
end R5Z.Fee
