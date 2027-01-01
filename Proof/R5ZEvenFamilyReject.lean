import R5ZEvenFamilyRead
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5ZStableScanY R5ZStableEntryY R5ZZoneYRun
open R5Series.Figure.Affine (num)
open R5ZFullReadY (Book)

theorem leaf_span {n i : ℕ} (l : 4 ≤ i) (h : i < n+4) :
    num (original n) i = 13 ∧ ystop (original n) i = i+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have e : num (original n) (4+k) = 13 := by
    rw [num,←List.getElem?_drop]
    change ((List.replicate n (13 : ℕ))[k]?).getD 0 = _
    rw [List.getElem?_eq_getElem (by rw [List.length_replicate];omega),List.getElem_replicate];rfl
  refine ⟨e,?_⟩
  rw [ystop,e,Nat.add_assoc 4 k 1,←List.drop_drop]
  change _ + (((List.replicate n (13 : ℕ)).drop (k+1)).takeWhile (· > 13)).length = _
  rw [List.drop_replicate]
  cases n-(k+1) <;> simp [List.replicate_succ]

open R5ZFullReadY (packet stop)

theorem full_step {y : Y} {b : Book} {z k i : ℕ} {p : YPacket} {path : List ℕ}
    (h : i ≠ z) (e : packet y b z (k+1) i path = some p) :
    ystop y i = z ∧ ∃ v, packet y b z k (i+1) (path ++ [i]) = some v := by
  change (if i = z then some empty else (R5ZFullReadY.child y b i z path (packet y b z k)).bind
    fun t => some (.mk [t] [])) = some p at e
  rw [if_neg h] at e
  obtain ⟨t,a,_⟩ := Option.bind_eq_some_iff.mp e
  simp only [R5ZFullReadY.child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,
    Option.some.injEq] at a
  obtain ⟨_,_,⟨_,_⟩,_,_,u,_,_,_,_,_,_,_,j,w,r,_⟩ := a
  have a : ystop y i = z := by
    unfold guard at u
    split at u
    next ok => exact ok.2.1
    contradiction
  refine ⟨a,w,?_⟩
  unfold stop at j
  split at j
  · cases j;exact r
  contradiction

theorem full_reject (n : ℕ) : R5ZFullReadY.read (head (n+2)) = none := by
  let y := original (n+2)
  have a : y.length = n+6 := length _
  have e (b : Book) : packet y b y.length (y.length-3) 3 [2] = none := by
    rw [a,show n+6-3 = n+3 by omega]
    by_contra u
    obtain ⟨p,h⟩ := Option.ne_none_iff_exists'.mp u
    obtain ⟨_,v,k⟩ := full_step (by omega) h
    have z : ystop y 4 = n+6 := (full_step (by omega) k).1
    have l : ystop y 4 = 5 := (leaf_span le_rfl (by omega : 4 < n+2+4)).2
    omega
  change R5ZFullReadY.readBook y _ = _
  rw [R5ZFullReadY.readBook,e];rfl

theorem chain_reject (n : ℕ) : R5ZSelfReadY.read (head (n+2)) = none := by
  let y := original (n+2)
  have a : y.length = n+6 := length _
  have h (b : Book) : ¬ R5ZSelfReadY.chain y b := by
    intro k
    have q := of_decide_eq_true (List.all_eq_true.mp k 4 (List.mem_range'_1.mpr (by omega)))
    have l : ystop y 4 = 5 := (leaf_span le_rfl (by omega : 4 < n+2+4)).2
    have := q.1;omega
  change R5ZSelfReadY.readBook y _ = _
  rw [R5ZSelfReadY.readBook,guard,if_neg (fun e => h _ e.2)];rfl

theorem self_reject (n : ℕ) : R5Z.Cantor.Queries.LiftRun.Self.yPort.read (head (n+2)) = none := by
  open R5Z.Cantor.Queries.LiftRun in
    simp only [Self.yPort,Tower.yPort,Full.yPort,old_reject,full_reject,chain_reject]
  rfl
end R5ZEvenFamily
