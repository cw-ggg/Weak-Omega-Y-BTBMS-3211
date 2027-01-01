import R5ZNestGrid
import R5ZEvenFamily
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZNestPrior
open R5ZNestGrid (head span)
open R5ZStableEntryY R5ZStableScanY
open R5ZZoneYRun (fullHead)
open R5ZFullReadY (Book book emit packet)
open R5ZEvenFamily (full_step)
open R5Series.Figure.Affine (num)

theorem length (n : ℕ) : (fullHead (head n)).length = n+6 := by
  simp [fullHead, R5ZNestGrid.head]

theorem scan (n : ℕ) : R5ZStableScanY.read (head n) = none := by
  obtain ⟨cut,stop,_⟩ := span n
  have v : visibleRoots (head n) = [3] := by
    have r : roots (head n) = [3] := by
      change (if 3 < (fullHead (head n)).length then
        3 :: scanRoots (fullHead (head n)) (ystop (fullHead (head n)) 3)
          ((List.replicate n (28 : ℕ)).length+3) else []) = _
      rw [stop,if_pos (by rw [length];omega)]
      change 3 :: (if (fullHead (head n)).length < (fullHead (head n)).length then _ else []) = _
      rw [if_neg (lt_irrefl _)]
    have k : omitRoot (head n) 3 = false := by
      simp only [omitRoot,show num (fullHead (head n)) 3 = 8 from rfl,lt_self_iff_false,false_and,decide_false]
    rw [visibleRoots,r];simp [k]
  rw [R5ZStableScanY.read,v,List.mapM_cons]
  change (child (fullHead (head n)) 3).bind _ = _
  rw [child,amount,if_pos (by rfl),Option.bind_eq_bind,Option.bind_some,R5ZStableScanY.lower,
    stop,cut,length,if_neg (by omega),if_neg (by intro h;have := h.2.1;omega)]
  rfl

/-- 用已经核验的实格求账本，避免重新展开原生输入算法。 -/
theorem ledger (n : ℕ) : book (fullHead (head n)) =
    (List.range' 3 (n+3)).map (fun i => emit (R5ZNestGrid.model (min i 6))) := by
  obtain ⟨s,e,b,_⟩ := R5ZSelfWriteY.represent (R5ZNestGrid.valid n)
  rw [R5ZNestGrid.decoded] at e
  rw [book,length,show n+6-3 = n+3 by omega]
  apply List.map_congr_left
  intro i m
  have := List.mem_range'_1.mp m
  rw [←e,R5ZFullReadY.actual_rows,←R5ZNestGrid.cells_at n i (by omega)]
  symm;apply R5ZFullReadY.emit_eq
  intro h j;rw [b];rfl

theorem short (n : ℕ) (h : n < 2) :
    R5ZFullReadY.read (head n) = none ∧ R5ZSelfReadY.read (head n) = none := by
  rw [R5ZFullReadY.read,R5ZSelfReadY.read,ledger,←Option.isNone_iff_eq_none,←Option.isNone_iff_eq_none]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide +kernel

/-- 两个连续的 28 使第 6 列恰在第 7 列停止。 -/
theorem stop_six (n : ℕ) : ystop (fullHead (head (n+2))) 6 = 7 := by
  rw [R5ZNestGrid.head,List.replicate_succ,List.replicate_succ];rfl

theorem long (n : ℕ) : R5ZFullReadY.read (head (n+2)) = none ∧
    R5ZSelfReadY.read (head (n+2)) = none := by
  let y := fullHead (head (n+2))
  have a : y.length = n+8 := length _
  have bad : ystop y 6 ≠ n+8 := by rw [stop_six];omega
  constructor
  · have e (b : Book) : packet y b y.length (y.length-3) 3 [2] = none := by
      rw [a,show n+8-3 = n+5 by omega]
      by_contra u
      obtain ⟨p,h⟩ := Option.ne_none_iff_exists'.mp u
      obtain ⟨_,_,s⟩ := full_step (by omega) h
      obtain ⟨_,_,t⟩ := full_step (by omega) s
      obtain ⟨_,_,w⟩ := full_step (by omega) t
      exact bad (full_step (by omega) w).1
    change R5ZFullReadY.readBook y _ = _
    rw [R5ZFullReadY.readBook,e];rfl
  have e (b : Book) : ¬ R5ZSelfReadY.chain y b := by
    intro k
    have q := of_decide_eq_true (List.all_eq_true.mp k 6 (List.mem_range'_1.mpr (by omega)))
    exact bad (q.1.trans a)
  change R5ZSelfReadY.readBook y _ = _
  rw [R5ZSelfReadY.readBook,guard,if_neg (fun h => e _ h.2)];rfl

theorem many (n : ℕ) : R5ZEvenFamily.readMany (head n) = none := by
  by_contra u
  obtain ⟨ts,h⟩ := Option.ne_none_iff_exists'.mp u
  obtain ⟨k,e,_⟩ := R5ZEvenFamily.read_range.mp h
  have m : 20 ∈ R5ZEvenFamily.head k := e ▸ (by simp [R5ZNestGrid.head] : 20 ∈ head n)
  simp [R5ZEvenFamily.head,List.mem_replicate] at m
end R5ZNestPrior
