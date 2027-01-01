import R5ZEvenFamilyTrace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5ZStableScanY R5ZStableEntryY
open R5ZEvenBT (weakTrees)
open R5ZZoneYRun (fullHead)
open R5Series.Figure.Affine (num)
open R5ZStableLineY (writeY checkedWrite)

theorem read_range {w : Y} {ts : List YTree} : readMany w = some ts ↔
    ∃ n, w = head n ∧ ts = weakTrees n := by
  constructor
  · intro e
    have q := shape e
    simp only [readMany,guard,Option.bind_eq_bind,Option.pure_def] at e
    split at e
    next h =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      rw [Option.bind_some,Option.bind_eq_some_iff] at e
      obtain ⟨_,_,e⟩ := e
      obtain ⟨us,r,_⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp h.1.1.1.1
      have z := h.1.1.2
      cases xs with
      | nil => contradiction
      | cons x xs =>
        change x = 8 at z
        subst x
        have k : xs = List.replicate xs.length 13 := by
          apply List.ext_getElem (by rw [List.length_replicate])
          intro i h _
          have t : 4+i ∈ List.range' 4 ((fullHead (4::8::xs)).length-4) := by
            simp [List.mem_range'_1,fullHead];omega
          obtain ⟨_,_,a⟩ := Cantor.Table.memberLeft (Cantor.Table.map_iff.mp r) t
          rw [leaf] at a
          split at a
          next f =>
            have g := f.1
            rw [num,←List.getElem?_drop] at g
            change (xs[i]?).getD 0 = 13 at g
            rw [List.getElem?_eq_getElem h] at g
            rw [List.getElem_replicate];exact g
          contradiction
        have size : (fullHead (4::8::xs)).length - 4 = xs.length := by simp [fullHead]
        exact ⟨xs.length,by rw [head,←k],by rw [size] at q;exact q⟩
    contradiction
  rintro ⟨n,rfl,rfl⟩;exact run n

theorem inverse {w : Y} {ts : List YTree} (e : readMany w = some ts) :
    writeY ts = some w ∧ R5ZEvenY.writeY ts = some w ∧ R5ZEvenY.writeOriginal ts = some (fullHead w) := by
  obtain ⟨n,rfl,rfl⟩ := read_range.mp e
  exact ⟨write_line n,written n⟩

theorem old_check (n : ℕ) : checkedWrite (weakTrees n) = if n ≤ 1 then some (head n) else none := by
  split
  next h => exact R5ZStableLineY.checked_iff.mpr ⟨write_line n,by rw [old_read,if_pos h]⟩
  next h =>
    rw [checkedWrite,write_line,Option.bind_eq_bind,Option.bind_some,old_read,if_neg h];rfl

theorem roundtrip (n : ℕ) :
    R5ZFullPairRank.Single (original n) (head n) ∧
    readMany (head n) = some (weakTrees n) ∧ writeY (weakTrees n) = some (head n) ∧
    (readMany (head n)).bind writeY = some (head n) ∧
    (writeY (weakTrees n)).bind readMany = some (weakTrees n) ∧
    (readMany (head n)).bind R5ZEvenY.writeOriginal = some (original n) ∧
    R5ZEvenY.lineOriginal (weakTrees n) = some (original n) := by
  refine ⟨single n,run n,write_line n,?_,?_,?_,?_⟩
  · rw [run,Option.bind_some,write_line]
  · rw [write_line,Option.bind_some,run]
  · rw [run,Option.bind_some,(written n).2]
  rw [R5ZEvenY.lineOriginal,write_line,Option.bind_some,(external n).2.2.2.2]
end R5ZEvenFamily
