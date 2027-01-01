import R5ZShort
namespace R5Z.Short
open TBMSY TBMSY.BTBMS TBMS.Native
set_option autoImplicit false

def fast (x : Expr) : Expr := if x = one then tower 1 else power x

theorem fast_eq (x : Expr) : fast x = power x := by
  unfold fast
  split
  · next h => rw [h,R5Low.one_power]
  · rfl

theorem column (k i : ℕ) (c : Column) (v : ℕ) (b : Expr) :
    parseCells k i (c.snoc v b) = if v ≤ k then none else
      (parseCells k i c).bind fun d =>
        ((localize i b).bind BTParents.decode).bind fun x =>
          some (d.snoc (v-k) (fast x)) := by
  simp only [fast_eq,parseCells]

theorem no_word (n : ℕ) : Rapid.iterate n (Reader.term []) = .nil := by
  cases n with
  | zero => rfl
  | succ n =>
    have ok : Standard .nil := (Machine.check_iff .nil).mp (by rw [← Rapid.same_check];decide +kernel)
    have t : Cached.scan (Reader.term []) = [] := by
      rw [Cached.scan,Reader.term_val (by simp [ZeroY.Legal]),Cached.readFrom]
    rw [Rapid.iterate,t]
    change Rapid.normalize .nil = .nil
    rw [Rapid.same_normalize,Machine.canonical (Shift.generated ok),Machine.fixed ok]

def quick (n : ℕ) (xs : List ℕ) :=
  if xs = [] then tower 1 else Rapid.normalize (Reader.shiftPower (Rapid.iterate n (Reader.term xs)))

theorem quick_eq (n : ℕ) : quick n =
    fun xs => Rapid.normalize (Reader.shiftPower (Rapid.iterate n (Reader.term xs))) := by
  funext xs
  unfold quick
  split
  · next h =>
    rw [h,no_word,Reader.shift_nil,Rapid.same_normalize,Machine.canonical (Shift.generated (Principal.level_std 1)),
      Machine.fixed (Principal.level_std 1)]
  · rfl

def readRaw (s : ZeroY.Expr) := Reader.build (quick s.values.length) (Cached.scan s)

theorem readRaw_eq (s : ZeroY.Expr) : raw s = readRaw s := by
  rw [readRaw,quick_eq];rfl

end R5Z.Short
