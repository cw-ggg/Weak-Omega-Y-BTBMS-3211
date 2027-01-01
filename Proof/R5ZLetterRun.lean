import R5ZLetterRunCap

/-! `letters(Y)` 从首个 4 起逐块扫描，`entry` 先执行完整的 `strong`。 -/
set_option autoImplicit false
namespace R5Z.LetterRun
open OmegaY.Normalization Scale
open OmegaY.Expansion Dynamics
open R5Z.Letter R5Z.StrongRun

variable {s t : Expr} {w : Blocks}

/-- 游标已到分隔符。把它计入当前块，从下一位寻找下一个 4。 -/
def scanStep (next : Word → Blocks) : Word → Blocks
  | [] => []
  | x :: xs =>
    let j := xs.idxOf 4
    (x :: xs.take j) :: next (xs.drop j)

def scan (n : ℕ) : Word → Blocks :=
  (List.replicate n ()).foldr (fun _ => scanStep) (fun _ => [])

def segments (ys : Word) : Blocks := scan ys.length ys

theorem scan_cut4 (ys : Word) (n : ℕ) (l : (ys.drop (ys.idxOf 4)).length ≤ n) :
    cut4 ys = (ys.take (ys.idxOf 4),scan n (ys.drop (ys.idxOf 4))) := by
  induction ys generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n => rw [scan,List.replicate_succ,List.foldr_cons];rfl
  | cons a xs ih =>
    rw [cut4_cons]
    by_cases e : a = 4
    · subst a
      rw [List.idxOf_cons_self,List.drop_zero,List.length_cons] at l
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [List.idxOf_cons_self,List.take_zero,List.drop_zero,scan,List.replicate_succ,
        List.foldr_cons,ih m (by rw [List.length_drop];omega)];rfl
    rw [List.idxOf_cons_ne xs e,List.drop_succ_cons] at l
    rw [ih n l,splitDigit,if_neg e,List.idxOf_cons_ne xs e,List.take_succ_cons,List.drop_succ_cons]

theorem segments_cut4 (ys : Word) :
    cut4 ys = (ys.take (ys.idxOf 4),segments (ys.drop (ys.idxOf 4))) :=
  scan_cut4 ys _ le_rfl

/-- 首段长于 2 时才试帽。块列空或帽不小于首块时插入。 -/
def letters (ys : Word) : Blocks :=
  let i := ys.idxOf 4
  let v := segments (ys.drop i)
  if 2 < i then addCap (capY (ys.take i)) v else v

def entry (ys : Word) : Blocks := letters (strong ys)

theorem letters_cut4 (ys : Word) : letters ys =
    if 2 < (cut4 ys).1.length then addCap (capY (cut4 ys).1) (cut4 ys).2 else (cut4 ys).2 := by
  rw [segments_cut4]
  simp only [List.length_take,min_eq_left List.idxOf_le_length];rfl

theorem segments_chunks (u : Letter.Strong s) :
    segments (s.val.drop (s.val.idxOf 4)) = chunks s := by
  have e : cut4 s.val = (1 :: 2 :: (cut4 (s.val.drop 2)).1,chunks s) := by
    obtain ⟨r,h⟩ := u.start
    unfold chunks
    rw [h,cut4_cons,cut4_cons];rfl
  exact congrArg Prod.snd ((segments_cut4 s.val).symm.trans e)

theorem head_length (s : Expr) : (headWord s).val.length = s.val.idxOf 4 :=
  List.length_take.trans (min_eq_left List.idxOf_le_length)

theorem letters_direct (u : Letter.Strong s) : DirectLetters s (letters s.val) := by
  unfold DirectLetters letters
  simp only [segments_chunks u]
  split
  · next h =>
      have e := head_length s
      rw [h] at e
      rw [if_neg (by simp at e;omega : ¬2 < s.val.idxOf 4)]
  next h =>
    have a := (decompose u).2.2.2.resolve_left h
    have b : 2 < s.val.idxOf 4 := by rw [← head_length]; exact a.wide
    rw [if_pos b]
    exact ⟨_,capY_direct a,rfl⟩

theorem letters_graph (u : Letter.Strong s) : letters s.val = w ↔ DirectLetters s w := by
  refine ⟨fun h => h ▸ letters_direct u,fun h => ?_⟩
  exact (letters_total u).unique ((direct_letters u).mp (letters_direct u)) ((direct_letters u).mp h)

theorem letters_equal (ys : Word) (l : 2 < ys.idxOf 4)
    (h : segments (ys.drop (ys.idxOf 4)) = capY (ys.take (ys.idxOf 4)) :: w) :
    letters ys = capY (ys.take (ys.idxOf 4)) :: capY (ys.take (ys.idxOf 4)) :: w := by
  simp only [letters,if_pos l,h,addCap_equal]

theorem correct (e : Epsilon s) : Entry s (entry s.val) :=
  ⟨output s e,(direct_strong e).mpr (output_graph e),letters_direct (output_spec e).1⟩

theorem graph (e : Epsilon s) : entry s.val = w ↔ Entry s w :=
  ⟨fun h => h ▸ correct e,fun p => (entry_total e).unique (correct e) p⟩

theorem spec (e : Epsilon s) : Pieces (entry s.val) ∧ Sorted (entry s.val) ∧
    entry s.val ≠ [] ∧ Admissible (entry s.val) := entry_spec e (correct e)

theorem order (e : Epsilon s) (f : Epsilon t) :
    Dynamics.Lex s t ↔ Before (entry s.val) (entry t.val) := entry_order e f (correct e) (correct f)

theorem rank_order (e : Epsilon s) (f : Epsilon t) :
    rank s < rank t ↔ Before (entry s.val) (entry t.val) := entry_rank e f (correct e) (correct f)

theorem image : Admissible w ↔ ∃! s : Expr, Epsilon s ∧ entry s.val = w := by
  have eq (s : Expr) : Epsilon s ∧ entry s.val = w ↔ Epsilon s ∧ Entry s w :=
    and_congr_right fun e => graph e
  simp only [eq]; exact entry_image

end R5Z.LetterRun
