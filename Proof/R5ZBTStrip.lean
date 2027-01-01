import R5ZBTMinimum

/-! 同层末路去最低链与重新补链。每个出现携带此刻的公用性。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS

abbrev Tagged := Bool × Column

def nextTagged (p : ℕ) (v : Tagged) : Option Tagged :=
  if v.1 then (nextMin p v.2).map (true,·) else none

def extra (p : ℕ) (v : Tagged) : List Tagged :=
  if v.1 then (closeLevel p v.2).map (true,·) else []

theorem extra_step {p : ℕ} {v d : Tagged} (e : nextTagged p v = some d) :
    extra p v = d :: extra (p+1) d := by
  rcases v with ⟨act,c⟩
  cases act with
  | false => simp [nextTagged] at e
  | true =>
    cases h : nextMin p c with
    | none => simp [nextTagged,h] at e
    | some a =>
      simp [nextTagged,h] at e
      subst d
      simp [extra,close_eq p c,h]

/-- 一个非空水平段，由原起点与已读的列确定末列实际编号。 -/
structure EndBlock where
  init : List Tagged
  last : Tagged

def EndBlock.cols (w : EndBlock) := w.init ++ [w.last]

def EndBlock.follow (w : EndBlock) (d : Tagged) : EndBlock := ⟨w.cols,d⟩

def EndBlock.finish (w : EndBlock) (base : ℕ) :=
  w.cols ++ extra (base+w.init.length) w.last

def EndBlock.forces (w : EndBlock) (base : ℕ) (d : Tagged) :=
  decide (nextTagged (base+w.init.length) w.last = some d)

theorem finish_forced (w : EndBlock) (base : ℕ) (d : Tagged) (h : w.forces base d = true) :
    (w.follow d).finish base = w.finish base := by
  have eq := extra_step (of_decide_eq_true h)
  rw [EndBlock.finish,EndBlock.finish,eq]
  simp [EndBlock.follow,EndBlock.cols,add_assoc]

/-- 状态第一分量为已读段，第二分量为删去当前连续强制尾后的段。
    每一步的删留只查紧前列。 -/
def record (base : ℕ) (s : EndBlock × EndBlock) (d : Tagged) : EndBlock × EndBlock :=
  let all := s.1.follow d
  (all,if s.1.forces base d then s.2 else all)

def scanEnds (base : ℕ) (v : Tagged) (t : List Tagged) :=
  let initial : EndBlock := ⟨[],v⟩
  t.foldl (record base) (initial,initial)

def strip (base : ℕ) (v : Tagged) (t : List Tagged) := (scanEnds base v t).2

theorem scan_spec (base : ℕ) (v : Tagged) (t : List Tagged) :
    let s := scanEnds base v t
    s.1.cols = v :: t ∧ s.2.finish base = s.1.finish base := by
  induction t using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton t d ih =>
    have eq : scanEnds base v (t ++ [d]) = record base (scanEnds base v t) d := by
      rw [scanEnds,List.foldl_append]; rfl
    rw [eq]
    constructor
    · change (scanEnds base v t).1.cols ++ [d] = _
      rw [ih.1]; rfl
    · simp only [record]
      split
      · rename_i h
        rw [finish_forced _ _ _ h]
        exact ih.2
      · rfl

/-- 水平段已经闭合时，补回所删尾链恰得原段。 -/
theorem finish_strip (base : ℕ) (v : Tagged) (t : List Tagged)
    (closed : let w := (scanEnds base v t).1
              extra (base+w.init.length) w.last = []) :
    (strip base v t).finish base = v :: t := by
  rw [strip,(scan_spec base v t).2,EndBlock.finish,closed,List.append_nil]
  exact (scan_spec base v t).1

end R5Z.BT
