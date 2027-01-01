import R5ZBTZoneShort

/-! 原生强表在半开区间 [A,A+d) 上有相同的严格截词。这里不要求 A+d 标准。 -/
set_option maxHeartbeats 1600000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
variable {a e : Cut} {d b : Forest} {u v : List Forest}

theorem above_mono (d : Forest) (l : u ≤ v) : above d u ≤ above d v := by
  induction u generalizing v with
  | nil => exact le_of_not_gt (List.not_lt_nil _)
  | cons x xs ih =>
    cases v with
    | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
    | cons y ys =>
      rw [above,above,List.takeWhile_cons,List.takeWhile_cons]
      split
      · next h =>
        have m := cons_cases l
        have k : x ≤ y := m.elim le_of_lt (fun z => z.1.le)
        rw [if_pos (decide_eq_true ((of_decide_eq_true h).trans_le k))]
        rcases m with t|⟨rfl,t⟩
        · exact le_of_lt (List.Lex.rel t)
        exact List.cons_le_cons _ (ih t)
      exact le_of_not_gt (List.not_lt_nil _)

theorem above_stop (l : b ≤ d) (u v : List Forest) : above d (u ++ b :: v) = above d u := by
  induction u with
  | nil => rw [List.nil_append,above,List.takeWhile_cons,if_neg (by simpa using l)];rfl
  | cons c u ih =>
    rw [List.cons_append,above,above,List.takeWhile_cons,List.takeWhile_cons]
    split
    · exact congrArg (c :: ·) ih
    rfl

theorem cap_stop (l : b ≤ d) (c : Forest) (u v : List Forest) :
    above d (prepend c (u ++ b :: v)) = above d (prepend c u) := by
  cases u with
  | nil =>
    rw [List.nil_append,prepend,prepend];split
    · exact above_stop l [c] v
    next h =>
      have z : c ≤ d := (lt_of_not_ge h).le.trans l
      exact (above_stop l [] v).trans (above_stop z [] []).symm
  | cons x u =>
    rw [List.cons_append,prepend,prepend];split
    · exact above_stop l (c::x::u) v
    exact above_stop l (x::u) v

theorem above_le (s : Strong a.val.val) (t : Strong e.val.val) (l : e.val.val ≤ a.val.val) :
    above d (letters e.val.val) ≤ above d (letters a.val.val) := by
  apply above_mono
  rcases l.eq_or_lt with f|f
  · rw [f]
  exact (letters_strict t s f).le

theorem interval (p : DoubleBlock d) (s : Strong a.val.val) (t : Strong e.val.val)
    (k : a.val.val ≤ e.val.val) (l : e.val.val < adjoin a.val.val d) :
    above d (letters e.val.val) = above d (letters a.val.val) := by
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  rw [← id a.val.val,← id e.val.val,board_le] at k
  rw [adjoin,← id e.val.val,board_lt] at l
  obtain ⟨cs,g,w⟩ := board_interval k l
  cases cs with
  | nil =>
    rw [List.append_nil] at g
    rw [← id e.val.val,g,id]
  | cons c cs =>
    have clean := ((strong_raw _).mp s).1
    have clean' := ((strong_raw _).mp t).1
    have pos := width_pos (R5Global.Ordinary.positive clean)
    have gap : Gap e.val.val := by intro i h;rw [← h.restore,mapped_shift h.pos]
    obtain ⟨n,y⟩ := next_smaller pos p gap g w
    have b : c = doubleRoot := by
      obtain ⟨_,z⟩ := (p.shifted (a.val.val.cols.length-1)).start
      rw [z] at w
      have r : tokens c ≤ tokens doubleRoot :=
        (List.cons_lt_cons_iff.mp w).elim le_of_lt (fun u => u.1.le)
      have j : c ∈ e.val.val.cols.tail := by
        rw [g,List.tail_append_of_ne_nil (List.length_pos_iff.mp pos)];simp
      rcases shortest r with rfl|rfl|h
      · obtain ⟨_,q,f⟩ := clean_cols clean'
        rw [q,List.tail_cons] at j;exact (f j).elim
      · exact (t.2 (List.mem_of_mem_tail j)).elim
      exact h
    subst c
    have hi : high e.val.val = high a.val.val := by
      rw [high,cut,high,cut,g]
      by_cases u : doubleRoot ∈ a.val.val.cols
      · rw [List.idxOf_append_of_mem u,List.take_append_of_le_length List.idxOf_le_length]
      rw [List.idxOf_append_of_notMem u,List.idxOf_cons_self,Nat.add_zero,List.take_left,
        List.idxOf_eq_length_iff.mpr u,List.take_length]
    have h : isDouble (scanAt e.val.val a.val.val.cols.length) = true := by
      have j : e.val.val.cols[a.val.val.cols.length]? = some doubleRoot := by simp [g]
      rw [scan_site (double_at j)];exact (front (double_at j)).mpr j
    rw [letters,letters,← cut_len,← cut_len,hi,doubles,← scan_blocks clean',scan_append clean g n,
      List.filter_append,List.filter_cons,if_pos h,← doubles]
    split
    · exact cap_stop y.le _ _ _
    exact above_stop y.le _ _

theorem below (p : DoubleBlock d) (s : Strong a.val.val) (t : Strong e.val.val)
    (l : e.val.val < adjoin a.val.val d) :
    above d (letters e.val.val) ≤ above d (letters a.val.val) := by
  rcases le_total e.val.val a.val.val with k|k
  · exact above_le s t k
  exact (interval p s t k l).le

theorem support_prefix (p : Supplied d) : (support d).cols <+: (best d).cols := by
  rcases p.2 with ⟨_,_,g⟩|⟨_,h,w,rfl⟩
  · exact (support_min p.1 g).1
  rw [cap_support h w,cap_best ((strong_raw _).mp h).1]

theorem material_lt (p : Supplied d) : best d < adjoin (support d) d := by
  rcases p.2 with ⟨_,_,g⟩|⟨a,h,w,rfl⟩
  · exact (support_min p.1 g).2.1
  rw [cap_support h w]
  apply supplied_below p (cap_support h w) h _ le_rfl
  exact fun _ m => (strict_piece p (cap_support h w) m).le
end R5ZBTZone
