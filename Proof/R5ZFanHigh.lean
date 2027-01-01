import R5ZFanGuard

/-! 全高截断的单调性及按双裸分界的严格比较。 -/
set_option maxHeartbeats 1300000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {x y : Cut} {cs ds : List Column}

def tall (c : Column) := decide (tokens doubleRoot < tokens c)

theorem high_tall (s : Strong x.val.val) :
    high x.val.val = .node ([] :: x.val.val.cols.tail.takeWhile tall) := by
  obtain ⟨a,e,k,_,u⟩ := high_spec s
  obtain ⟨cs,v,n⟩ := clean_cols ((strong_raw _).mp k).1
  have w : ∀ b ∈ cs, tall b = true := by
    intro b m
    rw [tall,decide_eq_true_eq]
    by_contra! z
    rcases shortest z with rfl|rfl|rfl
    · exact n m
    · exact k.2 (by rw [v];exact .tail _ m)
    exact u (by rw [v];exact .tail _ m)
  have t : x.val.val.cols = [] :: cs ++ x.val.val.cols.drop (cut x.val.val) := by
    rw [← v,← e,high,Tree.cols,List.take_append_drop]
  rw [e,← show Tree.node a.val.val.cols = a.val.val by cases a.val.val;rfl,v]
  nth_rw 1 [t]
  rw [List.cons_append,List.tail_cons,List.takeWhile_append_of_pos w]
  rcases (cut_spec x.val.val).2 with f|⟨_,f⟩
  · rw [f,List.takeWhile_nil,List.append_nil]
  rw [f,List.takeWhile_cons,if_neg (by simp [tall]),List.append_nil]

theorem high_self (h : doubleRoot ∉ x.val.val.cols) :
    high x.val.val = x.val.val := by
  rw [high,cut,List.idxOf_eq_length_iff.mpr h,List.take_length];cases x.val.val;rfl

theorem tall_mono (l : board cs ≤ board ds) :
    board (cs.takeWhile tall) ≤ board (ds.takeWhile tall) := by
  induction cs generalizing ds with
  | nil => exact le_of_not_gt (List.not_lt_nil _)
  | cons c cs ih =>
    cases ds with
    | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
    | cons d ds =>
      have t := cons_cases (show tokens c :: board cs ≤ tokens d :: board ds from l)
      rw [List.takeWhile_cons,List.takeWhile_cons]
      split
      · next h =>
        have a : tokens c ≤ tokens d := t.elim le_of_lt (fun z => z.1.le)
        have u : tall d = true := decide_eq_true ((show tokens doubleRoot < tokens c from of_decide_eq_true h).trans_le a)
        rw [if_pos u]
        rcases t with f|⟨e,k⟩
        · exact le_of_lt (List.Lex.rel f)
        obtain rfl := tokens_inj e
        exact List.cons_le_cons _ (ih k)
      exact le_of_not_gt (List.not_lt_nil _)

theorem high_mono (s : Strong x.val.val) (t : Strong y.val.val) (l : x.val.val ≤ y.val.val) :
    high x.val.val ≤ high y.val.val := by
  rcases l.eq_or_lt with e|k
  · rw [e]
  have u := (board_lt _ _).mp (tail_lt ((strong_raw _).mp s).1 ((strong_raw _).mp t).1 k)
  rw [high_tall s,high_tall t,board_le]
  exact List.cons_le_cons _ (tall_mono u.le)

theorem first_cap (n : 1 < cut x.val.val) :
    ∃ d ds, letters x.val.val = d :: ds ∧ lift (high x.val.val) ≤ d := by
  rw [letters,if_pos n]
  cases doubles x.val.val with
  | nil => exact ⟨_,_,rfl,le_rfl⟩
  | cons d ds =>
    rw [prepend];split
    · exact ⟨_,_,rfl,le_rfl⟩
    next h => exact ⟨_,_,rfl,(lt_of_not_ge h).le⟩

theorem high_change (s : Strong x.val.val) (t : Strong y.val.val) (l : high x.val.val < high y.val.val) :
    letters x.val.val < letters y.val.val := by
  obtain ⟨b,e,k,_,z⟩ := high_spec t
  have r : x.val.val < b.val.val := by
    by_contra! u
    have w := high_mono k s u
    rw [high_self z,← e] at w
    exact l.not_ge w
  have q : 1 < cut y.val.val := by
    by_contra! h
    have p := cut_pos ((strong_raw _).mp t).1
    have a := cut_len y.val.val
    rw [e] at a
    obtain ⟨ds,v,_⟩ := clean_cols ((strong_raw _).mp k).1
    rw [v,List.length_cons] at a
    obtain rfl := List.length_eq_zero_iff.mp (show ds.length = 0 by omega)
    have f := tail_lt ((strong_raw _).mp s).1 ((strong_raw _).mp k).1 r
    rw [v,board_lt] at f
    exact List.not_lt_nil _ f
  obtain ⟨d,ds,g,w⟩ := first_cap q
  rw [e] at w
  rw [g]
  cases a : letters x.val.val with
  | nil => exact List.Lex.nil
  | cons f fs => exact List.Lex.rel ((letters_guard s (by rw [a];exact .head _) ((strong_raw _).mp k).1 r).trans_le w)
end R5ZFan
