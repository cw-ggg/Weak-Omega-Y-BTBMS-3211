import R5ZSupportBT

/-! 严格截词与弱区叶的整词比较。叶的来源和最大值公式在本文件中是显式条件。 -/
set_option maxHeartbeats 1500000
namespace R5ZSupportBT
open BTBMS R5ZFan
open R5WReselectReview (Cut)
variable {a d : Forest} {u v w : List Forest}

def above (d : Forest) (u : List Forest) := u.takeWhile (fun t => decide (d < t))

theorem strict_compare (order : Desc (v ++ d :: w)) (free : d ∉ u) :
    u < v ++ d :: w ↔ above d u ≤ v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact iff_of_true List.Lex.nil le_rfl
    | cons b u =>
      have ne : b ≠ d := fun t => free (by rw [t];exact .head _)
      rw [List.nil_append,List.cons_lt_cons_iff,above,List.takeWhile_cons]
      split
      · next l =>
        have h := of_decide_eq_true l
        exact iff_of_false (fun r => h.not_gt (r.resolve_right (fun q => ne q.1)))
          (not_le.mpr (List.nil_lt_cons _ _))
      next l => exact iff_of_true (.inl ((not_lt.mp (mt decide_eq_true l)).lt_of_ne ne)) le_rfl
  | cons b v ih =>
    obtain ⟨h,k⟩ := List.pairwise_cons.mp order
    have le := h d (by simp)
    cases u with
    | nil => exact iff_of_true List.Lex.nil (le_of_not_gt (List.not_lt_nil _))
    | cons c u =>
      have ne : c ≠ d := fun t => free (by rw [t];exact .head _)
      rw [List.cons_append,List.cons_lt_cons_iff,above,List.takeWhile_cons]
      split
      · have z := ih k (u:=u) (fun t => free (.tail _ t))
        rw [← above,le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq,z,le_iff_lt_or_eq];tauto
      next l =>
        have y := (not_lt.mp (mt decide_eq_true l)).lt_of_ne ne
        exact iff_of_true (.inl (y.trans_le le)) (le_of_not_gt (List.not_lt_nil _))

def LeafFormula (L : Forest → Cut → Prop) (d : Forest) :=
  (∀ e, L d e → leaf e.val.val ∧ d ∉ letters e.val.val ∧
    above d (letters e.val.val) ≤ strictSupport d) ∧
  (strictSupport d = [] ∨ ∃ e, L d e ∧ strictSupport d = above d (letters e.val.val))

def LeafTest (L : Forest → Cut → Prop) (w : List Forest) :=
  ∀ d ∈ w, ∀ e, L d e → scanLetters e.val.val < w

theorem leaf_test {L : Forest → Cut → Prop} (o : Desc w)
    (h : ∀ d ∈ w, LeafFormula L d) : Test w ↔ LeafTest L w := by
  constructor
  · intro k d m e t
    obtain ⟨p,v,g⟩ := (h d m).1 e t
    obtain ⟨a,b,r⟩ := List.append_of_mem m
    rw [scan_letters ((strong_raw _).mp p.1).1,r]
    exact (strict_compare (by rw [← r];exact o) v).mpr (g.trans (k _ _ _ r))
  intro k a d b r
  have m : d ∈ w := by rw [r];simp
  rcases (h d m).2 with u|⟨e,t,u⟩
  · rw [u];exact le_of_not_gt (List.not_lt_nil _)
  obtain ⟨p,v,_⟩ := (h d m).1 e t
  have z := k d m e t
  rw [scan_letters ((strong_raw _).mp p.1).1,r] at z
  rw [u];exact (strict_compare (by rw [← r];exact o) v).mp z

theorem leaf_image {L : Forest → Cut → Prop} (n : w ≠ []) (v : ∀ d ∈ w, Native (best d))
    (j : ∀ d ∈ w, Pasting d) (h : ∀ d ∈ w, LeafFormula L d) :
    Image w ↔ Desc w ∧ (∀ d ∈ w, Supplied d) ∧ LeafTest L w := by
  rw [image_iff n v j]
  exact and_congr_right fun o => and_congr_right fun _ => leaf_test o h
end R5ZSupportBT
