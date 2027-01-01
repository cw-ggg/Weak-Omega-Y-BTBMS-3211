import R5ZSupportBTInterval

/-! 普通原生强项的实际反读定理。 -/
set_option maxHeartbeats 1600000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open scoped Ordinal
variable {x y a b : Cut} {d : Forest} {ds : List Forest}

theorem support_of_start (p : DoubleBlock d) (h : Admission a b d)
    (n : doubleRoot ∉ a.val.val.cols) (l : lift a.val.val ≤ d) :
    support d = a.val.val ∧ Least d a := by
  have k := primary_lower ((strong_raw _).mp h.1).1 p l
  refine ⟨floor_interval h.1 n p (best_gap h) (k.trans (best_primary p)) ?_,
    ⟨_,h⟩,fun _ _ u => support_lower p u h.1 n l⟩
  rw [← h.2.2];exact best_strict p h

theorem first_support (s : Strong x.val.val) (e : letters x.val.val = d :: ds) :
    support d = high x.val.val := by
  obtain ⟨a,k,v⟩ := high_origin s e
  rw [k]
  rcases hat_or_doubles s e with ⟨_,w,_⟩|⟨g,_⟩
  · rw [← w,k];exact cap_support v.1.1 v.1.2.1
  obtain ⟨b,y,t,h,_⟩ := first_admission s g
  obtain rfl := raw_injective (k.symm.trans t)
  exact (support_of_start (letters_block s (by rw [e];exact .head _)) h v.1.2.1 v.1.2.2).1

theorem first_origin (s : Strong x.val.val) (e : letters x.val.val = d :: ds) :
    ∃! a : Cut, support d = a.val.val ∧ Origin a d := by
  obtain ⟨a,k,v⟩ := high_origin s e
  exact ⟨a,⟨(first_support s e).trans k,v⟩,fun _ h => origin_unique h.2 v⟩

theorem first_lower (s : Strong x.val.val) (e : letters x.val.val = d :: ds)
    (h : Admission a b d) : support d ≤ a.val.val := by
  obtain ⟨t,⟨k,v⟩,_⟩ := first_origin s e
  rw [k]
  exact le_of_not_gt fun l => (support_lower (letters_block s (by rw [e];exact .head _)) h
    v.1.1 v.1.2.1 v.1.2.2).not_gt ((R5TriProbe.compare _ _).mpr l)

theorem first_least (s : Strong x.val.val) (e : letters x.val.val = d :: ds)
    (h : lift (high x.val.val) ≠ d) : ∃ a : Cut, support d = a.val.val ∧ Least d a := by
  obtain ⟨t,⟨k,v⟩,_⟩ := first_origin s e
  obtain ⟨g,_⟩ := (hat_or_doubles s e).resolve_left (fun b => h b.2.1)
  obtain ⟨a,b,r,u,_⟩ := first_admission s g
  obtain rfl := raw_injective (k.symm.trans ((first_support s e).trans r))
  exact ⟨_,support_of_start (letters_block s (by rw [e];exact .head _)) u v.1.2.1 v.1.2.2⟩

theorem join_letters (s : Strong x.val.val) : joinLetters (letters x.val.val) = x.val.val := by
  cases e : letters x.val.val with
  | nil =>
    have t : x.val.val = rootBT := by_contra fun u => letters_nonempty ⟨s,u⟩ e
    exact t.symm
  | cons d ds => rw [joinLetters,first_support s e,join_high s e]

theorem join_scan (s : Strong x.val.val) : joinLetters (scanLetters x.val.val) = x.val.val := by
  rw [scan_letters ((strong_raw _).mp s).1,join_letters s]

theorem epsilon_read (h : ω ^ R x = R x) :
    scanLetters x.val.val ≠ [] ∧ joinLetters (scanLetters x.val.val) = x.val.val := by
  have l := (leaf_iff x).mpr h
  rw [scan_letters ((strong_raw _).mp l.1).1]
  exact ⟨letters_nonempty l,join_letters l.1⟩
end R5ZSupportBT
