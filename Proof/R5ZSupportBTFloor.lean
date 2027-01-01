import R5ZSupportBTCap

/-! 全高起点的截块、反读与最小性。 -/
set_option maxHeartbeats 1800000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open R5TriProbe (R)
variable {x y a b : Cut} {d e : Forest} {ds : List Forest} {i j : ℕ}

theorem high_above (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols)
    (p : DoubleBlock d) (m : e ∈ blocks x.val.val) : d < e := by
  obtain ⟨i,h,rfl⟩ := member ((strong_raw _).mp s).1 m
  obtain ⟨c,g,f⟩ := h
  obtain ⟨v,w⟩ := List.getElem?_eq_some_iff.mp g
  have y := raw_block (x:=x) (i:=i) (cs:=x.val.val.cols.drop (i+1))
    (by rw [List.drop_eq_getElem_cons v,w]) f
  apply (shift_lt_shift 1 (i-1)).mp
  obtain ⟨cs,k⟩ := (p.shifted (i-1)).start
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  rw [y,← id (shift _ _ _),k,board_lt]
  apply List.Lex.rel
  by_contra! l
  rcases shortest l with rfl|rfl|rfl
  · obtain ⟨_,_,j⟩ := f;contradiction
  · exact s.2 (List.mem_of_getElem? g)
  exact u (List.mem_of_getElem? g)

theorem floor_high (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols)
    (p : DoubleBlock d) : floorAt d x.val.val = x.val.val := by
  have k := ((strong_raw _).mp s).1
  have h := List.takeWhile_append_of_pos (p:=fun e => decide (d ≤ e)) (l₁:=blocks x.val.val)
    (l₂:=[]) (fun e m => decide_eq_true (high_above s u p m).le)
  rw [List.append_nil,List.takeWhile_nil,List.append_nil] at h
  rw [floorAt,scan_blocks k,h];exact emit_blocks k

theorem cap_support (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols) :
    support (lift x.val.val) = x.val.val := by
  have k := ((strong_raw _).mp s).1
  rw [support,cap_best k,floor_high s u (lift_block k)]

def joinLetters : List Forest → Forest
  | [] => rootBT
  | d::ds => joinAt (support d) d ds

theorem join_hat (s : Strong x.val.val) (e : letters x.val.val = d :: ds)
    (h : lift (high x.val.val) = d) : joinLetters (letters x.val.val) = x.val.val := by
  obtain ⟨a,k,u,_,n⟩ := high_spec s
  have b : support d = high x.val.val := by rw [← h,k,cap_support u n]
  rw [e,joinLetters,b,join_high s e]

theorem cap_least (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols)
    (h : Admission x y (lift x.val.val)) :
    Least (lift x.val.val) x ∧ support (lift x.val.val) = x.val.val :=
  ⟨⟨⟨_,h⟩,fun _ _ v => support_lower (lift_block ((strong_raw _).mp s).1) v s u le_rfl⟩,
    cap_support s u⟩

theorem primary_sandwich (s : Strong x.val.val) (e : letters x.val.val = d :: ds) :
    high x.val.val ≤ primary d ∧ primary d ≤ best d ∧ best d ≤ x.val.val := by
  obtain ⟨a,k,u⟩ := high_origin s e
  have p := letters_block s (by rw [e];exact .head _)
  rw [k]
  refine ⟨primary_lower ((strong_raw _).mp u.1.1).1 p u.1.2.2,best_primary p,?_⟩
  rcases hat_or_doubles s e with ⟨_,h,_⟩|⟨q,_⟩
  · obtain ⟨b,j,t,l,_⟩ := high_spec s
    rw [← h,j,cap_best ((strong_raw _).mp t).1]
    exact le_of_not_gt (fun v => l.not_gt ((R5TriProbe.compare _ _).mpr v))
  obtain ⟨_,_,_,h,l⟩ := first_admission s q
  exact (best_admitted h).trans (le_of_not_gt (fun v => l.not_gt ((R5TriProbe.compare _ _).mpr v)))
end R5ZSupportBT
