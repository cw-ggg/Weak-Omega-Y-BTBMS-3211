import R5ZHZYCutShell
import R5ZHZYCutBlocks
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
theorem map_mono (c d : Nat) {w v : List Letter} (h : w ≤ v) :
    w.map (move c d) ≤ v.map (move c d) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  apply le_of_lt
  induction w generalizing v with
  | nil => cases v with
    | nil => exact (lt_irrefl _ h).elim
    | cons => exact List.nil_lt_cons _ _
  | cons x xs ih =>
    cases v with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
      exact (List.cons_lt_cons_iff.mp h).imp (fun t => strict_move c d t)
        (fun t => ⟨congrArg _ t.1,ih t.2.le t.2⟩)

theorem move_price (c d : Nat) (v : List Letter) :
    ν (v.map (move c d)) = (ν v).map (move c d) := by
  have aux (s : List Letter) (a : Letter) :
      push (s.map (move c d)) (move c d a) = (push s a).map (move c d) := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [List.map_cons]
      rcases le_or_gt a x with h | h
      · rw [push_keep ((strict_move c d).monotone h), push_keep h, List.map_cons, ih]
      · rw [push_erase (strict_move c d h), push_erase h]; rfl
  unfold ν
  suffices ∀ s, (v.map (move c d)).foldl push (s.map (move c d)) =
      (v.foldl push s).map (move c d) from this []
  induction v with
  | nil => intro s; rfl
  | cons a v ih => intro s; rw [List.map_cons,List.foldl_cons,List.foldl_cons,aux,ih]

theorem bound_shift (s : Row) (c t i : ℕ) : bound (s.map (shift c t)) i =
    (bound s i).map (move c t) := by
  rw [bound,bound,price,price,←List.map_take,←move_price]
  simp [letters,List.map_map,Function.comp_def,shift]

theorem Read.shifted (r : Read x Q) (hc : c < x) (t : ℕ) :
    Read (bump c t x) (Q.map (shift c t)) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact ⟨strict_bump _ _ (r.good _ ha).1,valid_move (r.good _ ha).2 _ _⟩
  rcases r.front with h|⟨p,a,s,rfl,hp,l⟩
  · omega
  exact .inr ⟨_,_,_,rfl,by dsimp [shift];unfold bump; split_ifs <;> omega,strict_move _ _ l⟩

theorem Read.seam (rs : Read c s) (rq : Read x Q) (hc : c < x) (t : ℕ) :
    Read (x+t) (seam c t s Q) := by
  have r := rq.shifted hc t
  rw [bump,if_neg (by omega : ¬ x < c)] at r
  refine ⟨?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with a|a
    · exact r.good _ a
    have h := rs.good _ (List.mem_of_mem_drop a)
    exact ⟨h.1.trans_le (by omega),valid_mono h.2 (by omega)⟩
  rcases r.front with h|⟨p,a,q,eq,hp,l⟩
  · omega
  exact .inr ⟨p,a,_,by rw [R5ZHZYCut.seam,eq,List.cons_append],hp,l⟩

theorem Hit.shifted (h : Hit s v p) (c t : ℕ) :
    Hit (s.map (shift c t)) (v.map (move c t)) (bump c t p) := by
  obtain ⟨i,hi,rfl,l⟩ := h
  refine ⟨i,by simpa using hi,by rw [List.getElem_map];rfl,?_⟩
  rw [bound_shift];exact map_mono _ _ l

theorem fixed (h : Good u s) (le : u ≤ c) (t : ℕ) : s.map (shift c t) = s := by
  conv_rhs => rw [←List.map_id s]
  apply List.map_congr_left
  intro a ha
  exact Prod.ext (if_pos ((h _ ha).1.trans_le le)) (move_fixed (valid_mono (h _ ha).2 le) _)

theorem bound_fixed (h : Good u s) (le : u ≤ c) (t i : ℕ) :
    (bound s i).map (move c t) = bound s i := by rw [←bound_shift,fixed h le]

theorem survive (hs : Good c s) (Q : Row) (t : ℕ) (hi : i < s.length)
    (hc : cursor (letters s) (letters Q) ≤ i) (le : v ≤ bound s (i+1)) :
    Hit (seam c t s Q) v s[i].1 := by
  let k := cursor (letters s) (letters Q)
  have hk : k ≤ i := hc
  have mem : (seam c t s Q)[Q.length + (i-k)]? = some s[i] := by
    rw [seam, List.getElem?_append_right (by simp), List.length_map,
      Nat.add_sub_cancel_left, survivors, List.getElem?_drop, show cursor (letters s) (letters Q) +
        (i-k) = i by change k + (i-k) = i; omega, List.getElem?_eq_getElem hi]
  obtain ⟨hidx,e⟩ := List.getElem?_eq_some_iff.mp mem
  refine ⟨_,hidx,congrArg Prod.fst e,?_⟩
  rw [bound_eq,seam,seam_boundary hs Q t i hc hi,←bound_eq]; exact le
theorem donor (hs : Good c s) (Q : Row) (t : ℕ) (h : Hit s v p) :
    Hit (seam c t s Q) v p ∨ v ≤ price Q := by
  obtain ⟨i,hi,rfl,l⟩ := h
  rcases le_or_gt (cursor (letters s) (letters Q)) i with a|a
  · exact .inl (survive hs Q t hi a l)
  rw [bound_eq] at l
  exact .inr (l.trans ((raw_skip_donor_iff _ _ i (by simpa [letters] using hi)).mp a))

theorem seam_parent (hs : Good c s) (lt : price Q < β) (h : Hit (seam c 0 s Q) β p) : p < c := by
  have eq : shift c 0 = id := by
    funext a; simp [shift,bump]
  rw [seam,eq,List.map_id] at h
  obtain ⟨i,hi,rfl,l⟩ := h
  rcases lt_or_ge i Q.length with a|a
  · rw [bound,List.take_append_of_le_length a] at l
    have le := bound_mono Q a le_rfl
    rw [bound,bound,List.take_length] at le
    exact (lt.not_ge (l.trans le)).elim
  rw [List.getElem_append_right a]
  exact (hs _ (List.mem_of_mem_drop (List.getElem_mem _))).1

theorem slide_root (hc : c < x) (b : ℕ) : slide x c (b+1) c = x + b*(x-c) := by
  rw [slide,bump,if_neg (lt_irrefl _),Nat.succ_mul];omega

theorem slide_x (hc : c < x) (b : ℕ) : slide x c b x = x + b*(x-c) := by
  rw [slide,bump,if_neg (by omega)]

@[simp] theorem slide_zero (x c i : ℕ) : slide x c 0 i = i := by simp [slide,bump]
@[simp] theorem rename_zero (x c : ℕ) (v : Word) : rename x c 0 v = v := by simp [rename]
end R5ZHZYCut
