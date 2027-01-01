import R5ZPasteInstall

/-! 跨过一个真列前缀时，若出口没有进入内号，已有最后整块的下一份。 -/
set_option maxHeartbeats 1600000
namespace R5ZPaste.Period
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (bare duo code child)
open R5WReselectReview (Cut)
variable {a b : Expr} {c d : Column} {p n j w i : ℕ} {cs xs ts bs ys : List Column}

theorem above (h : Scope.top Scope.start 0 b p) : ∀ d ∈ b.columns.drop p, p ≤ Scope.headP d := by
  induction b using Expr.rec (motive_2:=fun _ => True) with
  | nil => simp [Expr.columns]
  | snoc b c ih _ =>
    rw [Scope.top,Scope.nextA] at h
    rw [Expr.columns]
    rcases le_or_gt p b.columns.length with l|l
    · obtain ⟨v,w⟩ := h.resolve_left (by omega)
      rw [List.drop_append_of_le_length l]
      intro d t
      rcases List.mem_append.mp t with t|t
      · exact ih w _ t
      obtain rfl := List.mem_singleton.mp t;exact v
    rw [List.drop_eq_nil_of_le (by rw [List.length_append,List.length_singleton];omega)];simp
  | _ => intros;trivial

theorem lifted (h : p ≤ Scope.headP d) (v : 0 < p) (l : 0 < n) :
    1 < Scope.headP (raiseColumn p n d) := by
  rw [Scope.headP,raised_entries,Scope.baseOf]
  rw [Scope.headP,Scope.baseOf] at h
  cases e : d.entries with
  | nil => rw [e] at h;exact (Nat.not_lt_of_ge h v).elim
  | cons x xs =>
    rw [e] at h
    change p ≤ x.1 at h
    change 1 < bump p n x.1
    rw [bump,if_neg h.not_gt];omega
theorem flat_duo {s : List Entry} (h : s.map (fun a => (a.1,raise p n a.2)) = duo.entries) :
    s = duo.entries := by
  have f : ∀ a ∈ s, (a.1,raise p n a.2) = a := by
    intro a l
    have t := List.mem_map_of_mem (f:=fun a : Entry => (a.1,raise p n a.2)) l
    rw [h] at t
    obtain ⟨i,b⟩ := a
    cases b with
    | nil => rfl
    | snoc => simp [duo,bare,Column.entries,raise] at t
  simpa using (List.map_congr_left f).symm.trans h

mutual
  theorem again (p i w : ℕ) (b : Expr) : raise (p+i) w (raise p i b) = raise p (i+w) b := by
    cases b with
    | nil => rfl
    | snoc b c => rw [raise,raise,raise,again _ _ _ b,againCol _ _ _ c]
  theorem againCol (p i w : ℕ) (c : Column) : raiseColumn (p+i) w (raiseColumn p i c) =
      raiseColumn p (i+w) c := by
    cases c with
    | nil => rfl
    | snoc c q e =>
      rw [raiseColumn,raiseColumn,raiseColumn,again _ _ _ e,againCol _ _ _ c]
      congr 1;unfold bump;split_ifs <;> omega
end

def Internal (xs : List Column) := ∀ c ∈ xs, 1 < Scope.headP c

def Last (xs : List Column) (i : ℕ) := xs[i]? = some duo ∧ Internal (xs.drop (i+1))

noncomputable def next (xs : List Column) (i : ℕ) :=
  duo :: (xs.drop (i+1)).map (raiseColumn (i+1) (xs.length-i))

noncomputable def head (p w j : ℕ) (c : Column) (s : List Entry) :=
  Column.ofEntries (c.entries.map (raised p (j*w)) ++ s.map (fun a => (a.1,raise p ((j+1)*w) a.2)))

theorem last_eq (h : Last xs i) (e : xs = bs ++ c :: ts) (m : Scope.headP c ≤ 1) (k : Internal ts) :
    i = bs.length ∧ c = duo := by
  have q : xs[bs.length]? = some c := by simp [e]
  have v := h.1
  rcases lt_trichotomy i bs.length with l|l|l
  · have z := h.2 c (List.mem_of_getElem? (i:=bs.length-(i+1)) (by
      rw [List.getElem?_drop,Nat.add_sub_of_le l,q]))
    omega
  · rw [l,q] at v;exact ⟨l,Option.some.inj v⟩
  have z := k duo (List.mem_of_getElem? (i:=i-(bs.length+1)) (by
    rw [e,List.getElem?_append_right l.le,show i-bs.length = i-(bs.length+1)+1 by omega,
      List.getElem?_cons_succ] at v;exact v))
  exact ((lt_irrefl 1) z).elim

theorem seam {s : List Entry} (h : Last xs i) (e : xs = bs ++ head p w j c s :: ts)
    (k : Internal ts) (l : 0 < p) (u : 0 < w) (lim : p ≤ Scope.baseOf (c.entries ++ [(p,a)]))
    (m : Scope.headP (head p w (j+1) c s) ≤ 1) :
    i = bs.length ∧ head p w (j+1) c s = duo := by
  rw [Scope.headP,head,TBMS.Geometry.entries_of_list] at m
  cases z : c.entries with
  | nil =>
    have b : Scope.headP (head p w j c s) ≤ 1 := by
      rw [Scope.headP,head,TBMS.Geometry.entries_of_list,z]
      rw [z] at m
      cases s <;> exact m
    obtain ⟨f,g⟩ := last_eq h e b k
    have q := congrArg Column.entries g
    rw [head,TBMS.Geometry.entries_of_list,z,List.map_nil,List.nil_append] at q
    refine ⟨f,column_eq ?_⟩
    rw [head,TBMS.Geometry.entries_of_list,z,flat_duo q];rfl
  | cons v vs =>
    rw [z] at lim m
    change p ≤ v.1 at lim
    change bump p ((j+1)*w) v.1 ≤ 1 at m
    rw [bump,if_neg lim.not_gt] at m
    have : 0 < (j+1)*w := Nat.mul_pos (Nat.succ_pos j) u;omega
end R5ZPaste.Period
