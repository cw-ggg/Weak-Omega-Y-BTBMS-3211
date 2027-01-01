import R5ZHistLocalConcat
/-! 从实写删段和同胞序推出删冠后的边界，逐个比较尚留同胞。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem deleted (h : t.cut x b ≠ t.kept) :
    t.cut x b = t.kept ++ crown x b t.fee t.kept :: t.child x := by
  unfold Patch.cut at h ⊢;split <;> simp_all

theorem move_first_price (h : Host A b) (er : Early A.length s) (d : ℕ) :
    priceRow (A.length+1+d) (move (A.length+1) d (headColumn A.length (A.length+1) b s)) =
    priceRow (A.length+1) (headColumn A.length (A.length+1) b s) :=
  place_price d (reply_earlier h.ear er)

theorem suffix_cost (h : Host A b) (w : Write A b t) (ord : Ranked (A.length+1) t.before.cols)
    (e : t.suffix.cols = P ++ c::R) (m : paysFirst c A.length) :
    tokens (priceRow (A.length+1+P.length) c) ≤ tokens (priceRow (A.length+1)
      (headColumn A.length (A.length+1) b t.fee)) := by
  let d := (t.cut A.length b).length
  let z := A.length+1
  apply (price_shift_le (Nat.le_add_right z _) le_rfl d _ _).mp
  rw [move_first_price h w.key.1,← crown_price w.key.1 b t.kept]
  have yh := first_crown w.key.1 w.key.2.2 b t.kept
  have u := (first_fixed d).mpr m
  have l := w.tail
  rw [PhysBT.shift_cols,e,List.map_append,List.map_cons,← List.append_assoc] at l
  have r := w.read.layout
  let W := P.map (move z d)
  have eq : t.kept ++ crown A.length b t.fee t.kept :: t.rest =
      (t.cut A.length b ++ W) ++ move z d c :: R.map (move z d) := r.symm.trans l
  have len : t.kept.length ≤ (t.cut A.length b ++ W).length := by
    simp only [List.length_append,Patch.cut];split <;> simp ;omega
  rw [show A.length+1+P.length+d=A.length+1+(t.cut A.length b ++ W).length by simp [W,d];omega]
  rcases locate eq with ⟨U,y,_⟩|⟨y,g,_⟩|⟨U,y,v⟩
  · rw [y,List.length_append,List.length_cons] at len;omega
  · rw [y,g]
  have o := ord _ _ _ r _ yh _ _ _ v u
  rw [y,List.length_append,List.length_append,List.length_singleton]
  simpa only [Nat.add_assoc] using o

theorem suffix_first (w : Write A b t) (o : Current A b t.before) (e : t.suffix.cols = c::R)
    (k : paysFirst c p) : p ≤ A.length := by
  have l := w.tail
  rw [PhysBT.shift_cols,e,List.map_cons] at l
  have m := first_lt (row_at o.fit.2 l).1 ((first_moved _ _).mpr k)
  rw [shiftVal] at m;split at m <;> omega

theorem first_lower (m : paysFirst c p) (l : p < x) (h : paysFirst a x) (y z : ℕ) :
    tokens (priceRow y c) ≤ tokens (priceRow z a) := by
  cases c with
  | nil => exact nil_le_list _
  | cons v c =>
    cases a with
    | nil => contradiction
    | cons b a =>
      have t : v.1 < b.1 := (Option.some.inj m).trans_lt (l.trans_eq (Option.some.inj h).symm)
      exact le_of_lt (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl t)))

theorem after_ranked (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (ord : Ranked (A.length+1) t.before.cols) : SiblingAfter A.length b t := by
  intro _ c hc
  rw [price_le (A.length+1)]
  obtain ⟨R,e⟩ := List.head?_eq_some_iff.mp hc
  cases c with
  | nil => exact nil_le_list _
  | cons v c =>
    have m : paysFirst (v::c) v.1 := rfl
    rcases (suffix_first w o e m).eq_or_lt with y|y
    · exact suffix_cost (P := []) h w ord e (y ▸ m)
    exact first_lower m y (first_crown w.key.1 w.key.2.2 b []) _ _

end R5Z.HistLocal
