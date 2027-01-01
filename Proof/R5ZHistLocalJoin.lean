import R5ZHistLocalTransfer
/-! 保留、删除两支同用低段的退号等式。写回接缝右边的首列不能再付款给左边新列。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem earlier_upper (m : mark (priceRow z c) = some i) (u : Earlier z a) :
    single a ≤ single (full z c i) := by
  rw [price_le (z+1),full,head_relative (by omega) _ (due_early _),reply]
  apply le_of_lt
  have pos : [] < due (priceRow z c) i := lt_of_le_of_lt (nil_le_list _) (due_above m)
  refine higher_bill (R := priceRow (z+1) a) ?_ pos _
  intro v mem
  obtain ⟨r,g,rfl⟩ := List.mem_map.mp mem
  exact u _ g

theorem join_ceilings (left : Ceilings A P) (right : Ceilings (A ++ P) R)
    (ear : ∀ c, R.head? = some c → Earlier A.length c) : Ceilings A (P ++ R) := by
  induction P generalizing A with
  | nil => simpa using right
  | cons a P ih =>
    obtain ⟨u,t⟩ := ceilings_cons.mp left
    refine ceilings_cons.mpr ⟨?_,ih t (by simpa using right) ?_⟩
    · intro pub i m v f
      cases P with
      | nil => exact earlier_upper m (ear _ f)
      | cons b P => exact u pub i m _ f
    intro c h v y
    exact (ear c h _ y).trans (by simp)

theorem suffix_fit (k : Write A b t) (fit : Fit (A.length+1) t.before) :
    Fit (A.length+1) t.suffix := by
  rw [← unpack t.before,k.tail,fit_append,unpack,fit_shift le_rfl] at fit
  exact fit.2

theorem suffix_ear (k : Write A b t) (fit : Fit (A.length+1) t.before)
    (f : (shift (A.length+1) d t.suffix).cols.head? = some c) : Earlier (A.length+1) c := by
  rw [PhysBT.shift_cols,List.head?_map] at f
  obtain ⟨a,y,rfl⟩ := Option.map_eq_some_iff.mp f
  obtain ⟨T,e⟩ := first_of y
  have u := (suffix_fit k fit).2
  rw [e] at u
  have r := (u _ _ _ (here _ [] _ _)).1
  intro v m
  rw [move,mapCol_eq_map] at m
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
  have l : g.1 < A.length+1 := r _ h
  change shiftVal (A.length+1) d g.1 < _
  rw [shiftVal,if_neg l.not_ge];exact l

theorem receive_checks (h : Host A b) (w : Write A b t) (fit : Fit (A.length+1) t.before)
    (old : Ceilings (A ++ [b]) t.before.cols) :
    ActualCap (A.length+1) (headColumn A.length (A.length+1) b t.fee) t.read ∧
    Receipt (A.length+1) (headColumn A.length (A.length+1) b t.fee) t.read := by
  have u := (ceilings_cons.mp (read_ceilings h w.read w.key.1 old)).1
  have eq := upper_checks u (crown_public h w.key.1 w.key.2.1 w.key.2.2)
  rw [List.length_append,List.length_singleton] at eq
  exact eq (reply_earlier h.ear w.key.1) (w.read.fit fit).2

theorem write_ceilings (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (old : Ceilings (A ++ [b]) t.before.cols)
    (weak : Weak A.length (receive A b t.fee).length t.read) :
    Ceilings (A ++ [b]) (t.result A.length).cols := by
  have v := (ceilings_cons.mp (read_ceilings h w.read w.key.1 old)).2
  have g := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have s := w.read.seal_projection h.sound w.key.1 w.key.2.1 w.key.2.2 o.closed o.fit.1 weak w.close
  have u := project_ceilings ⟨g.size.le,g.len,g.active⟩ (w.read.formed o.fit.1) w.close s v
  refine join_ceilings u ?_ (fun _ f => by simpa using suffix_ear w o.fit f)
  rw [w.tail] at old
  have gap (P : Stack) := gap_insert h.sound (by simp) P
  simp only [List.length_append,List.length_singleton] at gap
  have r := ceilings_drop old
  rw [PhysBT.shift_cols,ceilings_move (gap _)] at r
  rw [PhysBT.shift_cols,ceilings_move (gap _)]
  exact r

end R5Z.HistLocal
