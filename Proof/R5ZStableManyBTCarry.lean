import R5ZStableManyBTBalance
import R5ZStableManyBTSplice
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 沿后缀走回插入段以前的任意旧根，实读和改号可逆。 -/
theorem walk_uninsert (h : Sound A) (k : p < (A ++ U).length)
    (r : Walk (History.insert A P U) (fees A.length P.length Q) (shiftVal A.length P.length x)
      (shiftVal A.length P.length p)) : Walk (A ++ U) Q x p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    generalize e : shiftVal A.length P.length p = j at r
    cases r with
    | stop => rw [(ker_shiftVal_strictMono _ _).injective e];exact .stop
    | next t s v =>
      rw [← e,insert_read h _ k,moved_send] at s
      obtain ⟨q,u,rfl⟩ := Option.map_eq_some_iff.mp s
      rw [← e] at t
      have lt := (ker_shiftVal_strictMono _ _).lt_iff_lt.mp t
      exact .next lt u (ih q lt (lt.trans k) v)

theorem exit_uninsert (h : Sound A)
    (e : Exit (History.insert A P U) (move A.length P.length c) i (shiftVal A.length P.length x)) :
    Exit (A ++ U) c i x := by
  rw [Exit,insert_size,moved_inner _ (by simp : A.length ≤ (A ++ U).length)] at e
  simp only [moved_due,moved_parent] at e
  obtain ⟨_,m,l,v,f,g⟩ := e
  obtain ⟨p,t,rfl⟩ := Option.map_eq_some_iff.mp m
  have y : p < (A ++ U).length := by rw [List.length_append] at l ⊢;rw [shiftVal] at l;split at l <;> omega
  have a := walk_uninsert h y v
  refine ⟨p,t,y,a,?_,?_⟩
  · intro u r
    rw [moved,← List.map_drop] at f
    exact (ker_shiftVal_strictMono _ _).lt_iff_lt.mp (f _ (List.mem_map.mpr ⟨_,r,rfl⟩))
  rw [insert_read h _ ((walk_le a).trans_lt y),moved_rest,moved,← List.map_drop] at g
  exact moved_inj _ _ g

theorem insert_req (h : Sound A) (l : x < A.length) :
    ReturnAt x b (History.insert A P U) (move A.length P.length c) i ∧
      Ordinary x b (due (priceRow (History.insert A P U).length (move A.length P.length c)) i) ↔
    ReturnAt x b (A ++ U) c i ∧ Ordinary x b (due (priceRow (A ++ U).length c) i) := by
  have eq : shiftVal A.length P.length x = x := by rw [shiftVal,if_neg l.not_ge]
  have mv := moved_inner P.length (show A.length ≤ (A ++ U).length by simp) c
  unfold PhysBT.row at mv
  have ext : Exit (History.insert A P U) (move A.length P.length c) i x ↔ Exit (A ++ U) c i x := by
    conv_lhs => rw [← eq]
    exact ⟨exit_uninsert h,fun r => insert_exit h P r⟩
  simp only [ReturnAt,ext,insert_size,mv,moved_due]
  have high (Q : List Key) : two < fees A.length P.length Q ↔ two < Q := by
    rw [← fees_two A.length P.length,fees_lt,fees_two]
  have cap (Q : List Key) : Cleared (priceRow x b) (fees A.length P.length Q) ↔ Cleared (priceRow x b) Q := by
    apply forall_congr';intro j;apply forall_congr';intro _
    have y := fees_lt A.length P.length Q (due (priceRow x b) j)
    rw [show fees A.length P.length (due (priceRow x b) j) = _ from early_fixed _ l.le (due_early _)] at y
    exact y
  rw [high,cap]
  have e := early_move A.length P.length x (due (priceRow (A ++ U).length c) i)
  rw [eq] at e
  rw [Ordinary,Ordinary,e]
  apply and_congr_right;intro _
  apply forall_congr';intro er
  rw [show fees A.length P.length (due _ i) = _ from early_fixed _ l.le er]

theorem insert_cap (l : x ≤ A.length) (early : ∀ e ∈ log x L, Early x e.1)
    (old : PhysBT.Bound x D (log x L) (A ++ U) c i F) :
    PhysBT.Bound x D (log x L) (History.insert A P U) (move A.length P.length c) i
      (shift A.length P.length F) := by
  have k : A.length ≤ (A ++ U).length := by simp
  rw [PhysBT.Bound,insert_size,moved_inner _ k,moved_due,fees,frozen _ l _ _ early,← gap_comp _ l k]
  exact shift_le_shift_D3 _ _ old

theorem whole_balance (h : Host A b) (early : ∀ e ∈ log A.length L, Early A.length e.1)
    (old : Balance A b D L (forest (P ++ (shift (A ++ [b]).length P.length F).cols)))
    (new : Balance A b D L V) (f : Fit (A ++ [b]).length F) :
    Balance A b D L (forest (V.cols ++ (shift (A ++ [b]).length V.cols.length F).cols)) := by
  intro B c H i v e k
  rcases place_append v (fun _ m => ear_shift f m) with a|⟨U,rfl,m⟩
  · rw [unpack] at a;exact new _ _ _ _ a e k
  rw [unpack] at m
  obtain ⟨Y,a,G,g,rfl,rfl,rfl⟩ := place_back le_rfl m
  have l : A.length < (A ++ [b]).length := by simp
  rw [← List.append_assoc] at e k ⊢
  have req := (insert_req (P:=V.cols) (U:=Y) (c:=a) (i:=i) (b:=b) h.sound l).mp ⟨e,k⟩
  obtain ⟨u,t⟩ := (insert_req (P:=P) h.sound l).mpr req
  obtain ⟨K,o,y⟩ := in_segment (P:=P) (D:=forest (P ++ (shift (A ++ [b]).length P.length F).cols))
    (List.prefix_refl _) (g.moveMany le_rfl P.length)
  have bound := old _ _ _ i o
  rw [← List.append_assoc] at bound
  exact insert_cap (P:=V.cols) l.le early
    (strip_insert (P:=P) l.le early (y.trans (bound u t)))

theorem update_balance (h : Host A b) (p : HistLocal.Physical A b D L) (m : t ∈ L)
    (old : Balance A b D L t.before) (new : Balance A b D L t.new) :
    Balance A b D L (t.result A.length) := by
  obtain ⟨w,o,_,_⟩ := p.finished.trace.each _ m
  have f := o.fit
  rw [← unpack t.before,w.tail] at old f
  rw [fit_append,unpack,fit_shift le_rfl] at f
  simp only [Patch.result]
  have ok := whole_balance (D:=D) (V:=t.new) (P:=t.cut A.length b) (F:=t.suffix) h p.finished.trace.moves.early
  rw [List.length_append,List.length_singleton] at ok
  exact ok old new f.2
end R5ZStableManyBT
