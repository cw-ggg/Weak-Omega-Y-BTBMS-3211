import R5ZStableManyBTWindow
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

theorem first_clock (h : Host A b) (f : Finished A b D L) (w : Write A b t) (eq : t.before = D)
    (m : t ∈ L) (first : ∀ v ∈ L, t.fee ≤ v.fee) (old : Fourth A b D) : PriorAt A b D L t := by
  intro U c F i v e l tr
  have sel := w.read.selection
  rw [eq] at sel
  obtain ⟨H,j,le⟩ := selected_place sel v
  have gap := push_exit h.sound w.key.1 t.kept e
  rw [shiftVal,if_neg (by omega)] at gap
  have small := push_due w.key.1 t.kept l
  obtain ⟨_,o,n,_⟩ := f.trace.each _ m
  have pay := (w.pull h.ear h.sorted o.fit.1 o.fit.2 n.2).before
  have high := old _ _ _ i j
  rw [← List.append_assoc,← List.append_assoc] at high
  have z := moved_inner t.kept.length (show A.length+1 ≤ (receive A b t.fee ++ U).length by simp [receive]) c
  unfold PhysBT.row at z
  have tr1 : Tracked A.length b L t.fee (due (priceRow
      (installed A b t.fee t.kept ++ U.map (move (A.length+1) t.kept.length)).length
      (move (A.length+1) t.kept.length c)) i) := by
    rw [List.length_append,space_size,List.length_map,Nat.add_right_comm,← List.length_append,z,moved_due,
      tracked_move (Nat.le_succ _)]
    exact tr
  have ordinary := tr1.2.resolve_right (by
    rintro ⟨_,u,mem,y⟩;exact (first _ mem).not_gt (y.trans_lt small))
  have cap := high ⟨gap,tr1.1,fun _ mk => small.trans (gate_clear o.cap pay w.read.openGate.1 _ mk)⟩ ordinary
  exact strip_space h.sound w.key.1 le_rfl f.trace.moves.early
    (le.trans (cap.trans (shift_le_shift_D3 _ _ (f.trace.moves.undo.bound _))))

theorem strict_log (h : Trace A b D L) : L.Pairwise (fun t u => t.fee < u.fee) := by
  suffices ∀ {D H : Forest} {L : List Patch}, Schedule A b D (log A.length L) H →
      L.Pairwise (fun t u => t.fee < u.fee) from this h.moves
  intro D H L
  induction L generalizing D with
  | nil => simp
  | cons t L ih =>
    intro j;cases j with
    | more _ u k =>
      exact List.pairwise_cons.mpr ⟨fun v m => u _ (List.mem_map.mpr ⟨v,m,rfl⟩),ih k⟩

theorem prepared (h : Host A b) (p : HistLocal.Physical A b D L) (run : execute A b D = some L)
    (old : FourthRows A (b::D.cols)) : ∀ t ∈ L, PriorAt A b D L t ∧ Settled A b D L t := by
  obtain ⟨root,later⟩ := fourths_cons.mp old
  rw [unpack] at root
  have own := all_fourths h p run later
  have ord := List.isChain_iff_getElem.mp (ordered_writes (menu_order _ _) run)
  have lt := List.pairwise_iff_getElem.mp (strict_log p.finished.trace)
  intro t m
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp m
  have both {t : Patch} (m : t ∈ L) (prior : PriorAt A b D L t) :
      PriorAt A b D L t ∧ Settled A b D L t :=
    ⟨prior,settle_clock h p.finished m (p.each _ m).2.1 prior (own _ m).1⟩
  induction i with
  | zero =>
    have eq : L[0].before = D := by
      cases L with
      | nil => contradiction
      | cons => exact first run
    apply both m
    apply first_clock h p.finished (p.finished.trace.each _ m).1 eq m _ (root h.active)
    intro v mem
    obtain ⟨j,y,rfl⟩ := List.mem_iff_getElem.mp mem
    rcases Nat.eq_zero_or_pos j with rfl|r
    · exact le_rfl
    exact (lt 0 j k y r).le
  | succ i ih =>
    have a := Nat.lt_of_succ_lt k
    have u := List.getElem_mem a
    obtain ⟨w,o,n,_⟩ := p.finished.trace.each _ m
    have sel := selection_previous w (ord i k).1 (ord i k).2 (p.each _ u).2.2.2.1
    have pay := (w.pull h.ear h.sorted o.fit.1 o.fit.2 n.2).before
    have frame := (p.each _ m).2.2.2.2
    refine both m
      (clock_prior h o w pay (actual_within w o.fit frame) (p.finished.trace.each _ u).2.2.1.2 sel
        p.finished.trace.moves.early ?_ (ih a u).2)
    intro v mem less
    obtain ⟨j,y,rfl⟩ := List.mem_iff_getElem.mp mem
    rcases lt_trichotomy j i with r|rfl|r
    · exact (lt j i y a r).le
    · exact le_rfl
    rcases (show i+1 ≤ j from r).eq_or_lt with rfl|r
    · exact (lt_irrefl _ less).elim
    exact (less.not_ge (lt (i+1) j k y r).le).elim

theorem fourth_run (h : Host A b) (p : HistLocal.Physical A b D L) (run : execute A b D = some L)
    (old : FourthRows A (b::D.cols)) : ∀ t ∈ L, Settled A b D L t :=
  fun _ m => (prepared h p run old _ m).2
end R5ZStableManyBT
