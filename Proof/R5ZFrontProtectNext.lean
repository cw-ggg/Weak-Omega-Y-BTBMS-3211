import R5ZFrontProtectPivot
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}
variable {full : Prop}

theorem Invariant.part (h : Invariant A D s full) (sub : U ++ V.cols <+: D.cols) :
    Invariant (A ++ U) V s full := by
  intro B x P R pos e pub gate sc tail
  obtain ⟨T,t⟩ := sub
  rw [e,List.append_assoc,List.append_assoc,List.append_assoc] at t
  rw [List.append_assoc] at pos pub gate ⊢
  apply h (U ++ B) x P (R ++ T) pos (by rw [List.append_assoc];exact t.symm) pub gate sc
  rcases tail with ok|⟨c,Y,p,rfl,u,v⟩
  · exact .inl ok
  exact .inr ⟨_,Y ++ T,_,rfl,u,v⟩

theorem Invariant.read (h : Host A b) (sel : Selection A b Q P V D)
    (k : KeyOK A.length Q) (er : Early A.length s) (old : Invariant (A ++ [b]) D s full) :
    Invariant (receive A b Q) V s full := by
  have y := (gap_insert h.sound (by simp) P).append [headColumn A.length (A.length+1) b Q]
  rw [List.length_append,List.length_singleton,List.map_singleton,crown_shift h.ear k.2.2,
    List.append_assoc (A ++ [b]) P] at y
  intro U x W R pos e pub gate sc tail
  apply move_back y (old.part sel.tree) (by simp) (earlyNext er) (activeRead h k P)
    (syncRead h k.2.2 er P) pos pub gate sc
  refine ⟨R.map (move (A.length+1) P.length),?_,tail.imp_right (fun l => l.shift ?_ _)⟩
  · rw [PhysBT.shift_cols,e,← List.append_assoc,List.map_append]
  simp [receive] at pos;omega

theorem direct_image (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (img : ∃ F, t.read = shift A.length 1 F) : t.read = shift A.length 1 t.new := by
  obtain ⟨F,e⟩ := img
  have se := w.read.closed h.sound w.key.1 o.closed
  have k := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have gap : Gap A.length 1 (A ++ [b]) (receive A b t.fee) := ⟨k.size.le,k.len,k.active⟩
  have f := w.read.formed o.fit.1
  have cl := w.close
  rw [e] at se f cl
  rw [project_shift] at cl
  rw [close_same cl (sealed_close (gap.seal.mp se) (formed_back f)),e]

theorem Invariant.write (h : Host A b) (o : Current A b t.before) (w : Write A b t)
    (k : KeyOK A.length s) (lt : t.fee < s) (old : Invariant (receive A b t.fee) t.read s full) :
    Invariant (A ++ [b]) t.new s (full ∧ ∃ F, t.read = shift A.length 1 F) := by
  have u := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have gap : Gap A.length 1 (A ++ [b]) (receive A b t.fee) := ⟨u.size.le,u.len,u.active⟩
  have root : ∀ z, (A ++ [b]).length=z+1 → Public (receive A b t.fee) (z+1) := by
    intro z e
    rw [← e];exact crown_public h w.key.1 w.key.2.1 w.key.2.2
  intro U x P R pos e pub gate sc tail f se g gx gs
  by_cases ne : P = []
  · rw [ne];exact HistGrowth.empty_fixed _ _
  apply move_back gap old u.size k.2.2 root (syncWrite h ⟨w.key.2.1,w.key.2.2,w.key.1⟩ k lt)
    pos pub gate sc _ f se g gx gs
  rw [← List.append_assoc] at e
  rcases tail with ⟨ok,img⟩|⟨c,T,p,rfl,pay,l⟩
  · refine ⟨R.map (move A.length 1),?_,.inl ok⟩
    rw [direct_image h w o img,PhysBT.shift_cols,e,List.map_append]
  have hi : x+1 < (A ++ [b]).length+(U ++ P).length := by
    rw [List.length_append (as:=U),← Nat.add_assoc,← List.length_append,pos];simp [List.length_pos_iff,ne]
  obtain ⟨T,y,r⟩ := pivot (w.read.formed o.fit.1) w.close e pay l hi
  exact ⟨T,y,.inr r⟩
end R5ZFrontProtect
