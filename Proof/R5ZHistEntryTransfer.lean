import R5ZHistEntryLink
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

theorem Exact.part (h : Exact A D s) (sub : U ++ V.cols <+: D.cols) : Exact (A ++ U) V s := by
  intro B x P c R pos e pub link
  obtain ⟨T,t⟩ := sub
  rw [e,List.append_assoc,List.append_assoc,List.append_assoc,List.cons_append] at t
  rw [List.append_assoc] at pos ⊢ pub link
  apply LocalTest.shorter (T := R ++ T) _ (List.prefix_append _ _)
  exact h (U ++ B) x P c _ pos (by rw [List.append_assoc];exact t.symm) pub link

theorem Exact.unshift (gap : Gap w d A B) (lt : w < A.length) (er : Early w s)
    (root : ∀ z, A.length=z+1 → Public B (z+d)) (sync : Sync w d A B s) (old : Exact B (shift w d V) s) : Exact A V s := by
  intro U x P c R pos e pub link
  have len : (B ++ U.map (move w d)).length = x+d+1 := by
    rw [List.length_append] at pos
    rw [List.length_append,List.length_map,gap.len];omega
  apply LocalTest.unshift (gap.append U) (by rw [List.length_append] at pos;omega) er
  refine old _ _ _ _ _ len ?_ (activeShift gap root pos pub) (link.raised (sync.push gap er U) pos (by rw [List.length_append] at pos;omega) er)
  rw [PhysBT.shift_cols,e,List.map_append,List.map_append,List.map_cons]

theorem Exact.read (h : Host A b) (sel : Selection A b Q P V D)
    (k : KeyOK A.length Q) (er : Early A.length s) (old : Exact (A ++ [b]) D s) :
    Exact (receive A b Q) V s := by
  have early := k.2.2
  have y := (gap_insert h.sound (by simp) P).append [headColumn A.length (A.length+1) b Q]
  rw [List.length_append,List.length_singleton,List.map_singleton,crown_shift h.ear early,
    List.append_assoc (A ++ [b]) P] at y
  apply Exact.unshift y (by simp) (earlyNext er)
  · exact activeRead h k P
  · exact syncRead h early er P
  exact old.part sel.tree

theorem Exact.projected (gap : Gap w 1 A B) (lt : w < A.length) (er : Early w s)
    (root : ∀ z, A.length=z+1 → Public B (z+1)) (sync : Sync w 1 A B s) (form : Formed V) (se : Sealed B V) (old : Exact B V s) (fin : Closes A (project w V) G) : Exact A G s := by
  intro U x P c R pos e pub link
  rw [← List.append_assoc] at e
  have l := pos
  rw [List.length_append] at l
  rcases origin form fin e with terminal|⟨T,t,y⟩
  · intro _ _ _ _ _ _ m hi
    apply False.elim (hi.not_ge _)
    rcases terminal with rfl|rfl
    · exact empty_le_D3 _
    rw [List.length_append,show A.length+(U.length+P.length)=x+1+P.length by omega];exact m
  have v : V = forest ((U ++ (P ++ [c])).map (move w 1) ++ T) := by
    apply cols_inj
    change V.cols = (U ++ (P ++ [c])).map (move w 1) ++ T
    simpa using t
  have f := shorter_formed (F := forest T) form (by rw [v];exact fun _ m => List.mem_append.mpr (.inr m))
  rw [v] at se
  have a := seal_drop se
  rw [List.map_append,← List.append_assoc] at a
  rw [List.append_assoc U,← List.append_assoc A U] at y
  apply LocalTest.projected (gap.append U) (by omega) er _ f a y
  refine old _ _ _ _ _ ?_ ?_ (activeShift gap root pos pub) (link.raised (sync.push gap er U) pos (by omega) er)
  · rw [List.length_append,List.length_map,gap.len];omega
  rw [List.map_append,List.append_assoc] at t;exact t

theorem Exact.write (h : Host A b) (o : Current A b t.before) (w : Write A b t)
    (k : KeyOK A.length s) (lt : t.fee < s) (old : Exact (receive A b t.fee) t.read s) : Exact (A ++ [b]) t.new s := by
  have g := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have pub := crown_public h w.key.1 w.key.2.1 w.key.2.2
  exact old.projected ⟨g.size.le,g.len,g.active⟩ g.size k.2.2
    (by intro z l;rw [show z+1=(A ++ [b]).length from l.symm];exact pub) (syncWrite h ⟨w.key.2.1,w.key.2.2,w.key.1⟩ k lt) (w.read.formed o.fit.1)
    (w.read.closed h.sound w.key.1 o.closed) w.close

end R5Z.HistEntry
