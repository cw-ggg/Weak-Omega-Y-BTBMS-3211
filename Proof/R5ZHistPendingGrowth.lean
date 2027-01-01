import R5ZHistPendingProject
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

/-- 一次真增长迫使实读高段严格超过连低段在内的整个旧体的插号像。 -/
theorem highGrowth (h : Host A b) (o : Current A b D) (k : KeyOK A.length s)
    (u : Draw A.length b s D P R V) (fin : Closes (A ++ [b]) (project A.length V) G)
    (gt : forest P < G) : shift A.length (1+P.length) D < forest (top (A.length+1+P.length) s R) :=
  lt_of_not_ge fun l => gt.not_ge (flat_raw o.closed u (cut_raw h.ear h.sorted k o.fit.2 u.layout l) fin)

theorem Law.growth (h : Host A b) (o : Current A b D) (k : KeyOK A.length s)
    (min : forest (closeLevel A.length b) ≤ D) (u : Draw A.length b s D P R V)
    (fin : Closes (A ++ [b]) (project A.length V) G) (gt : forest P < G)
    (sel : Selection A b s P V F) (old : Law (A ++ [b]) F s) :
    Pair (A ++ [b]) A.length s P (top (A.length+1+P.length) s R) := by
  have sub := sel.tree
  rw [List.append_assoc,List.singleton_append,u.high] at sub
  have y := old.part (U := []) (V := forest (P ++ crown A.length b s P :: top (A.length+1+P.length) s R)) sub
  rw [List.append_nil] at y
  have v := y [] A.length P (crown A.length b s P) (top (A.length+1+P.length) s R) (by simp) rfl
  rw [List.append_nil] at v
  have f := shorter_formed (F := forest P) o.fit.1 (by rw [u.layout];exact fun _ m => List.mem_append.mpr (.inl m))
  have se := o.closed
  rw [← HistRun.unpack D] at se
  have cl : Sealed (A ++ [b]) (forest P) := by rw [u.first];exact high_closed se (by simp) s
  exact v u.earlier (Bill.crown h.ear k _) f (shiftedPrefix h k _ cl) _ (shiftedPrefix h k _ o.closed)
    (minimumCrown h k o u.openGate.1 u.layout u.earlier min) (highGrowth h o k u fin gt)

theorem Law.canRead (h : Host A b) (o : Current A b D) (k : KeyOK A.length s)
    (min : forest (closeLevel A.length b) ≤ D) (shape : Nested (A.length+1) D) (names : Borders A.length D)
    (old : Law (A ++ [b]) F s) (sel : ∀ P R V, Draw A.length b s D P R V → Selection A b s P V F) :
    CanRead A b s D := by
  refine ⟨names.draw k,?_,?_,?_⟩
  · intro P R V u
    rw [show (receive A b s).length=A.length+1+1 by simp [receive]]
    exact (read_nested u shape).weak (by omega)
  · intro P R V u G cl gt
    obtain ⟨fixed,cap⟩ := old.growth h o k min u cl gt (sel _ _ _ u)
    obtain ⟨g,y,r⟩ := port_exists k
    obtain ⟨j,z,t⟩ := raisePort g (1+P.length)
    rw [y,← Nat.add_assoc] at z
    rw [r] at t
    exact ⟨g,y,r,squeeze (fixed _ y r) (rawBound h.sound o u y r z t (cap _ z t) cl) gt.le⟩
  intro P R V u G _ _ trial _
  exact names.patch (t := ⟨s,D,P,R,V,G,trial,Tree.empty⟩) o.fit.1 k u

theorem Law.write (h : Host A b) (o : Current A b t.before) (w : Write A b t)
    (er : Early A.length s) (old : Law (receive A b t.fee) t.read s) : Law (A ++ [b]) t.new s := by
  have g := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  exact old.projected ⟨g.size.le,g.len,g.active⟩ g.size er (w.read.formed o.fit.1)
    (w.read.closed h.sound w.key.1 o.closed) w.close

end R5Z.HistPending
