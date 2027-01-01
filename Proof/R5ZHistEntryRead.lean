import R5ZHistEntryTransfer
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

theorem Exact.growth (h : Host A b) (o : Current A b D) (k : KeyOK A.length s)
    (min : forest (closeLevel A.length b) ≤ D) (u : Draw A.length b s D P R V)
    (fin : Closes (A ++ [b]) (project A.length V) G) (gt : forest P < G)
    (sel : Selection A b s P V F) (old : Exact (A ++ [b]) F s) :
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
  have link : Link (A ++ [b]) A.length s P (History.crown A.length b s P) := by
    rw [Link,read_end,History.crown,head_relative (by omega) b k.2.2];exact ⟨u.openGate.1,rfl⟩
  exact v h.active link u.earlier (Bill.crown h.ear k _) f (shiftedPrefix h k _ cl) _ (shiftedPrefix h k _ o.closed)
    (minimumCrown h k o u.openGate.1 u.layout u.earlier min) (highGrowth h o k u fin gt)

theorem Exact.canRead (h : Host A b) (o : Current A b D) (k : KeyOK A.length s)
    (min : forest (closeLevel A.length b) ≤ D) (shape : Nested (A.length+1) D) (names : Borders A.length D)
    (old : Exact (A ++ [b]) F s) (sel : ∀ P R V, Draw A.length b s D P R V → Selection A b s P V F) :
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

/-- 每个可达前缀只需一份共同材料。它包含余下各键所有可能的高段及匹配列。 -/
theorem witness (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (old : ∀ s ∈ menu A.length D, Exact (A ++ [b]) D s)
    (r : Reach A b D M F) : ∃ H, ∀ s ∈ M, Exact (A ++ [b]) H s ∧
      ∀ P R V, Draw A.length b s F P R V → Selection A b s P V H := by
  induction r with
  | start => exact ⟨D,fun _ m => ⟨old _ m,fun _ _ _ u => u.selection⟩⟩
  | skip _ _ ih =>
    obtain ⟨H,f⟩ := ih
    exact ⟨H,fun _ m => f _ (List.mem_cons_of_mem _ m)⟩
  | @write t K r w ih =>
    obtain ⟨H,f⟩ := ih
    obtain ⟨o,e,g,_⟩ := r.state start en rank ord
    obtain ⟨ch,_,_⟩ := e.advance start.host o w
    have lo := border start.host w (w.step start.host o ch).2.1.fit (after_ranked start.host w o g)
    have sel := (f _ List.mem_cons_self).2 _ _ _ w.read
    refine ⟨t.new,?_⟩
    intro s m
    have k := menu_ok (r.list.1 (List.mem_cons_of_mem _ m))
    have l := (List.pairwise_cons.mp r.list.2).1 _ m
    have old := (f _ (List.mem_cons_of_mem _ m)).1.read start.host sel ⟨w.key.2.1,w.key.2.2,w.key.1⟩ k.2.2
    exact ⟨old.write start.host o w k l,fun _ _ _ => selected lo l k⟩

theorem exactDomain (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (old : ∀ s ∈ menu A.length D, Exact (A ++ [b]) D s) :
    Domain A b (Reach A b D) := by
  refine ⟨?_,fun _ _ _ r _ t => .skip r t,?_⟩
  · intro s K F r o
    obtain ⟨_,e,_,y,min⟩ := r.state start en rank ord
    obtain ⟨H,u⟩ := witness start en rank ord old r
    obtain ⟨l,v⟩ := u _ List.mem_cons_self
    exact l.canRead start.host o (menu_ok (r.list.1 List.mem_cons_self)) min e.shape y.borders v
  intro t K r o w
  exact ⟨((r.state start en rank ord).2.1.advance start.host o w).1,.write r w⟩

theorem exactTotal (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (old : ∀ s ∈ menu A.length D, Exact (A ++ [b]) D s) :
    ∃ L, execute A b D = some L ∧ Finished A b D L :=
  total start (exactDomain start en rank ord old) .start
end R5Z.HistEntry
