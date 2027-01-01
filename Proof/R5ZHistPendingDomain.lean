import R5ZHistPendingGrowth
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

/-- 只查初始实读对应的连续实位片段。两键都取自唯一一次生成的原菜单。 -/
def Inside (A : Stack) (b : Column) (D : Forest) : Prop :=
  ∀ Q ∈ menu A.length D, ∀ s ∈ menu A.length D, Q < s →
    ∀ P R V, Draw A.length b Q D P R V → Law (receive A b Q) V s

theorem insideOfTable (h : Host A b) (old : ∀ s ∈ menu A.length D, Table (A ++ [b]) D s) : Inside A b D := by
  intro Q a s m _ P R V u
  exact (old _ m).law.read h u.selection (menu_ok a).2.2 (menu_ok m).2.2

theorem selected (lo : Low A.length t) (lt : t.fee < s) (k : KeyOK A.length s)
    (u : Draw A.length b s (t.result A.length) P R V) : Selection A b s P V t.new := by
  refine ⟨u.selection.run,?_⟩
  rw [List.append_assoc,List.singleton_append,u.high]
  exact higher_part lo lt k u.layout u.earlier

/-- 传至任意可达前缀，下一笔在读入端只对更大且尚在菜单中的键保存条件。 -/
theorem inherited (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (old : Inside A b D) (r : Reach A b D M F) :
    ∀ Q ∈ M, ∀ s ∈ M, Q < s → ∀ P R V, Draw A.length b Q F P R V → Law (receive A b Q) V s := by
  induction r with
  | start => exact old
  | skip _ _ ih => exact fun _ a _ m => ih _ (List.mem_cons_of_mem _ a) _ (List.mem_cons_of_mem _ m)
  | @write t K r w ih =>
    intro Q a s m lt P R V u
    obtain ⟨o,e,g,_⟩ := r.state start en rank ord
    obtain ⟨ch,_,_⟩ := e.advance start.host o w
    have lo := border start.host w (w.step start.host o ch).2.1.fit (after_ranked start.host w o g)
    have key := menu_ok (r.list.1 (List.mem_cons_of_mem _ a))
    have er := (menu_ok (r.list.1 (List.mem_cons_of_mem _ m))).2.2
    have l := (List.pairwise_cons.mp r.list.2).1 _ a
    have base := ih _ List.mem_cons_self s (List.mem_cons_of_mem _ m) (l.trans lt) _ _ _ w.read
    exact (base.write start.host o w er).read start.host (selected lo l key u) key.2.2 er

theorem reachRead (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (init : ∀ s ∈ menu A.length D, CanRead A b s D) (old : Inside A b D)
    (r : Reach A b D M F) : ∀ s ∈ M, CanRead A b s F := by
  induction r with
  | start => exact init
  | skip _ _ ih => exact fun _ m => ih _ (List.mem_cons_of_mem _ m)
  | @write t K r w _ =>
    intro s m
    obtain ⟨o,e,g,y,min⟩ := r.state start en rank ord
    obtain ⟨ch,n,_⟩ := e.advance start.host o w
    obtain ⟨pull,cur,fit⟩ := w.step start.host o ch
    have lo := border start.host w cur.fit (after_ranked start.host w o g)
    have k := menu_ok (r.list.1 (List.mem_cons_of_mem _ m))
    have l := (List.pairwise_cons.mp r.list.2).1 _ m
    have base := inherited start en rank ord old r _ List.mem_cons_self s (List.mem_cons_of_mem _ m) l _ _ _ w.read
    exact (base.write start.host o w k.2.2).canRead start.host cur k (min.trans pull.undo.grow.le)
      n.shape (resultBorders start.host o y w fit) (fun _ _ _ => selected lo l k)

theorem insideDomain (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (init : ∀ s ∈ menu A.length D, CanRead A b s D) (old : Inside A b D) :
    Domain A b (Reach A b D) := by
  refine ⟨fun _ _ _ r _ => reachRead start en rank ord init old r _ List.mem_cons_self,
    fun _ _ _ r _ t => .skip r t,?_⟩
  intro t K r o w
  exact ⟨((r.state start en rank ord).2.1.advance start.host o w).1,.write r w⟩

theorem rawInside (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (raw : ∀ s ∈ menu A.length D, Raw A b D s) (old : Inside A b D) :
    Domain A b (Reach A b D) :=
  insideDomain start en rank ord (fun _ m => rawRead start.host.sound start.entry en.shape ord.borders
    (menu_ok m) (raw _ m)) old

theorem tableDomain (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (old : ∀ s ∈ menu A.length D, Table (A ++ [b]) D s) :
    Domain A b (Reach A b D) :=
  insideDomain start en rank ord (fun _ m => (old _ m).law.canRead start.host start.entry (menu_ok m)
    (lowerMin start) en.shape ord.borders (fun _ _ _ u => u.selection)) (insideOfTable start.host old)

theorem tableTotal (start : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (ord : Orderly (A.length+1) D) (old : ∀ s ∈ menu A.length D, Table (A ++ [b]) D s) :
    ∃ L, execute A b D = some L ∧ Finished A b D L :=
  total start (tableDomain start en rank ord old) .start
end R5Z.HistPending
