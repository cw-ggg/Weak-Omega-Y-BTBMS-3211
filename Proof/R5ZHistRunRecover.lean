import R5ZHistRunEntrance
/-! 物理读写映射到 (6.8)。中间表无须标准。入口只要各层占用关系和首列的最高额条件。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x i : ℕ} {X A B P : Stack} {a b c : Column} {D G V E F : Forest} {s : List Key} {t : Patch}
    {U : List Patch} {r o y : ColAddr}

structure Start (A : Stack) (b : Column) (D : Forest) : Prop where
  host : Host A b
  entry : Current A b D
  low : Local A (b::D.cols)
  paid : Paid [] (A.length+1) D

theorem native (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E r))
    (se : Sealed A (forest (b::(Phys.body E r).cols))) (top : Tops (A.length+1) (Phys.body E r)) :
    Start A b (Phys.body E r) := by
  obtain ⟨h,d⟩ := native_start std st get active cap se
  cases se with
  | node l _ => exact ⟨h,d,l,native_paid std st get top⟩

structure Finished (A : Stack) (b : Column) (D : Forest) (U : List Patch) : Prop where
  trace : Trace A b D U
  account : Account A b D (log A.length U) (finalBody A.length D U)
  paid : Paid [] (A.length+1) (finalBody A.length D U)
  limits : ∀ t ∈ U, Limits (A.length+1) t.new

theorem complete (h : Start A b D) (eq : execute A b D = some U) (q : ∀ t ∈ U, Check A b t) :
    Finished A b D U := by
  have a := schedule h.host h.entry (menu_order _ _) eq q
  obtain ⟨y,k⟩ := paid_trace h.host h.entry (menu_order _ _) eq q h.paid
  exact ⟨a,a.account h.host h.entry h.low,y,fun _ m => paid_limits (k _ m)⟩

theorem Finished.bound (h : Finished A b D U) (base : Host A b) (m : t ∈ U)
    (si : Siblings A.length t.new) (sw : Switch A.length (A.length+1) t.new)
    (src : Archive A.length D (log A.length U) A b t.fee t.read)
    (v : Place (A ++ [b]).length t.new B c F) (e : Exit (A ++ [b] ++ B) c i A.length)
    (u : Needed (A ++ [b] ++ B) c i A.length) (k : Eligible A.length (A ++ [b] ++ B) c i) :
    PhysBT.Bound A.length D (log A.length U) (A ++ [b] ++ B) c i F := by
  obtain ⟨w,o,_⟩ := h.trace.each _ m
  have g : Action A b t.fee t.read t.new :=
    ⟨base.sound,w.key.1,w.key.2.1,w.key.2.2,w.read.formed o.fit.1,w.close⟩
  exact recover h.account (List.prefix_refl _) g
    (fun _ => ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,t.starts _⟩) src (h.trace.checks base m si sw)
    (masks_of_limits _ _ (by simpa using h.limits _ m)) v e u k

/-- 第一笔实际增长以前可以略过任意多的无效果候选。 -/
theorem first_projection (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E r))
    (se : Sealed A (forest (b::(Phys.body E r).cols))) (top : Tops (A.length+1) (Phys.body E r))
    (eq : execute A b (Phys.body E r) = some (t::U)) (q : ∀ t' ∈ t::U, Check A b t')
    (si : Siblings A.length t.new) (sw : Switch A.length (A.length+1) t.new)
    (v : Place (A ++ [b]).length t.new B c F) (e : Exit (A ++ [b] ++ B) c i A.length)
    (u : Needed (A ++ [b] ++ B) c i A.length) (k : Eligible A.length (A ++ [b] ++ B) c i) :
    PhysBT.Bound A.length (Phys.body E r) (log A.length (t::U)) (A ++ [b] ++ B) c i F := by
  have h := native std st get active cap se top
  have f := complete h eq q
  have w := (f.trace.each _ List.mem_cons_self).1
  have sel := w.read.selection
  rw [first eq] at sel
  have src := (sel.native std st get w.key.1 w.key.2.2 w.close (.inr ⟨st.len,rfl⟩) f.trace.moves le_rfl).2
  exact f.bound h.host List.mem_cons_self si sw src v e u k

/-- 任意旧根的结算。按实际原始地址从原件取得旧比较，当前片段无需属于另一张标准表。 -/
theorem earlier_projection {L : List Patch} (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (old : VisibleRoot r X.length o) (pre : X ++ [a] <+: A ++ [b])
    (start : Start X a (Phys.body E o)) (seq : execute X a (Phys.body E o) = some L)
    (checks : ∀ t ∈ L, Check X a t)
    (h : Start A b D) (eq : execute A b D = some U) (q : ∀ t ∈ U, Check A b t) (m : t ∈ U)
    (atSource : Selection A b t.fee P t.read (Phys.body E r))
    (book : X.length = A.length → t ∈ L)
    (charge : Checks X.length (finalBody X.length (Phys.body E o) L) (A ++ [b]) t.new)
    (v : Place (A ++ [b]).length t.new B c F) (e : Exit (A ++ [b] ++ B) c i X.length)
    (u : Needed (A ++ [b] ++ B) c i X.length) (k : Eligible X.length (A ++ [b] ++ B) c i) :
    PhysBT.Bound X.length (Phys.body E o) (log X.length L) (A ++ [b] ++ B) c i F := by
  have left := complete start seq checks
  have right := complete h eq q
  obtain ⟨w,_,_,_⟩ := right.trace.each _ m
  obtain ⟨act,src⟩ := atSource.native std st get w.key.1 w.key.2.2 w.close old left.trace.moves
    (by simpa using pre.length_le)
  have reg : Booked X.length A.length t.fee t.new (log X.length L) :=
    fun y => ⟨_,List.mem_map.mpr ⟨t,book y,rfl⟩,t.starts _⟩
  exact recover left.account pre act reg src charge (masks_of_limits _ _ (by simpa using right.limits _ m)) v e u k

end R5Z.HistRun
