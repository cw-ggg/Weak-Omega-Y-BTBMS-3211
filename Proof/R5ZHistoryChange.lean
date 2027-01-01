import R5ZHistoryRemain
/-! `shift(...,protect=true,back=true)` 的真正增长支。
    在 `replace` 后只读取已写回前段，所以切掉旧冠和留冠两种后段均允许。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w p z i : ℕ} {A B P R T U : Stack} {a b c : Column} {s Q : List Key} {L : Log}
    {D H F V E G J : Forest} {o y r : ColAddr}

structure Change (A : Stack) (b : Column) (s : List Key) (P : Stack) (V D G J : Forest) : Prop where
  early : Early A.length s
  high : two < s
  gate : port (priceRow A.length b) s = true
  previous : Scanned A.length s P
  selection : Selection A b s P V D
  finish : Closes (A ++ [b]) (project A.length V) G
  grew : forest P < G
  result : G.cols <+: J.cols

theorem Change.pull (a : Change A b s P V (Phys.body E r) G J)
    (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (rows : Rows (A.length+1) G) : Pull A b s (Phys.body E r) J := by
  have pre := (List.prefix_append _ _).trans ((List.prefix_append _ _).trans a.selection.tree)
  have sound := st.sound (std_inL std).1 get
  have f := sound A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at f
  have n := native_order std r
  rw [← st.equation get] at n
  have nr := (a.selection.native std st get a.early a.high a.finish (.inr ⟨st.len,rfl⟩)
    (Schedule.nil (A := A) (c := b)) le_rfl).1.noninc
  refine ⟨f,n,a.early,nr,a.high,a.gate,?_⟩
  obtain ⟨Y,g⟩ := a.selection.tree
  obtain ⟨Z,u⟩ := a.result
  refine ⟨P,V.cols,G.cols,Y,Z,?_,?_,native_band std st get pre a.previous,rows_band rows (a.selection.high std st get a.early a.finish rows),?_,?_,?_⟩
  · cases V with
    | node R =>
      rw [List.append_assoc,List.append_assoc,List.singleton_append] at g
      exact (show forest (Phys.body E r).cols = Phys.body E r by cases Phys.body E r;rfl).symm.trans (congrArg forest g.symm)
  · rw [u];cases J;rfl
  · intro v W eq
    rw [eq] at pre
    obtain ⟨R,k⟩ := pre.trans (show (Phys.body E r).cols <+: follow E r from List.takeWhile_prefix _)
    rw [List.cons_append] at k
    obtain ⟨u,y,h,_⟩ := follow_place (B := []) st get k.symm
    rw [List.append_nil] at y
    have e := y.sound (std_inL std).1 h (A ++ [b]).length (by simp)
    rw [read_prefix (List.prefix_refl _),List.length_append,List.length_singleton] at e
    exact e
  · exact (show forest V.cols = V by cases V;rfl).symm ▸
      (show forest G.cols = G by cases G;rfl).symm ▸ a.finish
  · rw [show forest G.cols = G by cases G;rfl];exact a.grew

/-- 在旧根实际撤回的第一道增长门处建立历史，不再假设本次 `Pull`、`Booked` 或旧比较。
    后续可以为空，也可以有严格较高的实动作。 -/
theorem changed_history (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (a : Change A b s P V (Phys.body E r) G J)
    (rows : Rows (A.length+1) G) (shape : Graded (A.length+1) G) (cost : Costs A.length G H)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b H)
    (lower : Local A (b :: (Phys.body E r).cols)) (begin : Sealed (A ++ [b]) (Phys.body E r))
    (now : Sealed (A ++ [b]) J) (later : ∀ m ∈ L, Sealed (A ++ [b]) m.2)
    (rest : Schedule A b J L H) (lt : ∀ m ∈ L, s < m.1)
    (v : Place (A ++ [b]).length G B c F) (e : Exit (A ++ [b] ++ B) c i A.length)
    (t : Needed (A ++ [b] ++ B) c i A.length) (k : Eligible A.length (A ++ [b] ++ B) c i) :
    PhysBT.Bound A.length (Phys.body E r) ((s,J)::L) (A ++ [b] ++ B) c i F := by
  have u := a.pull std st get rows
  have acc : Account A b (Phys.body E r) ((s,J)::L) H := by
    refine ⟨.more u lt rest,u.earlier,active,cap,lower,begin,?_⟩
    intro m h
    rcases List.mem_cons.mp h with rfl|h
    · exact now
    exact later _ h
  exact native_history std st get a.selection a.early a.high a.finish (.inr ⟨st.len,rfl⟩) acc
    (List.prefix_refl _) (fun _ => ⟨J,List.mem_cons_self,a.result⟩)
    (by simpa using shape) (row_checks (st.sound (std_inL std).1 get) rows cost) v e t k

end R5Z.History
