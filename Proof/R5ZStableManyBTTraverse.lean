import R5ZStableManyBTSplice
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 改写后同层余表仍可继续处理任何公用根。 -/
theorem reach_rows (h : RowsOK A (forest (b::R))) (pub : Public (A ++ [b]) A.length)
    (r : Reach A b (PhysBT.body A.length R) M V) : RowsOK (A ++ [b]) V := by
  obtain ⟨st,en,_⟩ := h.enter pub
  suffices ∀ {D : Forest}, Start A b D → Entrance A b D → RowsOK (A ++ [b]) D → Reach A b D M V →
      RowsOK (A ++ [b]) V from this st en h.inside r
  clear r
  intro D s e u w
  have g := u.legal
  rw [List.length_append,List.length_singleton] at g
  induction w with
  | start => exact u
  | skip _ _ ih => exact ih
  | write t y ih => exact ih.change s.host (t.state s e g.2.2 g.2.1).1 y

def MenuTest (A : Stack) (b : Column) (D : Forest) : Prop :=
  ∀ s ∈ menu A.length D, Exact (A ++ [b]) D s

def Rejoined (A : Stack) (b : Column) (R : Stack) (F : Forest) (V : Forest) : Prop :=
  let D := PhysBT.body A.length R
  R = D.cols ++ (shift (A.length+1) D.cols.length F).cols ∧
  RowsOK (A ++ [b]) (forest (V.cols ++ (shift (A.length+1) V.cols.length F).cols)) ∧
  PhysBT.body A.length (V.cols ++ (shift (A.length+1) V.cols.length F).cols) = V

theorem rejoin_all (h : RowsOK A (forest (b::R))) (pub : Public (A ++ [b]) A.length) :
    let D := PhysBT.body A.length R
    ∃! F, ∀ M V, Reach A b D M V → Rejoined A b R F V := by
  obtain ⟨st,en,_⟩ := h.enter pub
  obtain ⟨legal,F,⟨e,g,q⟩,uniq⟩ := split_body (advance h.legal)
  have r := h.tail
  rw [e,← show (A ++ [b]).length = A.length+1 by simp] at r
  have ext := r.after (by simp)
  refine ⟨F,?_,fun G y => shift_inj _ _ (cols_inj (List.append_cancel_left ((y _ _ .start).1.symm.trans e)))⟩
  intro M V p
  have ok := reach_rows h pub p
  have l := ok.legal
  rw [List.length_append,List.length_singleton] at l
  obtain ⟨u,v⟩ := join_body l g q (reach_live st en legal (List.all_eq_true.mp List.all_takeWhile) p)
  refine ⟨e,?_,v⟩
  rw [← show (A ++ [b]).length=A.length+1 by simp]
  exact ok.splice ext (by simp) (by simpa using u)

/-- 实际访问不需要为 t.new 或任一前缀提供形状、同出口、闭合、重接、费用上界。 -/
theorem visit (h : RowsOK A (forest (b::R))) (pub : Public (A ++ [b]) A.length)
    (tab : MenuTest A b (PhysBT.body A.length R)) :
    let D := PhysBT.body A.length R
    ∃! L, execute A b D = some L ∧ Finished A b D L ∧ (∀ t ∈ L, Settled A b D L t) ∧
      ∃! F, Rejoined A b R F (finalBody A.length D L) := by
  obtain ⟨st,en,s,o⟩ := h.enter pub
  have l := h.inside.legal
  rw [List.length_append,List.length_singleton] at l
  obtain ⟨L,e,f⟩ := exactTotal st en l.2.2 l.2.1 tab
  have p := HistLocal.physical st en l.2.2 s e
  obtain ⟨F,g,_⟩ := rejoin_all h pub
  have k := g _ _ (reach_end .start e)
  refine ⟨L,⟨e,f,fourth_run st.host p e o,F,k,?_⟩,fun _ y => Option.some.inj (y.1.symm.trans e)⟩
  exact fun _ y => shift_inj _ _ (cols_inj (List.append_cancel_left (y.1.symm.trans k.1)))
end R5ZStableManyBT
