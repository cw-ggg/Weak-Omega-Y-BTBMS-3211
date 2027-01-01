import R5ZStableManyBTTraverse
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 实际同层扫描。这里只记录如何读和改写。没有根状态或重接成功字段。 -/
inductive ScanTo : Stack → Stack → Stack → Stack → Prop where
  | start {A R : Stack} : ScanTo A R A R
  | pass {A R B T : Stack} {c : Column} : ScanTo A R B (c::T) → ¬ Public (B ++ [c]) B.length → ScanTo A R (B ++ [c]) T
  | apply {A R B T : Stack} {c : Column} {L : List Patch} {F : Forest} : ScanTo A R B (c::T) → Public (B ++ [c]) B.length →
      execute B c (PhysBT.body B.length T) = some L →
      T = (PhysBT.body B.length T).cols ++ (shift (B.length+1) (PhysBT.body B.length T).cols.length F).cols →
      ScanTo A R (B ++ [c]) ((finalBody B.length (PhysBT.body B.length T) L).cols ++
        (shift (B.length+1) (finalBody B.length (PhysBT.body B.length T) L).cols.length F).cols)

theorem scan_rows (h : RowsOK A (forest R)) (tr : ScanTo A R B T) : RowsOK B (forest T) := by
  induction tr with
  | start => exact h
  | pass _ _ ih => exact ih.tail
  | apply _ pub run eq ih =>
    obtain ⟨_,g,_⟩ := rejoin_all ih pub
    have r := g _ _ (reach_end .start run)
    obtain rfl := shift_inj _ _ (cols_inj (List.append_cancel_left (eq.symm.trans r.1)))
    exact r.2.1

theorem scan_next (h : RowsOK A (forest R)) (tr : ScanTo A R B (c::T))
    (pub : Public (B ++ [c]) B.length) (tab : MenuTest B c (PhysBT.body B.length T)) :
    let D := PhysBT.body B.length T
    ∃! L, execute B c D = some L ∧ Finished B c D L ∧ (∀ t ∈ L, Settled B c D L t) ∧
      ∃! F, Rejoined B c T F (finalBody B.length D L) ∧
        ScanTo A R (B ++ [c]) ((finalBody B.length D L).cols ++
          (shift (B.length+1) (finalBody B.length D L).cols.length F).cols) := by
  obtain ⟨L,⟨e,f,p,F,r,u⟩,_⟩ := visit (scan_rows h tr) pub tab
  exact ⟨L,⟨e,f,p,F,⟨r,.apply tr pub e r.1⟩,fun _ v => u _ v.1⟩,
    fun _ y => Option.some.inj (y.1.symm.trans e)⟩

/-- 最初的实表只收地址条件。在任何原公用根上，首次升序之后可继续取实际后继。 -/
theorem start_rows (h : InitialAt A b D) (st : Store A b D) (old : FourthRows A (b::D.cols))
    (r : Reach A b D M V) : RowsOK (A ++ [b]) V := by
  have l := h.2.2.1
  have j := h.2.2.2.1
  have u := h.1
  have e := h.2.1
  have rows : RowsOK (A ++ [b]) D :=
    ⟨u.host.sound,by simpa using (show Legal (A.length+1) D from ⟨u.entry.fit,j,l⟩),u.entry.closed,
      e.upper,by simpa using e.shape,by simpa using u.paid,st.later,(fourths_cons.mp old).2⟩
  induction r with
  | start => exact rows
  | skip _ _ ih => exact ih
  | write t y ih => exact ih.change u.host (t.state u e l j).1 y

theorem real_visits (path : Roads E) (sib : SameFather E) (last : LastB E)
    (top : TopTwo E) (ends : Ends E) (old : ActualFourth E) (st : StackAt E o A) (get : E.colAt o = some b)
    (pub : Public (A ++ [b]) A.length) (surface : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    let D := Phys.body E o
    ∃! L, execute A b D = some L ∧ Finished A b D L ∧ (∀ t ∈ L, Settled A b D L t) ∧
      ∀ B T, ScanTo (A ++ [b]) (finalBody A.length D L).cols B T → RowsOK B (forest T) := by
  obtain ⟨init,L,⟨e,f,k⟩,_⟩ := history_at path sib last top ends old st get pub surface
  have r := start_rows init (store_at path sib last st get) (fourth_at old st get) (reach_end .start e)
  refine ⟨L,⟨e,f,fun _ m => (k _ m).1,fun _ _ tr => scan_rows ?_ tr⟩,fun _ y => Option.some.inj (y.1.symm.trans e)⟩
  rw [unpack];exact r
end R5ZStableManyBT
