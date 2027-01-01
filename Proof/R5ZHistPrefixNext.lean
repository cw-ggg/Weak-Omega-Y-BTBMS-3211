import R5ZHistPrefixBorders
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem lowerMin (start : Start A b D) : forest (closeLevel A.length b) ≤ D := by
  have act := (Agree.refl _).public_tail (by simp : A.length < (A ++ [b]).length) start.host.active D.cols
  rw [List.append_assoc,List.singleton_append] at act
  have cap := closed_here start.low act
  rw [HistRun.unpack] at cap;exact cap

/-- 任一真写回之后，较高的下一次试读只需上一步读入体上的未撤条件。 -/
theorem higherRead (h : Host A b) (o : Current A b t.before) (enter : Entrance A b t.before)
    (rank : Ranked (A.length+1) t.before.cols) (ord : Orderly (A.length+1) t.before)
    (min : forest (closeLevel A.length b) ≤ t.before) (w : Write A b t)
    (lt : t.fee < s) (k : KeyOK A.length s) (old : Higher A b t.fee t.read s) :
    CanRead A b s (t.result A.length) := by
  obtain ⟨ch,e,_⟩ := enter.advance h o w
  obtain ⟨pull,cur,n⟩ := w.step h o ch
  have lo := border h w cur.fit (after_ranked h w o rank)
  have names := resultBorders h o ord w n
  refine ⟨names.draw k,?_,fun _ _ _ d _ => higherCover h o (ord.read w.read).borders w lo cur
    (min.trans pull.undo.grow.le) lt k old d,?_⟩
  · intro P R V d
    rw [show (receive A b s).length = A.length+1+1 by simp [receive]]
    exact (read_nested d e.shape).weak (by omega)
  intro P R V d G _ _ trial _
  exact names.patch (t := ⟨s,t.result A.length,P,R,V,G,trial,Tree.empty⟩) cur.fit.1 k d
end R5Z.HistPrefix
