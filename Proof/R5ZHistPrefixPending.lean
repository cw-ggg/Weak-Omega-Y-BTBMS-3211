import R5ZHistPrefixCrown
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem higherRaw (h : Host A b) (a : KeyOK A.length Q) (k : KeyOK A.length s) (lt : Q < s)
    (gate : port (priceRow A.length b) s = true) (old : Higher A b Q V s)
    (names : Borders (A.length+1) V) (sc : Scanned A.length s P)
    (lay : V.cols = P.map (move A.length 1) ++ move A.length 1 (crown A.length b s P) :: R) :
    (∀ g : Port, g.x = A.length+1 → g.s = s →
      Protected g (receive A b Q) (shift A.length 1 (forest P)) (shift A.length 1 (forest P))) ∧
    ∃ j : Port, j.x = A.length+1+P.length+1 ∧ j.s = s ∧
      beta j (forest (top (A.length+1+P.length+1) s R)) ≤ shift A.length 1 (shift A.length (1+P.length) (forest P)) := by
  let x := A.length
  let c := headColumn x (x+1) b Q
  let U := P.map (move x 1)
  have ok : Allowed (x+1) c V s := by
    have e := higherRest a.2.2 a.1 k.1 lt b
    exact ⟨e.1.trans gate,fun r => old.2 (e.2.symm.trans r)⟩
  have cut := splitGate (R := R) (scanShift k.2.2 le_rfl sc 1) (crownUpLow h.ear h.sorted k P)
  rw [← lay,crownUp h.ear k a lt] at cut
  have m : Matched (x+1) c s V := ⟨ok,by rw [← show U = top (x+1) s V.cols from cut.1];exact congrArg List.head? cut.2⟩
  obtain ⟨B,T,W,d⟩ := names.draw ⟨k.1,k.2.1,earlyNext k.2.2⟩ m
  have y : B = U := d.first.trans cut.1.symm
  subst B
  have r : T = R := (List.cons.inj (d.low.symm.trans cut.2)).2
  subst T
  have raw := old.1
  unfold Raw at raw
  rw [List.length_append,List.length_singleton] at raw
  obtain ⟨f,j,u,v,r⟩ := raw _ _ _ d
  rw [Phys.shift_cols]
  have e : U.length = P.length := List.length_map _
  rw [e,show A.length+1+1+P.length=A.length+1+P.length+1 by omega] at u r
  refine ⟨f,j,u,v,?_⟩
  rw [← shift_square le_rfl,Phys.shift_cols]
  exact r
end R5Z.HistPrefix
