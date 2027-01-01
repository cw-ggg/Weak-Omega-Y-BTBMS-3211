import R5ZHistPrefixReturn
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

/-- 旧号即使在下一门的高正文、内价或已退出高段之后首次出现，均只比较旧门的原始首截。 -/
theorem suffixBound (h : Host A b) (k : KeyOK A.length s) (P : Stack) (Q : List Key)
    (gap : Gap A.length 1 (A ++ [b]) (receive A b Q))
    (fit : Fit (A.length+1+1) V) (se : Sealed (receive A b Q) V)
    (closed : Sealed (A ++ [b]) (forest P))
    (lay : V.cols = P.map (move A.length 1) ++ move A.length 1 (crown A.length b s P) :: R)
    (fin : Finish (A ++ [b] ++ (P ++ [crown A.length b s P])) (project A.length (forest R)) (forest U))
    (pos : j.x = A.length+1+P.length+1) (same : j.s = s)
    (old : beta j (forest (top (A.length+1+P.length+1) s R)) ≤ shift A.length 1 (shift A.length (1+P.length) (forest P)))
    (x : g.x = A.length+1+P.length) (u : g.s = s) : beta g (forest U) ≤ shift A.length (1+P.length) (forest P) := by
  let L := P ++ [crown A.length b s P]
  have t : V = forest (L.map (move A.length 1) ++ R) := by
    apply cols_inj;simpa [L,forest,Tree.cols] using lay
  rw [t] at fit se
  have f := (fit_append.mp fit).2
  rw [List.length_map,show A.length+1+1+L.length = j.x+1 by simp [L,pos];omega] at f
  have e := betaTop j f.2
  rw [pos,same] at e
  rw [← e] at old
  exact projectBound (by rw [x];omega) (by rw [x,pos]) (same.trans u.symm)
    (by rw [u];exact k.2.2) (gap.append L) f.1 (seal_drop se) fin (shiftedPrefix h k P closed) old
end R5Z.HistPrefix
