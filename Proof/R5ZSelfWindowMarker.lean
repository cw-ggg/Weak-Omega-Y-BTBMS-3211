import R5ZSelfWindowRows
/-! 七位标尺的真实第一支和各支的前缀区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace R5ZSelfWindow
open OmegaY.Normalization.Scale Table Machine OmegaY.Expansion Dynamics
open OmegaY.PTO (rho child)
open R5Z.LetterRun R5Z.StrongRun
open R5ZSelfRank (marker src calibration)
open R5ZSelfWriteY (Valid represent)
open Ordinal
open scoped Ordinal
noncomputable section

def ruler : GeneratedExpr := calibration.choose

theorem word : ruler.val.val = marker := calibration.choose_spec.1

theorem value : rho ruler = OmegaY.PTO.b 2 * rho src := calibration.choose_spec.2.2

def preGrid : Grid :=
  let a := [some (bare 0 0),none,some (bare 2 1)]
  let c := a ++ [some (bare 3 0),some (bare 0 0)]
  [[],[some (bare 0 2)],a.take 2,a,a ++ [some (bare 3 1)],c,c ++ [some (bare 3 0)]]

def part (k : ℕ) := child ruler (k+1)

theorem partZero : (part 0).val.val = start ++ [24,50] := by
  obtain ⟨s,e,_,l,r⟩ := represent (g:=preGrid) (by unfold Valid;decide +kernel)
  have v := (restore_records (quickInput_ok s)).shows
  rw [r,l] at v
  have p : s.val = [1,4,2,5,15,24] ++ [50] := by rw [e,R5ZFullWriteY.digits_eq];decide +kernel
  have a : anchor (restore preGrid).cols 6 = 5 := by
    apply OneY.Normalization.Machine.last_eq (by decide : 5 < 6)
    · exact (R5ZSelfRank.same_iff (v (by decide : 5 < 7)) (v (by decide : 6 < 7))).mp
        (by unfold R5ZSelfRank.same;decide +kernel)
    intro j k g;omega
  have q := R5ZSelfRank.unit_step (s:=ruler.val) (u:=[1,4,2,5,15,24]) (k:=50) word p (by decide) v
    (by change anchor (restore preGrid).cols 6 + 1 = 6;rw [a])
  exact (congrArg Subtype.val q).trans p

theorem allParts : StrictMono (fun n => rho (child ruler n)) ∧
    (⨆ n, rho (child ruler n)) = rho ruler :=
  R5PointWeak.children (u:=[4,2,5,15,24]) (t:=51) word (by decide)

theorem small (k : ℕ) : rho (part k) < rho ruler :=
  OmegaY.PTO.child_lt ruler (by rw [word];decide) _

theorem supParts : (⨆ k, rho (part k)) = rho ruler := by
  refine le_antisymm (Ordinal.iSup_le fun k => (small k).le) ?_
  rw [←allParts.2]
  exact Ordinal.iSup_le fun n => (allParts.1.monotone (Nat.le_succ n)).trans
    (Ordinal.le_iSup (fun i => rho (part i)) n)

theorem nested {i j : ℕ} (l : i ≤ j) : (part i).val.val <+: (part j).val.val :=
  next_prefix _ (Nat.succ_le_succ l)

theorem convex {α : Type} [LinearOrder α] {p v w : List α} (f : p <+: w) (a : p ≤ v) (b : v ≤ w) :
    p <+: v := by
  obtain ⟨t,rfl⟩ := f
  induction p generalizing v with
  | nil => exact ⟨v,rfl⟩
  | cons x p ih =>
    cases v with
    | nil => exact (a.not_gt (.nil)).elim
    | cons y v =>
      obtain rfl : x = y := le_antisymm (le_of_not_gt fun l => a.not_gt (.rel l))
        (le_of_not_gt fun l => b.not_gt (.rel l))
      obtain ⟨r,e⟩ := ih (v:=v) (le_of_not_gt fun l => a.not_gt (.cons l))
        (le_of_not_gt fun l => b.not_gt (.cons l))
      exact ⟨r,by rw [List.cons_append,e]⟩

theorem partCut (k : ℕ) (s : GeneratedExpr) :
    (part k).val.val <+: s.val.val ↔ rho (part k) ≤ rho s ∧ rho s < rho ruler := by
  constructor
  · intro f
    obtain ⟨t,e⟩ := (nested (Nat.zero_le k)).trans f
    rw [←not_lt,R5Global.less,R5Global.less]
    refine ⟨f.le,?_⟩
    rw [←e,partZero,word]
    exact List.Lex.cons (.cons (.cons (.cons (.cons (.cons (.rel (show 50 < 51 by decide)))))))
  rintro ⟨a,b⟩
  rw [←supParts] at b
  obtain ⟨j,h⟩ := Ordinal.lt_iSup_iff.mp b
  have l : k < j := Nat.lt_of_succ_lt_succ (allParts.1.lt_iff_lt.mp (a.trans_lt h))
  rw [←not_lt,R5Global.less,not_lt] at a
  exact convex (nested l.le) a ((R5Global.less _ _).mp h).le
end
end R5ZSelfWindow
