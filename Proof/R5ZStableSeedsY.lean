import R5ZStableScanY
import R5ZCantorWindow

/-! 二位原生种子的强代表、加帽和实际单字母。 -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace R5ZStableSeeds
open R5Z R5Z.Letter R5Z.StrongRun R5Z.LetterRun
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5ZStableEntryY
open R5ZStableScanY (line)
open R5Z.Cantor (Named)
open R5Z.Cantor.Queries (weak)

/-- 先降末数，旧列的峰 `bare 1 k` 移至新表的 `level k`。 -/
theorem cap_seed (k : ℕ) : capY [1,2,k+5] = line k := by
  obtain ⟨s,e,_,u,_⟩ := seed_output k
  have a : AllHigh s := by
    refine ⟨u,?_⟩
    intro i l b
    have z : i < 3 := by change i < s.val.length at b;rw [e] at b;exact b
    obtain rfl : i = 2 := by omega
    simp [e]
  obtain ⟨t,x,p,c⟩ := (capY_cap a).mp rfl
  obtain rfl : x = 2 := Nat.succ.inj (p.left.symm.trans (by rw [code_n,len,e];rfl))
  obtain ⟨_,_,_,_,v,w,m⟩ := p.lower
  obtain ⟨r,i,b,z,f⟩ := R5Global.last_peak ((code_n _).symm.trans p.left) v
  obtain ⟨y,j,d,h,g⟩ := R5Global.last_peak ((code_n _).symm.trans p.width) w
  rw [b,d] at m
  rw [e] at f z c
  simp at f z
  obtain ⟨r',l,sh⟩ := moved_seed k
  have eqr : r' = r := Subtype.ext (l.trans (by rw [z];simp;omega))
  rw [eqr] at sh
  have slid := sh.slide
  rw [base_size] at slid
  have old : (code r).Peak 2 (bare 1 k) 1 := slid.peak (Single.push Nat.one_pos 1) (base_peak k)
  have new : (code y).Peak 3 (level k) 2 := m.peak (Single.push (by decide : 1 < 2) 1) old
  have pre := (Split.anchor a p).first
  rw [pre] at h g
  have inp : SupportY.Input y := input_of (by rw [h];rfl) (by
    intro n l b
    have b' : n < 4 := by rw [len,h] at b;exact b
    obtain rfl : n = 3 := by omega
    have q := SupportY.larger (touch new.bit)
    rw [show R5Series.Figure.Affine.num y.val 2 = 4 by rw [h];rfl] at q
    exact q)
  have dir : OY.Direct (code y) 2 3 := ⟨touch new.bit,fun _ t => Nat.le_of_lt_succ t.lt⟩
  have q := level_digit inp dir new
  rw [h] at q
  change j+1 = k+8 at q
  rw [c,g,show j+2 = k+9 by omega];rfl

theorem blocksY (k : ℕ) : weak.blocks [1,k+3] = [line k] := by
  rw [show weak.blocks = LetterRun.entry from rfl]
  rw [LetterRun.entry,strong_seed,letters_cut4]
  have e : cut4 [1,2,k+5] = ([1,2,k+5],[]) := by
    simp [cut4_cons,splitDigit,show cut4 [] = ([],[]) from rfl]
  rw [e];exact congrArg (fun v => [v]) (cap_seed k)

open R5ZZoneYRun R5Z.Letter.SupportY in
theorem supportY (k : ℕ) : weak.support (line k) = [] := by
  change R5ZZoneYRun.supportLeaves [4,k+9] = _
  have a : owner [1,2,4] (k+9) = some 4 := by simp [owner]
  have n : names [4,k+9] = [] := by
    rw [names,at_four,List.length_singleton,sweep_cons,a]
    simp only [if_neg (show ¬k+9 ≤ limit false 4 by change ¬k+9 ≤ 5;omega)]
    rfl
  rw [supportLeaves,n];rfl

theorem treeY (k : ℕ) : R5ZTreeY.tree (line k) = .node (line k) (.tail []) (.tail []) := by
  have j := R5ZTreeY.joined (R5ZStableScanY.line_ok k).1.1.2 (ds:=[]) (by simp [Pieces]) R5ZTreeY.zero
  rw [show R5ZTreeY.raw [] [] = [] from rfl,List.append_nil] at j
  rw [R5ZTreeY.tree_eq (R5ZStableScanY.line_ok k).1.1.1,j.2.1,j.2.2];rfl
end R5ZStableSeeds
