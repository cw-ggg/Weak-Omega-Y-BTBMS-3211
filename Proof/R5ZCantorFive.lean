import R5ZCantorPairs
/-! The terminal digit five, including two additional literal entries of y4.tsv. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Cantor.Pairs
open R5Z.StrongRun
open OmegaY.Normalization.Scale Machine
open OmegaY.PTO (root)
open R5Series (base base_peak)
open R5TriProbe (L)
open R5ZFan (power plus_empty)
open R5Global (plus)
open R5Translator (Succeeds)

theorem five : strong (seed 0) = [1,2,5] := by
  obtain ⟨t,v,h⟩ := Letter.seed_four
  have z : Shift (base 0) (code t) := by
    refine ⟨by rw [R5Series.base_size];decide,by rw [R5Series.base_size];exact h.width,(h.pre (by decide : 1 < 2)).mpr (base_peak 0).bit,?_,by rw [R5Series.base_size];exact h.slide⟩
    intro k a;exact ((base_peak 0).high ((h.pre (by decide : 1 < 2)).mp a)).1
  change changeLast Nat.succ (readQuick (insertRoot (quickInput (root 0).val)).cache) = _
  rw [readQuick_eq,(z.records (quickInput_ok (root 0).val)).cache.read,v]
  rfl

theorem at_five (k : ℕ) : Succeeds Exchange.reference ([1,k+3,2,5],forest k 0) :=
  translated (Nat.zero_le k) five

theorem forest_eq (k j : ℕ) : forest k j = power (R5Global.plus (L k) (L j)) := by
  change R5Global.plus (power (R5Global.plus (L k) (L j))) .empty = _
  exact plus_empty _

theorem row_185 : Succeeds Exchange.reference ([1,4,2,5],
    .node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],[(0,.node [])],
      [(2,.node [[(3,.node [])]])]]) := by
  have h := at_five 1
  have e : forest 1 0 = .node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node [])]])],
      [(0,.node [])],[(2,.node [[(3,.node [])]])]] := by rfl
  rw [e] at h;exact h

theorem row_996 : Succeeds Exchange.reference ([1,5,2,5],
    .node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],[(1,.node [])]])],
      [(0,.node [])],[(2,.node [[(3,.node [])]])]]) := by
  have h := at_five 2
  have e : forest 2 0 = .node [[],[(0,.node [[(1,.node []),(1,.node [])],[(1,.node []),(1,.node [])],
      [(1,.node [])]])],[(0,.node [])],[(2,.node [[(3,.node [])]])]] := by rfl
  rw [e] at h;exact h

end R5Z.Cantor.Pairs
