import R5ZTipCompressBT
import R5ZStableScanYRead
import R5ZStableScanYGrid
import R5ZCantorLiftFirst
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
namespace R5ZStableScanY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
open R5ZTipCompress
open R5ZTipStruct (stage resolveTrees Pass)
open Cantor.Queries.LiftRun
open Cantor.Codec (words forests)
open R5ZRenameBT (least)
open BTBMS (Forest)

def sample : Y := [4,8,13]
def branch : YTree := .mk (.odd 0 [(0,empty)] [evenTree]) empty

theorem actual : read sample = some [branch] := by
  obtain ⟨s,e,k,_⟩ := checked false
  have c (i : ℕ) (z : i = 2 ∨ i = 3) : cell (fullHead sample) 4 i = some secondRow := by
    rw [show fullHead sample = s.val from e.symm,cell_iff]
    constructor
    · rw [k,Forest.Relative.Cert.bit];rcases z with rfl|rfl <;> decide +kernel
    intro g h
    rw [k,Forest.Relative.Cert.bit] at h
    rcases z with rfl|rfl <;>
      simp [grid,Forest.Relative.Cert.low,Forest.Relative.Cert.base] at h <;>
      rcases h with rfl|rfl <;> first | exact first_lt.le | exact le_rfl
  have z : visibleRoots sample = [3] := by
    rw [visibleRoots,show roots sample = [3] from rfl]
    have n : omitRoot sample 3 = false := by
      rw [omitRoot];simp only [show num (fullHead sample) 3 = 8 from rfl,lt_self_iff_false,false_and,
        decide_false]
    simp [n]
  have low : lower (fullHead sample) 3 = some (.mk [evenTree] []) := by
    rw [lower,if_neg (by decide +kernel),if_pos]
    exact ⟨rfl,rfl,by decide +kernel,c 2 (.inl rfl),c 3 (.inr rfl)⟩
  rw [read,z,List.mapM_cons,child,show amount (fullHead sample) 3 = some (0,0) from rfl]
  simp only [Option.bind_eq_bind,Option.bind_some,low];rfl

def yCodec := codec words YSide.frame R5ZTipStruct.Tip.k 2
def bCodec := codec forests BT.frame R5ZTipStruct.Tip.k 2

def ordinary : R5ZTipStruct.Tree Forest :=
  .mk (.odd 0 [(0,.mk [] .empty)] [.mk (.even two (BT.frame.body least) []) (.mk [] .empty)])
    (.mk [] .empty)

theorem compressed :
    yCodec.compressTip 0 two (YSide.encode [1,2,4]) [] = some ([4],[]) ∧
    yCodec.expandTip 0 two [4] [] = some (YSide.encode [1,2,4],[]) ∧
    bCodec.compressTip 0 two (BT.frame.body least) [] = some (least,[]) ∧
    bCodec.expandTip 0 two least [] = some (BT.frame.body least,[]) := ⟨rfl,rfl,rfl,rfl⟩

def go (r : Y → Option Forest) : Pass Y Forest := ⟨words.changeSmall forests,toB r⟩
def back (r : Forest → Option Y) : Pass Forest Y := ⟨forests.changeSmall words,toY r⟩

theorem swap (r : Y → Option Forest) (q : Forest → Option Y) :
    resolveTrees yCodec bCodec (go r) sample 4 [branch] = some ([([4],least)],[ordinary]) ∧
    R5ZTipStruct.forest bCodec yCodec (back q) 0 4 [ordinary] = some ([(least,[4])],[branch]) := by
  constructor <;> rfl
end R5ZStableScanY
