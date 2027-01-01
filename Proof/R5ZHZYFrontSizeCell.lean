import R5ZHZYFrontSizePay
/-! 从 R5WCrossSizeCell 移至单点初切。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront.Start
open R5WCrossSize R5WCrossStep
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WTerminal (Chain CopyAt Inherit)
noncomputable section
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K]
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable (F : Start R names ad keys)

variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
include src pool
open R5WLetterRows (Frame input Store)
variable {v e p : Num V}

/-- 任意删帽起点。闭格按实际存入的数字，和选出的母列比较。 -/
theorem closed_size_cell {q : Ranking H} (cost : Priced R H q)
    (pick : F.pick x) (l : Load R H x z f)
    (a : Frame R z i v) (c : R5WBlocks.Closed R (R5WCrossStep.height R z i) j)
    (out : Store R H x (numeral H (R5WLetterRows.address R (R5WLetterRows.input R z i v e) j)) y) :
    let w := R5WLetterRows.address R (R5WLetterRows.input R z i v e) j
    y = numeral H w ∧ InPool R d w ∧ ∃ i p, u i = numeral H p ∧ Below R p w ∧ q.size y < q.size (u i) := by
  intro w
  have val := (F.layer_of src pool pick l).1
  have step := frame_below R val a e c.1
  have phy := F.picked_physical src pool pick l
  obtain ⟨s,t,_,eq,_⟩ := Valid.walk R step.2.1
  have bound := R5WBlocks.walk_physical R (m := k) (by rw [← step.2.2.1];exact phy) t _ le_rfl
  rw [← eq,← step.2.2.1] at bound
  have no : ∀ p, ¬Reply R (head R w) p := by
    apply none_of_closed R phy.1 bound
    rw [R5WBranches.word,col,R5WLetterRows.Frame.loc R a val.1 e j,layer,site,R.left_pair,R.left_pair,R.right_pair]
    exact c
  have eq := (R5WLetterRows.store_closed R no).mp out
  rw [eq]
  exact ⟨rfl,F.pay_closed src pool cost pick l step (R5WLetterRows.Frame.closed R a e c)⟩

/-- 开格取签发证明给的同一已选发送者。 -/
theorem open_size {q : Ranking H} (cost : F.p = R5WCrossSize.rank R names q)
    (pick : F.pick x) (l : Load R H x z f)
    (hi : i < len R (head R z)) (a : Frame R z i v)
    (hj : j < R5WLetterRows.count R (R5WLetterRows.input R z i v e))
    (reply : Reply R (get R (R5WCrossStep.height R z i) (R5WLetterRows.pos R (R5WLetterRows.input R z i v e) j)) p)
    (lt : p < phys R z)
    (out : Store R H x (numeral H (R5WLetterRows.child R (R5WLetterRows.input R z i v e) j)) y) :
    let w := R5WLetterRows.child R (R5WLetterRows.input R z i v e) j
    let Z := F.raw
    Z.member y ∧ ∃ b t v h, Slot R H x p b ∧ Chain H x t ∧ F.pick t ∧
      Load R H t v h ∧ Load R H y w h ∧ Below R v w ∧ CopyAt H t (numeral H w) y ∧
      Z.name t = ↑b ∧ Z.name y = ↑b ∧ Z.size y < Z.size t := by
  obtain ⟨_,mem,_,b,t,_,r,h,s,path,sel,_,down,_,_,ll,ly,cp,tag,tag'⟩ :=
    F.stored src pool pick l hi a hj reply lt out
  have phy := F.picked_physical src pool sel ll
  refine ⟨mem,b,t,r,h,s,path,sel,ll,ly,down,cp,tag,tag',?_⟩
  change F.p.size y < F.p.size t
  rw [cost,R5WCrossSize.rank_at R names q ll,R5WCrossSize.rank_at R names q ly]
  exact cast_order R names (below R phy down)
end
end R5ZHZYFront.Start
