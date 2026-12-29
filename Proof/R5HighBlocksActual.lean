import R5HighBlocksSplit
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5500000
namespace R5HighBlocks.Order
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WRegister R5WLogic R5WChoose
open R5WInternal R5WPool R5WBranches R5WCode R5WHistory R5KProgram R5WRebase R5WGoodPart
open R5HighBlocks.Rows (Data Located)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {n : Nat} {D : Decoder n} {Q : Extra n} {R : RawModel (Tests V)}
  {H : HeadData V} {A₀ : Raw (Tests V)}
  (X : Request H R D (R5WLetterOrder.query D Q) A₀)
  (fall : ∀ i j, i < j → Earlier R (X.d j) (X.d i))
  (u : Fin (n+1)) (B : Data X u) (l : Located X u B)
local notation "Z₀" => X.first
local notation "T₀" => R5WBlocks.pool R X.d H X.root.key X.root.r

include fall in
theorem tested : ∀ i, R5WLetterRows.Check R n (X.d i) := by
  obtain ⟨_,_,_,_,_,_,_,p⟩ := R5WTapes.checked X.root.names X.history X.root.old fall X.root.src.marked
  exact fun i => (p i).2.2.1

def blocks : Blocks H Z₀ T₀ (Used X.audit u) X.letters.code := by
  have actual := fun c h => (of_located X u B (tested X fall) l (c := c) h).some
  have film := (R5WTapes.checked X.root.names X.history X.root.old fall X.root.src.marked).2.1
  refine ⟨B.row,B.len,B.kid,B.tag,B.low,B.read,B.dom,B.atKid,same X,test X,?_,?_,?_⟩
  · exact fun c d hc hd _ => equalAt film (actual c hc) (actual d hd)
  · intro K c hc i j le hj
    unfold K
    have ij : i ≤ j := le_of_not_gt (fun t => @not_lt_of_ge (Num V) (numOrder H).toPreorder _ _ le ((R5WKeys.num_order X.root.names _ _ R.less).mpr t))
    rw [B.tag_eq]
    exact weak fall (actual c hc) ij ((R5WKeys.num_order X.root.names _ _ R.less).mp hj)
  intro K c d hc hd lt
  unfold K
  rw [B.tag_eq]
  obtain ⟨i,hi,pre,diff⟩ := (actual d hd).split (actual c hc) fall lt
  refine ⟨i,(R5WKeys.num_order X.root.names _ _ R.less).mpr hi,?_,fun h => diff ((R5WKeys.num_order X.root.names _ _ R.less).mp h)⟩
  intro j hj
  obtain ⟨a,b,w⟩ := pre j ((R5WKeys.num_order X.root.names _ _ R.less).mp hj)
  exact ⟨(R5WKeys.num_order X.root.names _ _ R.less).mpr a,(R5WKeys.num_order X.root.names _ _ R.less).mpr b,w⟩

section
variable (Y : Request H R D (R5WCrossJoin.query D Q) A₀)

/-- 逐格在同一原池支付。闭格使用同一闭母的键与重量，开格使用原签发链的实选发送者。 -/
theorem actual : Y.Decomposition u := by
  obtain ⟨C,loc,_⟩ := Rows.actual Y u Y.active
  refine ⟨blocks Y Y.root.fall u C loc,?_⟩
  intro c used j lt y
  have tag : (blocks Y Y.root.fall u C loc).tag y = Y.first.name y := congrFun C.tag_eq _
  rw [tag]
  let A := (of_located Y u C (tested Y Y.root.fall) loc used).some
  have h : j < C.len c := (R5WKeys.num_order Y.root.names _ _ R.less).mp lt
  have hj := h.trans_eq A.size
  have real := Rows.real Y u A.ok A.o A.read.1 A.read.2.1 hj (A.read.2.2.2 _ hj)
  have pick := Y.picked A.o
  obtain ⟨f,l⟩ := (Rows.source Y A.o).1
  have val := (R5HighReadback.layer_of Y.root Y.k pick l).1
  have root := A.root h
  have sub : R5WCrossStep.Below R A.z (A.w j) :=
    R5WCrossStep.frame_below R val A.read.2.1 (num H (n-u.val)) root.2.1
  rcases real.2.2 with ⟨closed,eq,mem,bot⟩|⟨p,lo,reply,_,inh⟩
  · have oc := R5WReselectBody.occurs sub.2.1 (by
      rw [R5WBranches.word,col,A.loc_eq,layer,site,R.left_pair,R.left_pair,R.right_pair];exact closed)
    obtain ⟨ip,i,_,mom,down,sm⟩ := R5HighReadback.pay_closed Y.root Y.k Y.root.cost pick l sub oc
    obtain ⟨_,_,_,_,_,_,_,test⟩ := R5WTapes.checked Y.root.names Y.history Y.root.old Y.root.fall Y.root.src.marked
    have strict := R5WCrossClosed.strict Y.root.names Y.root.src Y.history Y.root.old Y.root.fall (fun i => (test i).2.2.2.2.1)
    have key := (R5WCrossClosed.same_mother Y.root.mem strict Y.root.cmp ip mom down).2
    have ey : y = numeral H (A.w j) := eq
    exact .inl ⟨bot,mem,_,⟨i,rfl⟩,by rw [ey];exact key,by rw [ey];exact sm⟩
  obtain ⟨live,b,t,_,_,q,_,_,path,sel,_,eqP,send,_,down,_,_,ld,ly,_,nt,ny⟩ :=
    R5HighReadback.open_source Y.root Y.k pick l sub reply inh
  have par : Parent R (head R (A.w j)) R.zero (phys R A.z) := by
    rw [head,R5WBranches.word,col,A.loc_eq,layer,site,R.left_pair,R.left_pair,R.right_pair]
    exact root.2.2
  have phy := R5HighReadback.picked_physical Y.root Y.k sel ld
  have small : Y.first.size y < Y.first.size t := by
    change (R5WCrossSize.rank R Y.root.names Y.root.r).size (C.kid c j) < (R5WCrossSize.rank R Y.root.names Y.root.r).size t
    rw [R5WCrossSize.rank_at R Y.root.names Y.root.r ld,R5WCrossSize.rank_at R Y.root.names Y.root.r ly]
    exact cast_order R Y.root.names (R5WCrossSize.below R phy down)
  refine .inr ⟨?_,R5HighReadback.member Y.root Y.k live,rfl,t,sel,nt.trans ny.symm,?_,small⟩
  · exact fun bad => WithBot.coe_ne_bot (ny.symm.trans bad)
  rcases down.2.2.2 with flat|deep
  · exact R5HighReadback.flatKey Y.root Y.k Y.history Y.scale Y.value pick l path sel ld live ly sub down flat.1 par reply (eqP ▸ send.2) lo
  exact R5HighReadback.deepKey Y.root Y.k Y.top Y.read Y.cert Y.history pick l sel path ld live ly sub down deep par reply lo
end
end
end R5HighBlocks.Order
