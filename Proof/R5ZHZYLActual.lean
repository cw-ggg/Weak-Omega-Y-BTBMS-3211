import R5ZHZYLSplit
/-! 在 Ground 的同一预执行上改写 R5WReselectActual。 -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5ZHZYL.Order
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WRegister R5WLogic R5WChoose
open R5WInternal R5WPool R5WBranches R5WCode R5WHistory R5KProgram R5WRebase R5WGoodPart
open R5ZHZYL.Front (Data Located)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {n : Nat} {D : Decoder n} {Q : Extra n} {R : RawModel (Tests V)}
  {M : Bare.Ground V} {ℓ : ℕ}
  (X : Request M R D (R5WLetterOrder.query D Q) ℓ)
  (fall : ∀ i j, i < j → Earlier R (X.d j) (X.d i))
  (u : Fin (n+1)) (B : Data X.audit X.letters u) (l : Located X.audit X.letters u B)
local notation "H₀" => M.toHeadData
local notation "Z₀" => X.pre.raw X.pre.first
local notation "T₀" => R5WBlocks.pool R X.d H₀ X.key X.r
local notation "pick₀" => X.pick

include fall in
theorem tested : ∀ i, R5WLetterRows.Check R n (X.d i) := by
  obtain ⟨_,_,_,_,_,_,_,p⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  exact fun i => (p i).2.2.1

def blocks : Blocks H₀ Z₀ T₀ (Used X.audit u) X.letters.code := by
  have actual := fun c h => (of_located X u B (tested X fall) l (c := c) h).some
  have film := (R5WTapes.checked X.names X.history X.old fall X.src.marked).2.1
  refine ⟨B.row,B.len,B.kid,(first X).name,tag X,B.read,B.dom,B.atKid,same X,test X,?_,?_,?_⟩
  · exact fun c d hc hd _ => equalAt film (actual c hc) (actual d hd)
  · intro K c hc i j le hj
    unfold K
    have ij : i ≤ j := le_of_not_gt (fun t => @not_lt_of_ge (Num V) (numOrder H₀).toPreorder _ _ le ((R5WKeys.num_order X.names _ _ R.less).mpr t))
    exact weak fall (actual c hc) ij ((R5WKeys.num_order X.names _ _ R.less).mp hj)
  intro K c d hc hd lt
  unfold K
  obtain ⟨i,hi,pre,diff⟩ := (actual d hd).split (actual c hc) fall lt
  refine ⟨i,(R5WKeys.num_order X.names _ _ R.less).mpr hi,?_,fun h => diff ((R5WKeys.num_order X.names _ _ R.less).mp h)⟩
  intro j hj
  obtain ⟨a,b,w⟩ := pre j ((R5WKeys.num_order X.names _ _ R.less).mp hj)
  exact ⟨(R5WKeys.num_order X.names _ _ R.less).mpr a,(R5WKeys.num_order X.names _ _ R.less).mpr b,w⟩

section
variable (Y : Request M R D (R5WCrossJoin.query D Q) ℓ)
local notation "ma" => Y.mat
local notation "ph" => Y.ph
local notation "run₀" => Y.run

/-- 由新预执行的实出现造行。同一闭母或同名实选项同时给出两项严格界。 -/
theorem actual : ∃ W : Blocks H₀ (first Y) (pool Y) (Used Y.audit u) Y.letters.code,
    Payments W (Set.range Y.u) Y.pick := by
  obtain ⟨p,pr⟩ := R5ZHZYL.priority M
  obtain ⟨C,loc,_⟩ := Front.actual Y.audit Y.letters u Y.front p pr
  refine ⟨blocks Y Y.fall u C loc,?_⟩
  intro c used j lt y
  have tag : (blocks Y Y.fall u C loc).tag y = (Y.pre.raw Y.pre.first).name y := rfl
  rw [tag]
  let A := (of_located Y u C (tested Y Y.fall) loc used).some
  have hj := ((R5WKeys.num_order Y.names _ _ R.less).mp lt).trans_eq A.size
  have out := A.read.2.2.2 j hj
  have pick := Y.picked A.o
  obtain ⟨f,l⟩ := (Rows.source Y A.o).1
  have fr := A.read.2.1
  have h := A.root (((R5WKeys.num_order Y.names _ _ R.less).mp lt) : j < C.len c)
  obtain ⟨bare,one|⟨p,lo,pa⟩⟩ := A.cut.2.2.2 _ h.2.1 h.1 h.2.2
  · obtain ⟨_,_,_,_,_,_,_,test⟩ := R5WTapes.checked Y.names Y.history Y.old Y.fall Y.src.marked
    have strict := R5WCrossClosed.strict Y.names Y.src Y.history Y.old Y.fall (fun i => (test i).2.2.2.2.1)
    obtain ⟨_,m,_,eq,_⟩ := R5WCrossStep.layer_of ma ph run₀ Y.src Y.pool pick l
    have walk := fr.1
    rw [eq] at walk
    have bound := (R5WPool.level_bound R (Y.src.marked m).2.1 walk).2
    rw [fr.2.2.2.2.1,R.left_pair] at bound
    have cl : R5WBlocks.Closed R (R5WLetterRows.height R A.z A.t) (A.atCol j) :=
      ⟨h.2.1,.inr ⟨one,(R5WBranches.bare R (Y.src.marked m).2.1.1 bound h.2.1 h.2.2.1).mpr bare⟩⟩
    obtain ⟨_,bot,mem,k,_,_,_,_,key,size⟩ := R5WCrossClosed.closed_cell ma ph run₀ Y.src Y.pool
      strict Y.cmp Y.cost pick l fr cl (e := num H₀ (n-u.val)) out
    exact .inl ⟨bot,mem,_,⟨k,rfl⟩,key,size⟩
  have hi := (Rows.physical Y u A.o A.read.1).1
  obtain ⟨_,mem,_,t,_,_,_,_,sel,_,_,_,_,nt,ny,key,size⟩ := R5WCrossOpen.open_cell ma ph run₀
    Y.src Y.pool Y.top Y.read Y.cert Y.history Y.old Y.fall (q := Y.p) Y.costEq pick l hi fr hj (.inl ⟨bare,pa⟩) lo out
  exact .inr ⟨ny ▸ WithBot.coe_ne_bot,mem,rfl,t,sel,nt.trans ny.symm,key,size⟩

end
end
end R5ZHZYL.Order
