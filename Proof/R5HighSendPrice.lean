import R5HighSendRoot
import R5HighLedger
import R5HighPriceCuts
import R5HighPricePhysical

/-! 保留了首切的记录才参与支付，初始未选池不需要满足全行价格界。 -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WBranches R5WFreeze R5WHistory R5WCode R5KProgram
open R5WCrossStep (Below depth)
open R5WChanges (Copy lookup used query count Boundary Diff)
open R5WReselectSend (Record Check Bill Scan)
open R5WRender (entire originAt)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {u : Num V → Old V} {L : Old V → Prop} {n : ℕ} {D : Decoder n}
  {x y f h : Old V} {z w s t v i j k r : Num V}
open R5WKeys (lengthAt)
theorem Facts.logged (X : Facts R H D u L) (pick : L x) (load : Load R H x z f) (lt : i < lengthAt R H x) :
    R5WPrices.Logged R H x (R5WPrices.val R (R5WPrices.col R H x) i) := by
  obtain ⟨n,s,v,a⟩ := frame X pick load
  have val := a.valid
  have ls := a.listed
  have att := a.attached
  obtain ⟨_,_,_,_,_,more⟩ := R5WLinkPrices.checked_layers R X.names X.history.finalCheck X.old X.fall
  have test (j) : R5WKeys.Profile R (X.d j) := (more j).2.2.1
  have uz := val.2.1
  have lt' : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ uz
  have row := (((X.src.inspect n).layer ls).2 _ lt' (base_le R _ _)).1
  have atZ : get R s (phys R z) = head R z := att.2.2 _ uz
  have simple := (X.src.simple n).simple ls lt'
  obtain ⟨j,jl,e⟩ := ls
  have v := test n j jl
  simp only [e,R.left_pair,R.right_pair] at v
  rw [lengthAt,address_eq R load] at lt
  have q := v _ lt' (base_le R _ _).not_gt i (by rw [atZ];exact lt)
  rw [atZ] at q
  rw [R5WPrices.Logged,R5WPrices.val,R5WPrices.col,address_eq R load]
  intro k l
  unfold R5WPrices.TokenOK
  rcases q _ l with ⟨tag,hi|⟨p,w,r,b⟩⟩|⟨tag,r⟩
  · rw [if_pos tag,R5WPrices.baseAt,address_eq R load];exact .inl hi
  · rw [if_pos tag]
    obtain ⟨b,c⟩ := X.toStock.prior X.src X.pool pick load a.lines simple row.2.1 w le_rfl b
    exact .inr ⟨b,p,r,c⟩
  rw [if_neg tag];exact r



end

open HeadClock.OldDef R5HighEvents R5HighUp R5HighPrice
open R5WKeys (lengthAt)
noncomputable section
variable {B : Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {d K n : ℕ} {D : Decoder d}
  {A C J Key : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J] [LinearOrder Key]
  {P : R5WKeys.Parts B.H A J} {ord : R5WKeys.TextOrder R B.H A}
  {G : Grid K n B} {Y : G.E → Fibre B.H (WithBot Key) (O B.H)} {c : Carrier Y}
  {u : Num B.V → Obj B} {L : Obj B → Prop} {X : Facts R B.H D u L}
  {sound : R5WPrices.Sound R D} {names : BareRun.Named B.H}
  {trim : R5WPrices.Trim ord (R5WPrices.pureZero sound names) C}
  {tar : R5HighPrice.Table R D P trim.alpha K n} {z : Ranks B.H C K}

/-- 首切选集上的实际整行，由上游位检验和旧降列词图传入。 -/
theorem physical (X : Facts R B.H D u L) (h : Checks B (K+1) n)
    (term : ∀ i, terminal (K+1) n (Tests B.V) (X.d i))
    (top : R5WKeys.Complete R ord P) (len : tar.len = lengthAt R B.H)
    {x : Obj B} (q : L x) : tar.Row x := by
  obtain ⟨a,f,l⟩ := X.toStock.loaded q
  obtain ⟨i,_,_,b⟩ := frame X q l
  exact R5HighLedger.physicalLogged h sound top names trim tar l b.valid (by rw [b.src]; exact term i)
    (X.ordered q) (fun _ t => X.logged q l t) (congrFun len x).le

omit [LinearOrder Key] in
theorem pulse (w : (tar.tariff z G).Laws c) (len : tar.len = lengthAt R B.H)
    (rows : ∀ e, G.first < e → ∀ x, (Y e).member x → tar.Row x)
    (reg : ∀ x, c.chosen G.mid x → tar.ready z x) : Pulse R D P Y (tar.tariff z G).point := by
  intro g e adj x m ne
  have first := (G.bounds g).1.trans_lt adj.1
  obtain ⟨l,h⟩ := w.threshold adj.1 adj.2 m ne
  obtain ⟨a,_,eq⟩ := w.change adj.1 adj.2 m ne
  let i := (tar.tariff z G).point g x
  have bill : G.bill (tar.cost z x i) = e.val := (G.bill_active a).trans (congrArg Subtype.val eq.symm)
  change i < tar.len x at l
  rw [← len]
  refine ⟨l,?_⟩
  intro y my j r
  have cov := R5HighPrice.Table.registered reg bill.le m l my r
  have right := (rows _ first x m).cost_lt (rows _ first y my) l r cov
  have left := (rows _ first y my).cost_lt (rows _ first x m) r l (fun t u => (cov u t).symm)
  exact ⟨(h _ my _ r).1.trans left,(h _ my _ r).2.trans (not_lt.symm.trans (not_congr right))⟩

#print axioms physical
#print axioms pulse
end
end R5HighSend
