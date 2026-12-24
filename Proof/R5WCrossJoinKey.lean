import R5WCrossJoinPath
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WCrossJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra)
open R5WCrossStep (Below Valid depth)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x y t f h : Old V} {z w i j p q : Num V}
local notation "H₀" => M.toHeadData
local notation "ma" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))
open R5WRebase (limit)

/-- 旧请求的同一发送者严格付首切键。不假设副本曾在旧表登记。 -/
theorem open_lt (fall : R5WSlotsReview.Fall X) (tested : ∀ i, R5WCrossOpen.Check R D (X.d i))
    (pair : Payer X y t w) : (X.pre.raw X.pre.first).key y < (X.pre.raw X.pre.first).key t := by
  obtain ⟨⟨sel,b,u,p,q,h,_,st,nxt,down,_,_,ld,ly,_⟩,x,z,f,k,v,e,j,i,pick,load,chain,hk,fr,rt,eq,rep,lo,inh⟩ := pair
  have val := (physical X pick load).1
  have step : Below R z w := by rw [eq];exact R5WCrossStep.frame_below R val fr e rt.2.1
  have loc' : loc R w = site R (R5WLetterRows.height R z k) (R.S (phys R z)) j := by
    rw [eq];exact fr.loc R val.1 e j
  have high : phys R z < R5WBranches.base R w := by
    rw [R5WBranches.base,loc',bottom,site,R.left_pair,R.right_pair,R5WBlocks.lt_next]
  have par : R5WHistory.Parent R (head R w) R.zero (phys R z) := by
    rw [head,R5WBranches.word,col,loc',layer,site,R.left_pair,R.left_pair,R.right_pair];exact rt.2.2
  have low : i < phys R q := by
    obtain ⟨_,_,_,c⟩ := readLive ma ph (R5WChanges.present run₀ sel)
    obtain ⟨r,s,_,st',l',entry,_⟩ := R5WFreeze.Child.read R c
    obtain ⟨rfl,rfl⟩ := Load.unique R l' ld
    rw [reply_unique R rep nxt.2]
    rw [reply_unique R st.2.2.2.2 st'.2.2.2.2]
    exact (ld.1 _ _ entry).1
  obtain ⟨_,film,_⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  have colors := (R5WRebase.checked R X.names (R5WTapes.terminal X.history) X.old fall X.src.marked).2.2.2.1
  obtain ⟨l,_,_,idt⟩ := R5WRebase.identity R X.names (R5WRebase.append_of R X.names X.cert X.src X.old fall) w
  have bill := old_paid X fall tested pick chain ld load step down high par rep lo low idt
  obtain ⟨a,upper⟩ := ceiling X sel
  have child := (R5WLetterOrder.inherit_script X film pick load hk loc' rt.2.1 rep inh a).2 l (phys R w)
  have live := R5WChanges.present run₀ sel
  obtain ⟨bound,k,s,ls,att⟩ := R5WChanges.layer_of ma ph run₀ X.src X.pool live ld
  have sender := R5WTerminal.script ma ph run₀ X.src X.pool live ld ls rfl att
    (film k s q ls att bound _ st.2.2.2.2 l (phys R w))
  obtain ⟨i,zero⟩ := zero_slot ma ph run₀ sel
  have sl : ∀ i b, R5WFreeze.Slot R H₀ y i b ↔ R5WFreeze.Slot R H₀ t i b :=
    fun _ _ => (Load.slot R ly).trans (Load.slot R ld).symm
  have left : Transfer R H₀ t a y (loc R w) :=
    ⟨by rw [address_eq R ly],by rw [address_eq R ly];exact down.2.1.2.1,
      ⟨_,(sl _ _).mpr zero⟩,fun _ _ v => .inl ((sl _ _).mp v)⟩
  have right : Transfer R H₀ t a t (loc R q) :=
    ⟨by rw [address_eq R ld],by rw [address_eq R ld];exact down.1.2.1,
      ⟨_,zero⟩,fun _ _ v => .inl v⟩
  have le : limit R H₀ t ≤ phys R w := by rw [R5WRebase.limit,address_eq R ld];exact (Below.lt R down).le
  obtain ⟨r,sr⟩ := self_scale ma ph run₀ sel upper (i := l) (fun j h => idt j (h.trans le))
  have sc : Scale R H₀ t a l (phys R w) r :=
    ⟨fun i b h => ⟨(sr.value i b h).1,(sr.value i b h).2.trans le⟩,sr.mono⟩
  have ls := spelling left sc child
  have rs := spelling right sc sender
  have inc := left.inc right sc sc
  have cols := R5WRebase.columns_of_printed R colors inc ls.body rs.body X.ord
  have v := cols.open_key R X.top X.read (R5WRebase.Spelling.roots R X.top colors inc ls rs) left.real right.real
  rw [left.atSite,right.atSite] at v
  rw [(ma).table]
  exact v.mp bill
end
end R5WCrossJoin
