import R5WJoinLocal

/-! 先定层数、受检程序，再量化模型。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WJoin
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}

def Local (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D Q R.toRaw), X.Paid

theorem safe (cert : Certified D E) (lin : D.Linear) (ver : Verified D (checks D Q))
    (loc : Local D Q) : D.SafeWords (n+1) := by
  intro U V M W
  rintro ⟨B,real,path⟩
  obtain ⟨N,names⟩ := Eliminate.expanded M
  letI := numOrder N.toHeadData
  obtain ⟨_,_,R,d,t,_,_,_,_,h,mix,col⟩ := from_real cert lin ver M N names real path
  obtain ⟨j,book,src,_,_,I,o,key,r,cmp,cost,_,_,_,_,_,u,seed,ad,pool,_,F,adm,shift,best⟩ :=
    R5WFreeze.input R names cert ver col.words col.marks col.earlier h mix
  obtain rfl := same_history col.book book
  obtain ⟨b,sound,profile⟩ := checked names col.book col.words col.earlier
  obtain ⟨A,B',C,K,lA,lB,lC,lK,ord,P,s,k,p,trim,top,read,value,bare,⟨letters⟩,_,priority⟩ :=
    R5WRender.priced R N names sound
  let X : Request N R D Q R.toRaw :=
    ⟨names,h,mix,E,cert,d,_,col.book,col.words,src,b,sound,profile,u,ad,pool,F,adm,shift,
      I,key,r,cmp,cost,best,A,B',C,K,ord,P,s,k,p,trim,top,read,value,letters,priority⟩
  obtain ⟨G,ordG,L,c,price,windows⟩ := loc _ N R X
  exact R5WJoin.stop c price cert col.book col.words col.marks col.earlier pool seed cmp cost best
    s value top read bare priority windows

theorem iso (data : ∀ b, ∃ n, b ≤ n ∧ ∃ (D : Decoder n) (E : BitTest (good n)) (Q : Extra n),
    Certified D E ∧ D.Linear ∧ Verified D (checks D Q) ∧ Local D Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WCode.iso_cofinal
  intro b
  obtain ⟨n,l,D,_,_,c,lin,ver,r⟩ := data b
  exact ⟨n,n+1,l,D,safe c lin ver r⟩

def program (n : ℕ) (Q : Extra n := R5WSiblings.unitCheck n) : Decoder n :=
  (available n Q).choose

theorem fixed (loc : Local (program n Q) Q) : (program n Q).SafeWords (n+1) := by
  obtain ⟨_,c,lin,ver⟩ := (available n Q).choose_spec
  exact safe c lin ver loc

theorem cofinal (data : ∀ b, ∃ n, b ≤ n ∧ ∃ Q : Extra n, Local (program n Q) Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WCode.iso_cofinal
  intro b
  obtain ⟨n,l,Q,r⟩ := data b
  exact ⟨n,n+1,l,program n Q,fixed r⟩
end
end R5WJoin
