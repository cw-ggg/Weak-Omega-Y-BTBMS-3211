import R5WReselectLast
import R5WReselectActual

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WReselect
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}

open R5WCrossJoin (query verify)

/-- 定价已由全体实槽构造。这里只检查其选定价格所得的一次执行。 -/
def Local (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (query D Q) R.toRaw),
      Paid.Last X (Order.prices X).some

theorem safe (cert : Certified D E) (lin : D.Linear) (ver : verify D Q)
    (loc : Local D Q) : D.SafeWords (n+1) := by
  intro U V M W
  rintro ⟨B,real,path⟩
  obtain ⟨N,names⟩ := Eliminate.expanded M
  letI := numOrder N.toHeadData
  obtain ⟨_,_,R,d,t,_,_,_,_,h,mix,col⟩ := from_real cert lin ver M N names real path
  obtain ⟨X,_,_,_⟩ := request names cert ver col.book col.words col.marks col.earlier h mix
  exact Paid.resolve X _ (loc _ N R X)

theorem available (n : ℕ) (Q : Extra n) :
    ∃ (D : Decoder n) (E : BitTest (good n)), Certified D E ∧ D.Linear ∧ verify D Q := by
  obtain ⟨D,T,c,l⟩ := R5WInternal.available n
  obtain ⟨E,u,v,w,_⟩ := R5WCrossJoin.joint c l Q
  exact ⟨E,T,u,v,w⟩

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
end R5WReselect
