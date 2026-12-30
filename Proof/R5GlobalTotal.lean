import R5GlobalFactor
import R5Global

/-! 全域双向程序归约到加法主项。供体只需覆盖非空且无内部 1 的弱词。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Series.Figure (Data raw)
open R5Translator (EqualRank Translation)
open R5WReselectReview (Cut)
open BTBMS (Forest)
variable {w : List ℕ} {x : Forest}

def Total (g : Translation) := ∀ s x, g.toOrdinary s = some x ↔ EqualRank s x

theorem Total.back {g : Translation} (t : Total g) (s : List ℕ) (x : Forest) :
    g.toWeak x = some s ↔ EqualRank s x := (g.inverse _ _).symm.trans (t s x)

def Covers (g : Translation) := ∀ s : GeneratedExpr, Atom s.val.val → ∃ x, g.toOrdinary s.val.val = some x

namespace Support
variable (f : Support) (g : Translation)

theorem factor_all (h : Covers f.toTranslation) (b : g.toOrdinary [] = some .empty)
    (y : GeneratedExpr) : ∃ x, f.Domain g (y.val.val,x) := by
  induction y using (InvImage.wf OmegaY.PTO.rho Ordinal.lt_wf).induction with
  | h y ih =>
    by_cases z : y.val.val = []
    · rw [z];exact ⟨_,.final b⟩
    obtain ⟨s,t,k⟩ := factor z
    obtain ⟨a,e⟩ := h s k.atom
    obtain ⟨d,v⟩ := ih t k.right
    obtain ⟨u,c,eq,r⟩ := f.room e
    have e0 : u = s := Subtype.ext (Subtype.ext (congrArg Prod.fst eq.symm))
    subst u
    rw [k.raw]
    exact ⟨_,.add (p:=(s.val.val,a)) e v ((r.less t).mp k.small)⟩

theorem total (h : Covers f.toTranslation) (b : g.toOrdinary [] = some .empty) : Total (f.sum g) := by
  intro s x
  refine ⟨(f.sum g).sound,fun u => ?_⟩
  obtain ⟨y,t,rfl,a,d⟩ := u
  obtain ⟨z,e⟩ := f.factor_all g h b y
  have q := f.pair g e
  have same : z = x := (q.2.2.identify (show EqualRank y.val.val x from ⟨y,t,rfl,a,d⟩)).mp rfl
  rw [← same];exact q.1

end Support
end R5Global
