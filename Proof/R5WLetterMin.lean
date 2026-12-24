import R5WLetterMinPrefix
import R5WJoin
import R5WGoodPartLayer

/-! 对每槽的非空旧字母集直接择取实现任意内数长最小前缀的成员。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5WLetterMin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WKeys Classical
open HeadClock R5WDescent R5WPrices R5WChanges R5WJoin
open R5WGoodPart (Used rawAt upper live_iff position_spec position)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : ℕ} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n} (X : Request M R D Q A₀)
  (i : Fin (n+1))

def letter (z : Point V) : X.C := X.trim.alpha.strip (n-i.val) (X.P.height z.1 z.2)

theorem decode (z : Point V) : X.trim.decode (letter X i z) = stream R M.toHeadData (n-i.val) z := by
  unfold letter
  rw [X.top.top]
  exact X.trim.spec _ (z.1,rise R (address R M.toHeadData z.1) z.2)

/-- 从保留的实际字母找回物理格和带界。 -/
theorem origin {c : X.C} (h : Used X.audit i c) :
    ∃ z : X.rows.Occ, ∃ j, (∃ k, X.audit.tails z i k = ↑c ∧ position X.audit i z k = j) ∧
      X.P.height z.val.1 j ∈ Set.Ico (X.trim.alpha.cap (n-i.val)) (X.trim.alpha.cap (n-i.val+1)) ∧
      letter X i (z.val.1,j) = c := by
  obtain ⟨z,k,t⟩ := h
  have lo := (live_iff X.audit i z k).mp (by rw [t];exact WithBot.coe_ne_bot)
  have hi := upper X.audit i z k
  obtain ⟨_,_,eq⟩ := position_spec X.audit i z t
  have v : R5WGoodPart.rawAt X.audit i z.val.1 z.val.2 k =
      ↑(X.P.height z.val.1 (position X.audit i z k)) := by
    unfold R5WGoodPart.rawAt at lo ⊢
    rw [form] at lo ⊢
    split at lo
    · rename_i u
      rw [if_pos u];rfl
    exact (WithBot.not_coe_le_bot _ lo).elim
  rw [v] at lo hi
  exact ⟨z,_,⟨k,t,rfl⟩,⟨WithBot.coe_le_coe.mp lo,WithBot.coe_lt_coe.mp hi⟩,eq⟩

theorem earlier {c e : X.C} (hc : Used X.audit i c) (he : Used X.audit i e) (lt : c < e) :
    Diff (X.trim.decode c) (X.trim.decode e) := by
  obtain ⟨z,j,_,u,rfl⟩ := origin X i hc
  obtain ⟨w,k,_,v,rfl⟩ := origin X i he
  have l : X.P.height z.val.1 j < X.P.height w.val.1 k := by
    by_contra! m
    exact lt.not_ge ((X.trim.alpha.mono _).monotoneOn v u m)
  rw [X.trim.cap_eq,X.top.top] at u v
  rw [X.top.top] at l
  rw [decode,decode]
  exact drop_lt X.ord _ (j := n-i.val) (x := (z.val.1,rise R (address R M.toHeadData z.val.1) j))
    (y := (w.val.1,rise R (address R M.toHeadData w.val.1) k)) u v l

variable (s : Old V)
def Member (c : X.C) := Mem (part V) (X.letters.code c) s

def Actual := ∀ z, Mem (part V) z s → ∃ c, Used X.audit i c ∧ X.letters.code c = z

theorem actual_of (all : Actual X i s) {c : X.C} (h : Member X s c) : Used X.audit i c := by
  obtain ⟨v,u,e⟩ := all _ h
  rwa [← X.letters.inj e]

theorem low : Low M.toHeadData (fun z => Member X s (letter X i z)) := by
  intro Y Δ r j a b
  have t : Def M.toHeadData Δ (fun y => ∃ w, X.letters.code (letter X i (r y,j y)) = w ∧ Mem (part V) w s) := by
    refine Safe.exOld M.toHeadData ?_
    intro Z Θ π m w e
    exact (X.letters.read _ (r := r ∘ π) (y := w) (m.term a)
      (Eval.number _ (a := j ∘ π) (m.term b)) e).and (Def.mem e (Term.const _ (.old s.property)))
  exact t.congr fun _ => by simp [Member]

variable (all : Actual X i s) (ne : ∃ z, Mem (part V) z s)
include all ne in
theorem prefix_min (k : Num V) : ∃ c, Member X s c ∧
    ∀ e, Member X s e → e < c → ∀ j < k, X.trim.decode e j = X.trim.decode c j := by
  obtain ⟨x,m⟩ := ne
  obtain ⟨c,h,rfl⟩ := all x m
  obtain ⟨z,j,_,_,rfl⟩ := origin X i h
  obtain ⟨v,a,l⟩ := initial R X.names (n-i.val) (p := fun z => Member X s (letter X i z))
    (low X i s) ⟨(z.val.1,j),m⟩ k
  refine ⟨letter X i v,a,fun e b lt => ?_⟩
  have u := actual_of X i s all b
  obtain ⟨w,r,_,_,rfl⟩ := origin X i u
  have f := earlier X i u (actual_of X i s all a) lt
  rw [decode,decode] at f ⊢
  exact l (w.val.1,r) b f

/-- 从第 k 位起全为补底，k 是内部数。 -/
def Short (k : Num V) (c : X.C) := ∀ j, k ≤ j → X.trim.decode c j = ⊥

theorem bottom_after {c : X.C} (hit : Used X.audit i c) {k : Num V}
    (bot : X.trim.decode c k = ⊥) : Short X k c := by
  intro j b
  obtain ⟨x,w,_,_,rfl⟩ := origin X i hit
  rw [decode] at bot ⊢
  unfold stream tapeAt R5WKeys.text at bot ⊢
  split at bot
  · exact (WithBot.coe_ne_bot bot).elim
  rename_i g
  exact if_neg fun a => g (((R5WBlocks.shift_strict R _).monotone b).trans_lt a)

def Minimum := ∃ c, Member X s c ∧ ∀ e, Member X s e → c ≤ e

/- 最小项失败时，任意长的公共前缀均可在一个非空下段上实现。
该下段每项在给定位置仍有实字形。 -/
include all ne in
theorem long_tail (fail : ¬ Minimum X s) (k : Num V) : ∃ c, Member X s c ∧
    ∀ e, Member X s e → e ≤ c → (∀ j ≤ k, X.trim.decode e j = X.trim.decode c j) ∧
      X.trim.decode e k ≠ ⊥ := by
  obtain ⟨c,m,q⟩ := prefix_min X i s all ne (R.S k)
  have agree (e) (u : Member X s e) (v : e ≤ c) (j) (l : j ≤ k) : X.trim.decode e j = X.trim.decode c j := by
    rcases v.eq_or_lt with rfl|v
    · rfl
    exact q e u v j ((R5WBlocks.lt_next R).mpr l)
  refine ⟨c,m,fun e u v => ⟨agree e u v,?_⟩⟩
  rw [agree e u v k le_rfl]
  intro bot
  apply fail
  refine ⟨c,m,fun t r => le_of_not_gt fun h => ?_⟩
  obtain ⟨j,_,l⟩ := earlier X i (actual_of X i s all r) (actual_of X i s all m) h
  rcases le_total j k with b|b
  · exact l.ne (agree t r h.le j b)
  rw [bottom_after X i (actual_of X i s all m) bot j b] at l
  exact (not_lt_of_ge bot_le l)

include all ne in
theorem least_of_coinitial {k : Num V}
    (co : ∀ c, Member X s c → ∃ e, Member X s e ∧ e ≤ c ∧ Short X k e) : Minimum X s := by
  by_contra f
  obtain ⟨c,m,q⟩ := long_tail X i s all ne f k
  obtain ⟨e,u,v,t⟩ := co c m
  exact (q e u v).2 (t k le_rfl)

/-- 同一右端的下段有统一内数长度界时，左支的每个旧集都有最小项。 -/
theorem bounded_endpoint {c : X.C} {k : Num V}
    (bound : ∀ d, Used X.audit i d → d ≤ c → Short X k d)
    (sub : ∀ z, Mem (part V) z s → ∃ e, Used X.audit i e ∧ e ≤ c ∧ X.letters.code e = z)
    (non : ∃ z, Mem (part V) z s) : Minimum X s := by
  refine least_of_coinitial X i s ?_ non (k := k) ?_
  · intro z h
    obtain ⟨e,u,_,r⟩ := sub z h
    exact ⟨e,u,r⟩
  intro d h
  obtain ⟨e,u,l,r⟩ := sub _ h
  obtain rfl := X.letters.inj r
  exact ⟨e,h,le_rfl,bound e u l⟩
end
end R5WLetterMin
