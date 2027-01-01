import R5ZFrontBTReturnSwitch
import R5ZCantorLiftFrontierCalls

/-! 只取本次成功记录里的原下标配对。穷尽与有首个未配头两情形统一处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.BT R5ZFan R5ZSupportBT
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Frontier (Paired Trace First Earlier Trees callback segments getCut)
open R5ZTipDepth (Machine inner limit)
open R5ZTipStruct (resolveTrees fresh)
open R5ZTipDescent (Entry)
open R5ZHeadWF (yFace bFace wellB)
open R5ZFrontBound (Cut J)
open Weak (Word)
variable {U : Word → Prop} {V : Forest → Prop} {x a : Word} {f H X Y : Forest}
  {P : Machine Word Forest} {Q : Machine Forest Word} {l : Trees Word} {r : Trees Forest}
  {log : List (Word × Forest)} {k : Option Forest}

def Prior (V : Forest → Prop) (f : Forest) := bFace.Fin f ∧
  ∀ k, First (bRun.Level bFace 0) V k → f < k

theorem prior_of_cut (d : Cut bRun bFace V k) (i : J bFace k f) : Prior V f := by
  refine ⟨i.1,?_⟩
  intro c b
  cases k with
  | none => exact (b.fresh (d c b.live)).elim
  | some t =>
    change First _ _ t at d
    exact (i.2 t rfl).trans_le (le_of_not_gt (fun h => b.fresh (d.earlier _ b.live h)))

theorem Prior.lt (i : Prior V f) (e : Earlier bRun bFace V H) : f < H := e f i.1 i.2

theorem request (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (m : a ∈ inner P x) (v : limit yRun bRun P a = some f) :
    Prior V f ∧ limit bRun yRun Q f = some a := by
  obtain ⟨k,d⟩ := getCut bRun V wellB
  have c : Cut yRun yFace U (some x) := h
  have j : J yFace (some x) a := ⟨(i a m).1,fun t mt => (Option.some.inj mt : x = t) ▸ (i a m).2⟩
  have u := (segments p c d).2.1
  obtain ⟨z,w,b,_⟩ := u.seg.out a j
  obtain rfl := Option.some.inj (w.symm.trans v)
  exact ⟨prior_of_cut d b,u.ret _ j _ w⟩

def Logged (P : Machine Word Forest) (x : Word) (l : Trees Word) (r : Trees Forest)
    (log : List (Word × Forest)) :=
  resolveTrees P.src P.dst (callback yRun bRun P) x (P.fuel x l) l = some (log,r)

theorem log_pair (p : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (i : Entry yFace P x)
    (u : P.read x = some l) (g : Logged P x l r log) (m : (a,f) ∈ log) :
    Prior V f ∧ limit yRun bRun P a = some f ∧ limit bRun yRun Q f = some a := by
  have e := R5ZTipDepth.trace P.src P.dst (yRun.site.c.changeSmall bRun.site.c) (limit yRun bRun P)
    (limit yRun bRun P) (fresh (P.src.headLeaves x)) (P.fuel x l) l
  obtain ⟨b,w⟩ := e.log _ _ g
  have j : a ∈ inner P x := by
    simp only [inner,u,←b];exact List.mem_map.mpr ⟨(a,f),m,rfl⟩
  have v := request p h i j (w _ m)
  exact ⟨v.1,w _ m,v.2⟩

def Proper (X Y : Forest) := Before X Y ∧ (gword X).length < (gword Y).length

theorem Before.split (h : Before X Y) : X = Y ∨ Proper X Y := by
  rcases (List.IsPrefix.length_le h).eq_or_lt with j|j
  · exact .inl (gword_injective (List.IsPrefix.eq_of_length h j))
  exact .inr ⟨h,j⟩

theorem Proper.lt (h : Proper X Y) : X < Y := h.1.le.lt_of_ne (by
  rintro rfl;exact (lt_irrefl _ h.2))
end R5ZFrontBTReturn
