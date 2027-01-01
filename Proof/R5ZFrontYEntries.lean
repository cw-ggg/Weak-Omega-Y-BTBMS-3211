import R5ZFrontYEntriesPrivate

/-! Plug physical plans into (11.8) and OutY. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZFrontYEntries
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace wellY)
open R5ZFrontYReturn
open R5ZTipDepth (Machine limit)
open R5ZFrontBound (Cut J)
open Frontier (Trace Trees First Paired Reading Sight Candidate)
open Weak (Word)
open BTBMS (Forest)
variable {H f : Word} {s : Expr} {x : Forest} {Q : Machine Forest Word} {P : Machine Word Forest}
  {U : Word → Prop} {V : Forest → Prop} {xs : Trees Forest} {ts : Trees Word}

theorem qualified (p : Paired yRun bRun yFace bFace P Q U V)
    (j : First (bRun.Level bFace 0) V x) (e : R5ZTipDescent.Entry bFace Q x)
    {u : Forest} (i : u ∈ R5ZTipDepth.inner Q x) (a : limit bRun yRun Q u = some f) :
    yFace.Fin f ∧ limit yRun bRun P f = some u := by
  obtain ⟨h,c⟩ := Frontier.getCut yRun U wellY
  have d : Cut bRun bFace V (some x) := j
  have v : J bFace (some x) u := ⟨(e u i).1,fun t b => (Option.some.inj b : x = t) ▸ (e u i).2⟩
  have b := (Frontier.segments p c d).2.2.1
  obtain ⟨z,i',k,_⟩ := b.seg.out u v
  obtain rfl := Option.some.inj (i'.symm.trans a)
  exact ⟨k.1,b.ret u v _ a⟩

/-- One provenance witness for the entire retained body. The whole dictionary
    runs before the callback, contiguously in the original log. -/
def Origin (Q : Machine Forest Word) (P : Machine Word Forest) (x : Forest)
    (ts : Trees Word) (log : Log) (f : Word) :=
  ∃ u ∈ R5ZTipDepth.inner Q x, limit bRun yRun Q u = some f ∧ limit yRun bRun P f = some u ∧
  ∃ k b w y ws us ns n sub, Occurs (.even k b w) ts ∧
    Q.src.compressTip (level Q x) k y ws = some (u,us) ∧
    R5ZTipStruct.batch (R5ZTipStruct.stage Q.src Q.dst (Frontier.callback bRun yRun Q)
      (level Q x) n).convertTip us = some (sub,ns) ∧
    Q.dst.expandTip (level Q x) k f ns = some (b,w) ∧ (sub ++ [(u,f)]) <:+: log

theorem Origin.request {l : Log} (a : Origin Q P x ts l f) : Requested Q x f := by
  obtain ⟨u,v,h,_⟩ := a;exact ⟨u,v,h⟩

theorem origins {l : Log} (p : Paired yRun bRun yFace bFace P Q U V)
    (j : First (bRun.Level bFace 0) V x) (e : R5ZTipDescent.Entry bFace Q x)
    (u : Q.read x = some xs) (t : Logged Q x xs ts l) (h : Covers Q.dst (level Q x)) :
    Images Q.dst (level Q x) ts (Origin Q P x ts l) := by
  intro g b w o
  obtain ⟨v,f,y,ws,us,ns,i,c,a,d,n,sub,q,k⟩ := t.source h o
  obtain ⟨eq,call⟩ := t.calls u
  have mem : v ∈ R5ZTipDepth.inner Q x := by rw [←eq];exact List.mem_map.mpr ⟨_,i,rfl⟩
  have r : limit bRun yRun Q v = some f := call _ i
  obtain ⟨f0,inv⟩ := qualified p j e mem r
  exact ⟨f,ns,⟨v,mem,r,inv,g,b,w,y,ws,us,ns,n,sub,o,c,q,a,k⟩,f0,a⟩

theorem images (p : Paired yRun bRun yFace bFace P Q U V)
    (j : First (bRun.Level bFace 0) V x) (e : R5ZTipDescent.Entry bFace Q x)
    (t : Trace bRun yRun Q x H xs ts) (h : Covers Q.dst (level Q x)) :
    Images Q.dst (level Q x) ts (Requested Q x) := by
  intro g b w o
  obtain ⟨_,v⟩ := t.move
  obtain ⟨f,ns,r,a⟩ := origins p j e t.read v h _ _ _ o
  exact ⟨f,ns,r.request,a⟩

/-- The finite books supplied for forest comparisons already give dictionary coverage. -/
theorem covered (r : Reading bRun yRun bFace yFace B Y Q x H xs ts) (m : ℕ) : Covers Q.dst m := by
  obtain ⟨_,A,_,_,_,_,_,_,⟨_,k,_,e,_⟩,_⟩ := r.fit
  rw [e];exact covers A.C A.side.F k _ _

theorem traced (p : Paired yRun bRun yFace bFace P Q U V)
    (j : First (bRun.Level bFace 0) V x) (e : R5ZTipDescent.Entry bFace Q x)
    (r : Reading bRun yRun bFace yFace B Y Q x H xs ts) (w : Written s H)
    (l : Plan s ts Q.dst (level Q x) 3) :
    ∃ log, Logged Q x xs ts log ∧ Entries s (Origin Q P x ts log) := by
  obtain ⟨log,t⟩ := r.trace.move
  exact ⟨log,t,l.entries w (origins p j e r.trace.read t (covered r _))⟩

theorem entries (o : Sight P Q U V) (j : First (bRun.Level bFace 0) V x)
    (r : Reading bRun yRun bFace yFace B Y Q x H xs ts) (w : Written s H)
    (l : Plan s ts Q.dst (level Q x) 3) : Entries s (Requested Q x) :=
  l.entries w (images o.pair j (o.right _ (.inr j)) r.trace (covered r _))

theorem out (o : Sight P Q U V) (j : First (bRun.Level bFace 0) V x)
    (r : Reading bRun yRun bFace yFace B Y Q x H xs ts) (w : Written s H)
    (l : Plan s ts Q.dst (level Q x) 3) (a : Retreat s) : Frontier.OutY Q x H :=
  ⟨s,w,entries o j r w l,a⟩

theorem backward (o : Sight P Q U V) (j : First (bRun.Level bFace 0) V x)
    (r : Reading bRun yRun bFace yFace B Y Q x H xs ts) (w : Written s H)
    (l : Plan s ts Q.dst (level Q x) 3) (a : Retreat s) : Candidate bRun yRun bFace yFace Q V x H :=
  o.backward j r (out o j r w l a)
end R5ZFrontYEntries
