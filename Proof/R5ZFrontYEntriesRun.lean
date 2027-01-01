import R5ZFrontYEntriesPlace

/-! Both finite runs and limit-machine traces. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontYEntries.Write
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipStruct (resolveTrees fresh Pass)
open R5ZHeadWF (yFace bFace)
open R5ZFrontYReturn
open R5ZTipDepth (Machine)
open Frontier (Trace Trees First Paired Reading Sight Candidate)
open Weak (Word)
open BTBMS (Forest)
variable {H : Word} {s : Expr} {x : Forest} {Q : Machine Forest Word} {P : Machine Word Forest}
  {U : Word → Prop} {V : Forest → Prop} {xs : Trees Forest} {ts : Trees Word}
  {K : Type} [LinearOrder K] {key : YTip → K} {fuel n : ℕ}

def Used (l : Log) (f : Word) := ∃ u, (u,f) ∈ l

theorem finite {A : R5ZTipStruct.Codec Forest} {p : Pass Forest Word} {l : Log} {b : ℕ}
    (g : resolveTrees A (dst key fuel) p x b xs = some (l,ts))
    (q : ∀ f, Used l f → yFace.Fin f) (w : Written s H) (a : write n ts = some H) :
    Entries s (Used l) := by
  have i : Images (dst key fuel) (fresh (A.headLeaves x)) ts (Used l) := by
    intro k z u o
    obtain ⟨_,j,_,h,d⟩ := o
    have e := kept A p (covers Codec.words R5ZTipCompress.YSide.frame key fuel (fresh (A.headLeaves x))) b
    obtain ⟨y,f,_,_,_,ns,m,_,v,_⟩ := e.tree.batch_mem g j h _ _ _ d
    exact ⟨f,ns,⟨y,m⟩,q _ ⟨y,m⟩,v⟩
  exact (plan w i a).entries w i

theorem traced (p : Paired yRun bRun yFace bFace P Q U V)
    (j : First (bRun.Level bFace 0) V x) (e : R5ZTipDescent.Entry bFace Q x)
    (t : Trace bRun yRun Q x H xs ts) (w : Written s H)
    (c : Q.dst = dst key fuel) (a : write n ts = some H) :
    ∃ log, Logged Q x xs ts log ∧ Entries s (Origin Q P x ts log) := by
  have h : Covers Q.dst (level Q x) := by rw [c];exact covers _ _ _ _ _
  obtain ⟨log,g⟩ := t.move
  have i := origins p j e t.read g h
  rw [c] at i
  exact ⟨log,g,(plan w i a).entries w i⟩

theorem entries (p : Paired yRun bRun yFace bFace P Q U V)
    (j : First (bRun.Level bFace 0) V x) (e : R5ZTipDescent.Entry bFace Q x)
    (t : Trace bRun yRun Q x H xs ts) (w : Written s H)
    (c : Q.dst = dst key fuel) (a : write n ts = some H) : Entries s (Requested Q x) := by
  obtain ⟨_,_,k⟩ := traced p j e t w c a
  exact k.map (fun _ q => q.request)

theorem backward (o : Sight P Q U V) (j : First (bRun.Level bFace 0) V x)
    (r : Reading bRun yRun bFace yFace B Y Q x H xs ts) (w : Written s H)
    (c : Q.dst = dst key fuel) (a : Q.write ts = write n ts) (b : Retreat s) :
    Candidate bRun yRun bFace yFace Q V x H :=
  o.backward j r ⟨s,w,entries o.pair j (o.right _ (.inr j)) r.trace w c (a.symm.trans r.trace.write),b⟩
end R5ZFrontYEntries.Write
