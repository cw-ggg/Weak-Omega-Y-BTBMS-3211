import R5ZCantorLiftFrontierReadings
import R5ZTipCompressY

/-! 由 R5ZFrontBTReturnNames 的反演法同时保留两侧偶头、原始调用及整批字典。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontYEntries
open BTBMS (Forest)
open R5ZTipStruct R5ZTipCompress
open R5Z.Cantor (Named)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Weak (Word)
abbrev YTip := Tip Word
abbrev Pack := Packet Word
abbrev TreeY := Tree Word
abbrev Log := List (Forest × Word)

def Has (t : YTip) (w : Pack) := t ∈ w.walk (fun a => [a]) (fun _ => [])
def On (t : YTip) (w : TreeY) := t ∈ w.walk (fun a => [a]) (fun _ => [])

def Covers (b : R5ZTipStruct.Codec Word) (m : ℕ) := ∀ k f ns y ws, b.expandTip m k f ns = some (y,ws) →
  ∀ t ∈ collect ws, t ∈ ns

variable {K : Type} [LinearOrder K] {ns : List YTip} {p : Pack} {k : K} {t : YTip}
  {key : YTip → K} {n m : ℕ}

theorem fetched (h : fetch key ns k = some t) : t ∈ ns := by
  induction ns with
  | nil => contradiction
  | cons a l ih =>
    rw [fetch,List.map_cons,List.lookup_cons] at h
    split at h
    · obtain rfl := Option.some.inj h;exact .head _
    exact List.mem_cons_of_mem _ (ih h)

theorem rebuilt {x : Named K Word} (h : rebuildAt (fetch key ns) n x = some p) :
    ∀ t, Has t p → t ∈ ns := by
  induction n generalizing x p with
  | zero => contradiction
  | succ n ih =>
    change rebuildStep _ (rebuildAt _ n) x = _ at h
    cases x with
    | tail v => cases h;simp [Has,Packet.walk]
    | node i x y =>
      simp only [rebuildStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨a,q,b,u,c,v,rfl⟩ := h
      intro t r
      rw [Has,walk_push,List.singleton_append,List.mem_cons,List.mem_append] at r
      rcases r with rfl|r|r
      · exact fetched q
      · exact ih u _ r
      exact ih v _ r

theorem covers (C : R5Z.Cantor.Codec Word) (F : Frame Word) (key : YTip → K) (n m : ℕ) :
    Covers (codec C F key n) m := by
  intro k f ns y ws h t u
  simp only [codec,expandTip,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨ts,_,w,e,rfl,rfl⟩ := h
  obtain ⟨p,r,s⟩ := collect_mem.mp u
  obtain ⟨l,d⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp e)
  obtain ⟨i,g,rfl⟩ := List.mem_iff_getElem.mp r
  have v := d i (by omega) g
  exact rebuilt v _ s

inductive Below : YTip → YTip → Prop where
  | self (t : YTip) : Below t t
  | price {u v : YTip} {j : ℕ} {c : List (ℕ × Pack)} {h : List TreeY} {a : ℕ × Pack} : a ∈ c → Has v a.2 → Below u v → Below u (.odd j c h)
  | high {u v : YTip} {j : ℕ} {c : List (ℕ × Pack)} {h : List TreeY} {a : TreeY} : a ∈ h → On v a → Below u v → Below u (.odd j c h)
  | weak {u v : YTip} {k : Grade} {x : Word} {w : List Pack} : v ∈ collect w → Below u v → Below u (.even k x w)

def Occurs (t : YTip) (ts : List TreeY) := ∃ a ∈ ts, ∃ v, On v a ∧ Below t v

def Source (a : R5ZTipStruct.Codec Forest) (b : R5ZTipStruct.Codec Word) (pass : Pass Forest Word) (m : ℕ) (log : Log)
    (k : Grade) (x : Word) (w : List Pack) :=
  ∃ u f y ws us ns, (u,f) ∈ log ∧ a.compressTip m k y ws = some (u,us) ∧
    b.expandTip m k f ns = some (x,w) ∧ pass.head u = some f ∧
    ∃ n sub, batch (stage a b pass m n).convertTip us = some (sub,ns) ∧ (sub ++ [(u,f)]) <:+: log

def Proven (a : R5ZTipStruct.Codec Forest) (b : R5ZTipStruct.Codec Word) (pass : Pass Forest Word) (m : ℕ) (log : Log) (v : YTip) :=
  ∀ k x w, Below (.even k x w) v → Source a b pass m log k x w

def Recorded {A B : Type} (f : A → Out Forest Word B) (D : B → YTip → Prop) (C : Log → YTip → Prop) :=
  ∀ x log y, f x = some (log,y) → ∀ v, D y v → C log v

variable {a : R5ZTipStruct.Codec Forest} {b : R5ZTipStruct.Codec Word} {pass : Pass Forest Word} {l r : Log}

theorem Proven.extend (h : Proven a b pass m l t) (i : l <:+: r) : Proven a b pass m r t := by
  intro k x w u
  obtain ⟨u,f,y,ws,us,ns,j,e,g,b,n,sub,t,p⟩ := h _ _ _ u
  exact ⟨_,_,_,_,_,_,i.subset j,e,g,b,n,sub,t,p.trans i⟩

theorem Recorded.batch_mem {A B : Type} {f : A → Out Forest Word B} {D : B → YTip → Prop}
    (h : Recorded f D (Proven a b pass m)) {xs : List A} {ys : List B} (e : batch f xs = some (l,ys))
    {y : B} (mem : y ∈ ys) (i : D y t) : Proven a b pass m l t := by
  induction xs generalizing l ys with
  | nil => rw [batch_nil] at e;cases e;contradiction
  | cons x xs ih =>
    obtain ⟨_,_,_,_,u,v,rfl,rfl⟩ := unbatch e
    rcases List.mem_cons.mp mem with rfl|a
    · exact (h _ _ _ u t i).extend List.infix_append_left
    exact (ih v a).extend List.infix_append_right

structure Kept (a : R5ZTipStruct.Codec Forest) (b : R5ZTipStruct.Codec Word) (pass : Pass Forest Word) (m : ℕ) (s : Stage Forest Word) : Prop where
  tip : Recorded s.convertTip Eq (Proven a b pass m)
  tree : Recorded s.cross (fun a v => On v a) (Proven a b pass m)
  packet : Recorded s.change (fun a v => Has v a) (Proven a b pass m)

theorem Kept.price {s : Stage Forest Word} (h : Kept a b pass m s) :
    Recorded s.price (fun a v => Has v a.2) (Proven a b pass m) := by
  intro x l y e t i
  obtain ⟨⟨l,p⟩,f,g⟩ := Option.map_eq_some_iff.mp e
  cases g;exact h.packet _ _ _ f _ i

theorem kept (a : R5ZTipStruct.Codec Forest) (f : Pass Forest Word) (d : Covers b m) (n : ℕ) :
    Kept a b f m (stage a b f m n) := by
  induction n with
  | zero => constructor <;> intro _ _ _ h <;> contradiction
  | succ n ih =>
    let s := stage a b f m n
    constructor
    · rintro x log y e _ rfl k z w i
      change tipStep a b f m s x = _ at e
      cases x with
      | dual => cases e;cases i
      | odd j c h =>
        obtain ⟨⟨l,C⟩,g,t⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨⟨r,Y⟩,u,q⟩ := Option.map_eq_some_iff.mp t
        obtain ⟨⟨v,H⟩,h₁,j₁⟩ := Option.map_eq_some_iff.mp u
        cases j₁;cases q
        cases i with
        | price a j t => exact ((ih.price.batch_mem g a j).extend List.infix_append_left) _ _ _ t
        | high a j t => exact ((ih.tree.batch_mem h₁ a j).extend List.infix_append_right) _ _ _ t
      | even k x w =>
        obtain ⟨⟨u,as⟩,c,t⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨⟨l,ns⟩,g,t⟩ := Option.bind_eq_some_iff.mp t
        obtain ⟨⟨r,Y⟩,h₁,j⟩ := Option.map_eq_some_iff.mp t
        obtain ⟨v,call,t⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨⟨D,W⟩,a₁,b₁⟩ := Option.map_eq_some_iff.mp t
        cases b₁;cases j
        cases i with
        | self => exact ⟨u,v,_,_,as,ns,List.mem_append.mpr (.inr List.mem_cons_self),c,a₁,call,n,l,g,⟨[],[],by simp⟩⟩
        | weak j t => exact ((ih.tip.batch_mem g (d _ _ _ _ _ a₁ _ j) rfl).extend List.infix_append_left) _ _ _ t
    · rintro ⟨x,w⟩ log y e t i
      change crossStep s (.mk x w) = _ at e
      obtain ⟨⟨l,z⟩,g,u⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨r,Y⟩,h,j⟩ := Option.map_eq_some_iff.mp u
      obtain ⟨⟨u,q⟩,h',j'⟩ := Option.map_eq_some_iff.mp h
      cases j';cases j
      rw [On,Tree.walk,List.singleton_append,List.mem_cons] at i
      rcases i with rfl|i
      · exact (ih.tip _ _ _ g _ rfl).extend List.infix_append_left
      exact (ih.packet _ _ _ h' _ i).extend List.infix_append_right
    · rintro ⟨xs,v⟩ log y e t i
      change changeStep f s (.mk xs v) = _ at e
      obtain ⟨⟨l,ts⟩,g,u⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨r,Y⟩,h,j⟩ := Option.map_eq_some_iff.mp u
      obtain ⟨w,_,j'⟩ := Option.map_eq_some_iff.mp h
      cases j';cases j
      rw [Has,Packet.walk,List.append_nil,←List.flatMap_def] at i
      obtain ⟨_,a,k⟩ := List.mem_flatMap.mp i
      exact (ih.tree.batch_mem g a k).extend List.infix_append_left

open R5ZTipDepth (Machine limit inner)
open Frontier (Trees callback Trace)
open R5ZFrontYReturn (Requested)
variable {x : Forest} {P : Machine Forest Word} {xs : Trees Forest} {ts : Trees Word}
    {k : Grade} {z H : Word} {w : List Pack}

abbrev level (P : Machine Forest Word) (x : Forest) := fresh (P.src.headLeaves x)

def Logged (P : Machine Forest Word) (x : Forest) (xs : Trees Forest) (ts : Trees Word) (log : Log) :=
  resolveTrees P.src P.dst (callback bRun yRun P) x (P.fuel x xs) xs = some (log,ts)

theorem Logged.source (g : Logged P x xs ts l) (h : Covers P.dst (level P x))
    (o : Occurs (.even k z w) ts) : Source P.src P.dst (callback bRun yRun P) (level P x) l k z w := by
  obtain ⟨_,i,_,u,b⟩ := o
  exact (kept P.src (callback bRun yRun P) h (P.fuel x xs)).tree.batch_mem g i u _ _ _ b

theorem Logged.calls (g : Logged P x xs ts l) (a : P.read x = some xs) :
    l.map Prod.fst = inner P x ∧ ∀ p ∈ l, limit bRun yRun P p.1 = some p.2 := by
  have e := R5ZTipDepth.trace P.src P.dst (bRun.site.c.changeSmall yRun.site.c) (limit bRun yRun P)
    (limit bRun yRun P) (level P x) (P.fuel x xs) xs
  obtain ⟨b,c⟩ := e.log _ _ g
  exact ⟨by simp only [inner,a,b],c⟩

theorem expansion (t : Trace bRun yRun P x H xs ts) (h : Covers P.dst (level P x))
    (o : Occurs (.even k z w) ts) : ∃ f ns, Requested P x f ∧
      P.dst.expandTip (level P x) k f ns = some (z,w) := by
  obtain ⟨l,g⟩ := t.move
  have a : Logged P x xs ts l := g
  obtain ⟨u,f,_,_,_,ns,j,_,e,_⟩ := a.source h o
  obtain ⟨y,r⟩ := a.calls t.read
  exact ⟨f,ns,⟨u,by rw [←y];exact List.mem_map.mpr ⟨_,j,rfl⟩,r _ j⟩,e⟩
end R5ZFrontYEntries
