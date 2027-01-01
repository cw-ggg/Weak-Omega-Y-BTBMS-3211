import R5ZFrontBTReturnCalls
import R5ZTipCompressBT

/-! 每个实际写出的偶头均来自一次带原下标的调用。重建弱片时只能使用本批实头。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontBTReturn
open BTBMS (Forest)
open R5ZTipStruct R5ZTipCompress
open R5Z.Cantor (Named)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Weak (Word)
abbrev BTip := Tip Forest
abbrev Pack := Packet Forest
abbrev TreeB := Tree Forest
abbrev Log := List (Word × Forest)

def Has (t : BTip) (w : Pack) := t ∈ w.walk (fun a => [a]) (fun _ => [])
def On (t : BTip) (w : TreeB) := t ∈ w.walk (fun a => [a]) (fun _ => [])

def Covers (b : R5ZTipStruct.Codec Forest) (m : ℕ) := ∀ k f ns y ws, b.expandTip m k f ns = some (y,ws) →
  ∀ t ∈ collect ws, t ∈ ns

variable {K : Type} [LinearOrder K] {ns : List BTip} {p : Pack} {k : K} {t : BTip}
  {key : BTip → K} {n m : ℕ}

theorem fetched (h : fetch key ns k = some t) : t ∈ ns := by
  induction ns with
  | nil => contradiction
  | cons a l ih =>
    rw [fetch,List.map_cons,List.lookup_cons] at h
    split at h
    · obtain rfl := Option.some.inj h;exact .head _
    exact List.mem_cons_of_mem _ (ih h)

theorem rebuilt {x : Named K Forest} (h : rebuildAt (fetch key ns) n x = some p) :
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

theorem covers (key : BTip → K) (n m : ℕ) :
    Covers (codec R5Z.Cantor.Codec.forests R5ZTipCompress.BT.frame key n) m := by
  intro k f ns y ws h t u
  simp only [codec,expandTip,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨ts,_,w,e,rfl,rfl⟩ := h
  obtain ⟨p,r,s⟩ := collect_mem.mp u
  obtain ⟨l,d⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp e)
  obtain ⟨i,g,rfl⟩ := List.mem_iff_getElem.mp r
  have v := d i (by omega) g
  exact rebuilt v _ s

inductive Below : BTip → BTip → Prop where
  | self (t : BTip) : Below t t
  | price {u v : BTip} {j : ℕ} {c : List (ℕ × Pack)} {h : List TreeB} {a : ℕ × Pack} : a ∈ c → Has v a.2 → Below u v → Below u (.odd j c h)
  | high {u v : BTip} {j : ℕ} {c : List (ℕ × Pack)} {h : List TreeB} {a : TreeB} : a ∈ h → On v a → Below u v → Below u (.odd j c h)
  | weak {u v : BTip} {k : Grade} {x : Forest} {w : List Pack} : v ∈ collect w → Below u v → Below u (.even k x w)

def Occurs (t : BTip) (ts : List TreeB) := ∃ a ∈ ts, ∃ v, On v a ∧ Below t v

def Used (log : Log) (f : Forest) := ∃ a, (a,f) ∈ log

def Proven (b : R5ZTipStruct.Codec Forest) (m : ℕ) (log : Log) (v : BTip) :=
  ∀ k x w, Below (.even k x w) v → ∃ f ns, Used log f ∧ b.expandTip m k f ns = some (x,w)

def Recorded {A B : Type} (f : A → Out Word Forest B) (D : B → BTip → Prop) (C : Log → BTip → Prop) :=
  ∀ x log y, f x = some (log,y) → ∀ v, D y v → C log v

variable {b : R5ZTipStruct.Codec Forest} {l r : Log}

theorem Proven.extend (h : Proven b m l t) (i : l ⊆ r) : Proven b m r t := by
  intro k x w u
  obtain ⟨f,ns,⟨a,j⟩,e⟩ := h _ _ _ u
  exact ⟨_,_,⟨a,i j⟩,e⟩

theorem Recorded.batch_mem {A B : Type} {f : A → Out Word Forest B} {D : B → BTip → Prop}
    (h : Recorded f D (Proven b m)) {xs : List A} {ys : List B} (e : batch f xs = some (l,ys))
    {y : B} (a : y ∈ ys) (i : D y t) : Proven b m l t := by
  induction xs generalizing l ys with
  | nil => rw [batch_nil] at e;cases e;contradiction
  | cons x xs ih =>
    obtain ⟨_,_,_,_,u,v,rfl,rfl⟩ := unbatch e
    rcases List.mem_cons.mp a with rfl|a
    · exact (h _ _ _ u t i).extend (List.subset_append_left _ _)
    exact (ih v a).extend (List.subset_append_right _ _)

structure Kept (b : R5ZTipStruct.Codec Forest) (m : ℕ) (s : Stage Word Forest) : Prop where
  tip : Recorded s.convertTip Eq (Proven b m)
  tree : Recorded s.cross (fun a v => On v a) (Proven b m)
  packet : Recorded s.change (fun a v => Has v a) (Proven b m)

theorem Kept.price {s : Stage Word Forest} (h : Kept b m s) :
    Recorded s.price (fun a v => Has v a.2) (Proven b m) := by
  intro x l y e t i
  obtain ⟨⟨l,p⟩,f,g⟩ := Option.map_eq_some_iff.mp e
  cases g;exact h.packet _ _ _ f _ i

theorem kept (a : R5ZTipStruct.Codec Word) (f : Pass Word Forest) (d : Covers b m) (n : ℕ) :
    Kept b m (stage a b f m n) := by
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
        | price a j t => exact ((ih.price.batch_mem g a j).extend (List.subset_append_left _ _)) _ _ _ t
        | high a j t => exact ((ih.tree.batch_mem h₁ a j).extend (List.subset_append_right _ _)) _ _ _ t
      | even k x w =>
        obtain ⟨⟨u,as⟩,_,t⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨⟨l,ns⟩,g,t⟩ := Option.bind_eq_some_iff.mp t
        obtain ⟨⟨r,Y⟩,h₁,j⟩ := Option.map_eq_some_iff.mp t
        obtain ⟨v,_,t⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨⟨D,W⟩,a₁,b₁⟩ := Option.map_eq_some_iff.mp t
        cases b₁;cases j
        cases i with
        | self => exact ⟨v,ns,⟨u,List.mem_append.mpr (.inr List.mem_cons_self)⟩,a₁⟩
        | weak j t => exact ((ih.tip.batch_mem g (d _ _ _ _ _ a₁ _ j) rfl).extend (List.subset_append_left _ _)) _ _ _ t
    · rintro ⟨x,w⟩ log y e t i
      change crossStep s (.mk x w) = _ at e
      obtain ⟨⟨l,z⟩,g,u⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨r,Y⟩,h,j⟩ := Option.map_eq_some_iff.mp u
      obtain ⟨⟨u,q⟩,h',j'⟩ := Option.map_eq_some_iff.mp h
      cases j';cases j
      rw [On,Tree.walk,List.singleton_append,List.mem_cons] at i
      rcases i with rfl|i
      · exact (ih.tip _ _ _ g _ rfl).extend (List.subset_append_left _ _)
      exact (ih.packet _ _ _ h' _ i).extend (List.subset_append_right _ _)
    · rintro ⟨xs,v⟩ log y e t i
      change changeStep f s (.mk xs v) = _ at e
      obtain ⟨⟨l,ts⟩,g,u⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨r,Y⟩,h,j⟩ := Option.map_eq_some_iff.mp u
      obtain ⟨w,_,j'⟩ := Option.map_eq_some_iff.mp h
      cases j';cases j
      rw [Has,Packet.walk,List.append_nil,←List.flatMap_def] at i
      obtain ⟨_,a,k⟩ := List.mem_flatMap.mp i
      exact (ih.tree.batch_mem g a k).extend (List.subset_append_left _ _)

open R5ZTipDepth (Machine)
open Frontier (Trees callback)
variable {x : Word} {P : Machine Word Forest} {xs : Trees Word} {ts : Trees Forest}
    {k : Grade} {z : Forest} {w : List Pack}

theorem Logged.expansion (g : Logged P x xs ts l) (h : Covers P.dst (fresh (P.src.headLeaves x)))
    (o : Occurs (.even k z w) ts) : ∃ f ns, Used l f ∧
      P.dst.expandTip (fresh (P.src.headLeaves x)) k f ns = some (z,w) := by
  obtain ⟨_,i,_,a,b⟩ := o
  exact (kept P.src (callback yRun bRun P) h (P.fuel x xs)).tree.batch_mem g i a _ _ _ b

end R5ZFrontBTReturn
