import R5ZFrontBookRun

/-! 原号界上的实际换树。内头的实性只从本次 Entry 与段配对取。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZFrontBook
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J)
open R5ZTipOrder (Book All Valid)
open R5ZTipStruct (Tip Tree stage fresh forest)
open R5ZTipDepth (Machine limit inner)
open R5ZTipDescent (Entry)
open R5ZTipRoom (pass)
open R5ZTipExtend (Frames Below)
open R5ZFrontTipRoom (Parent code Bounds Fits Keys)
open Frontier (Trace Moved Trees)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {a : Tip X → ℕ} {b : Tip Z → ℕ}
  {R : LiftRun X} {S : LiftRun Z} {P : Machine X Z} {F : Face X} {D : Face Z}
  {h : Option X} {k : Option Z} {c : X} {y : Z} {l : Trees X} {r : Trees Z}
  {I : Stock A} {K : Stock B}

structure Setup (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (R : LiftRun X) (S : LiftRun Z) (P : Machine X Z) : Prop where
  left : R.site.c = A.C
  right : S.site.c = B.C
  src : P.src = code A a
  dst : P.dst = code B b

noncomputable def ledger (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (R : LiftRun X) (S : LiftRun Z) (P : Machine X Z) (c : X) (l : Trees X) :=
  l.flatMap (notes A B a b (limit R S P) (fresh (A.code.headLeaves c)) (P.fuel c l)).tree

def Checked (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (R : LiftRun X) (S : LiftRun Z) (P : Machine X Z) (c : X) (l : Trees X) :=
  All (Test A a b) (ledger A B a b R S P c l)

/-- 固定实际森林、起点、结构预算、逐次日志。书的大小和键都可另外选择。 -/
structure Evidence (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (R : LiftRun X) (S : LiftRun Z) (P : Machine X Z) (c : X) (l : Trees X) (r : Trees Z) : Prop where
  setup : Setup A B a b R S P
  good : All (Good A B) (ledger A B a b R S P c l)
  grades : a = Tip.k → ∀ e ∈ ledger A B a b R S P c l, (e.2.1.map Tip.k).Pairwise (· < ·)
  dst : All (Valid B.side).tree r
  move : ∃ log, log.map Prod.fst = inner P c ∧
    forest P.src P.dst (Frontier.callback R S P) (fresh (P.src.headLeaves c)) (P.fuel c l) l = some (log,r) ∧
    ∀ (I : Stock A) (K : Stock B), Ready I K a b (ledger A B a b R S P c l) →
      All (View A B (limit R S P) (fresh (A.code.headLeaves c)) I K).tree l ∧
      forest I.book.code K.book.code (pass A B (limit R S P)) (fresh (A.code.headLeaves c))
        (P.fuel c l) l = some (log,r)

theorem extract (s : Setup A B a b R S P) (d : Frames B D) (parent : Parent F h c)
    (seg : Segment F D (J F h) (J D k) (limit R S P)) (enter : Entry F P c)
    (tr : Trace R S P c y l r) (read : Reads A c l) : Evidence A B a b R S P c l r := by
  obtain ⟨log,mv⟩ := tr.move
  have rawMove := mv
  rw [R5ZTipStruct.resolveTrees,Frontier.callback,s.src,s.dst,s.left,s.right] at mv
  let m := fresh (A.code.headLeaves c)
  let n := P.fuel c l
  let f := limit R S P
  have run : forest (code A a) (code B b) (pass A B f) m n l = some (log,r) := mv
  have spec := (R5ZTipDepth.trace (code A a) (code B b) (A.C.changeSmall B.C) f f m n l).log _ _ run
  have calls : log.map Prod.fst = inner P c := by rw [inner,tr.read,s.src];exact spec.1
  have ok : ∀ e ∈ log, B.side.valid e.2 := by
    intro e i
    obtain ⟨v,g⟩ := enter e.1 (by rw [← calls];exact List.mem_map_of_mem i)
    exact d.valid _ (seg.result (parent.prior v g) (spec.2 _ i)).1.1.1
  obtain ⟨good,v,j⟩ := many (record A B a b f m n).tree (localize read) run ok
  exact ⟨s,fun _ i => (good _ i).1,fun h _ i => (good _ i).2 h,v,log,calls,rawMove,j⟩

theorem frames (I : Stock A) (f : Frames A F) : Frames I.book F :=
  ⟨f.model,f.codec,f.support,f.valid,f.native,f.live,f.back,f.run⟩

theorem Evidence.moved (e : Evidence A B a b R S P c l r)
    (left : Frames A F) (right : Frames B D) (v : Parent F h c)
    (seg : Segment F D (J F h) (J D k) (limit R S P))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P)) (enter : Entry F P c)
    (has : All (Stock.Has I K) (ledger A B a b R S P c l))
    (test : Checked A B a b R S P c l) :
    Moved I.book K.book (Below (J F h) (limit R S P)) (pass A B (limit R S P)) l r := by
  obtain ⟨log,calls,_,j⟩ := e.move
  obtain ⟨all,run⟩ := j I K (fun _ i => ⟨has _ i,test _ i⟩)
  let m := fresh (A.code.headLeaves c)
  let f := limit R S P
  have scan := ((R5ZTipDepth.trace I.book.code K.book.code (A.C.changeSmall B.C)
    f f m (P.fuel c l) l).log _ _ run).1
  refine ⟨_,m,P.fuel c l,log,R5ZFrontTipRoom.order_local (frames I left) (frames K right) v
    le_rfl seg nat (bounds I.book K.book f m) (fun _ _ _ t => t),?_,run⟩
  apply R5ZFrontTipRoom.trees (A:=I.book) (B:=K.book) all run
  rw [← scan,calls]
  exact enter

/-- 任意扩池上重新计秩自动满足原两张表的检查；不涉及表外的原机键。 -/
theorem ranked (I : Stock A) (K : Stock B) {e : Row X × Row Z}
    (h : Stock.Has I K e) : Test A I.book.cost K.book.cost e :=
  ⟨fun _ u _ v => R5ZFrontTipRoom.cost I.book _ (h.1.1 u) _ (h.1.1 v),
   fun _ u _ v => (R5ZFrontTipRoom.cost K.book).separate _ (h.2.1 u) _ (h.2.1 v)⟩

theorem onStock {e : Row X × Row Z} (h : Stock.Has I K e)
    (ka : Keys I.book a) (kb : R5ZTipCompress.Separate b K.pool) : Test A a b e :=
  ⟨fun _ i _ j => ka _ (h.1.1 i) _ (h.1.1 j),fun _ i _ j => kb _ (h.2.1 i) _ (h.2.1 j)⟩

/-- 深度相符，且原键通过全池检验时，可直接接上旧接口。 -/
theorem Evidence.fits (e : Evidence A B a b R S P c l r)
    (has : All (Stock.Has I K) (ledger A B a b R S P c l))
    (di : I.fuel = A.fuel) (dk : K.fuel = B.fuel)
    (ka : Keys I.book a) (kb : R5ZTipCompress.Separate b K.pool) :
    Fits I.book K.book R S P c l := by
  obtain ⟨log,_,_,j⟩ := e.move
  have p : P.src = code I.book a :=
    e.setup.src.trans (congrArg (R5ZTipCompress.codec A.C A.side.F a) di.symm)
  have q : P.dst = code K.book b :=
    e.setup.dst.trans (congrArg (R5ZTipCompress.codec B.C B.side.F b) dk.symm)
  exact ⟨e.setup.left,e.setup.right,⟨a,b,p,q,ka,kb⟩,_,
    (j I K (fun _ i => ⟨has _ i,onStock (has _ i) ka kb⟩)).1,
    bounds I.book K.book (limit R S P) _⟩
end R5ZFrontBook
