import R5ZFrontLevelNative
import R5ZTipRoom

/-! 原号初段内的偶头。保留本次父头的实际旧号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFrontTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J)
open R5ZTipStruct (Tip Packet Grade Pass fresh batch stage)
open R5ZTipOrder (Book EntryAt)
open R5ZTipExtend (Frames Room Below relabel)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {F : Face X} {D : Face Z} {h : Option X} {k : Option Z}
  {f : X → Option Z} {g : Z → Option X} {m n : ℕ} {c x u : X} {y z : Z}
  {as : List (Tip X)} {bs : List (Tip Z)}

/-- 早先已配的父头或本次界本身。耗尽侧只需有限性。 -/
def Parent (F : Face X) (h : Option X) (c : X) := F.Fin c ∧ ∀ t ∈ h, c ≤ t

omit [SizeOf X] in
theorem Parent.prior (v : Parent F h c) (r : F.Fin u) (lt : u < c) : J F h u :=
  ⟨r,fun _ j => lt.trans_le (v.2 _ j)⟩

/-- 整个严格段不必对换名封闭。只固定父头所用的那些号就足够。 -/
theorem fixed (a : Frames A F) (v : Parent F h c) (r : F.Fin u) (lt : u < c)
    {π : ℕ → ℕ} (mono : StrictMono π) (old : ∀ i ∈ A.code.headLeaves c, π i = i)
    {u' : X} (e : F.rename (relabel F.c π) u = some u') : u' < c ∧ J F h u' := by
  have p : F.rename (relabel F.c π) c = some c := by
    apply a.model.law.identity _ v.1.1
    intro t j
    obtain ⟨i,rfl⟩ := v.1.2 _ j
    rw [R5ZTipExtend.tag a.model.ready.toCorrect,
      old _ (((R5ZTipTails.head_width a.model v.1 a.leaves).2.1 i).mpr j)]
  have l := a.model.law.strict _ _ r.1 v.1.1 lt _ (R5ZTipExtend.on_tags a.model.ready.toCorrect
    (List.forall_mem_append.mpr ⟨r.2,v.1.2⟩) mono) _ _ e p
  exact ⟨l,v.prior (R5ZTipExtend.fin_rename a.model r mono e) l⟩

theorem room (a : Frames A F) (v : Parent F h c) (width : fresh (A.code.headLeaves c) ≤ m)
    (r : F.Fin u) (lt : u < c) : Room A B F (J F h) m u as bs := by
  intro _ _ _ _ _ _ _ _ _ s _ e _
  exact (fixed a v r lt s.strict (fun i j => s.old _ (R5ZTipStruct.fresh_le.mp width i j)) e).2

omit [SizeOf X] [SizeOf Z] in
theorem flip (p : Frontier.Pair F D F.Fin D.Fin f g (J F h) (J D k)) :
    (fun x y => Below (J D k) g y x) = Below (J F h) f := by
  funext x y
  exact propext ⟨fun ⟨i,e⟩ => ⟨(p.back.result i e).1,p.redo _ i _ e⟩,
    fun ⟨i,e⟩ => ⟨(p.send.result i e).1,p.undo _ i _ e⟩⟩

variable {w : List (Packet X)} {t : List (Packet Z)} {j : Grade} {log : List (X × Z)} {q : Pass X Z}

/-- 正向实际调用只用本侧自然性。另一侧的实性和精确支撑从配对取得。 -/
theorem entry (a : Frames A F) (b : Frames B D) (v : Parent F h c)
    (width : fresh (A.code.headLeaves c) ≤ m)
    (seg : Segment F D (J F h) (J D k) f) (nat : NaturalOn F A.N D B.N (J F h) f)
    (src : A.Admits m x w) (read : A.code.compressTip m j x w = some (u,as))
    (real : F.real u) (lt : u < c)
    (go : batch (stage A.code B.code q m n).convertTip as = some (log,bs))
    (run : q.head u = some z) (write : B.code.expandTip m j z bs = some (y,t))
    (ok : f u = some z) (pool : bs ⊆ B.pool)
    (budget : R5ZTipCompress.demand B.C (B.side.F.values z) ≤ B.fuel)
    (size : B.Ordered bs → sizeOf t < B.fuel) :
    Room A B F (J F h) m u as bs ∧ EntryAt A B (Below (J F h) f) m x w y t u as z bs := by
  have r := (R5ZTipRoom.finite a src read real).1
  have i := v.prior r lt
  obtain ⟨o,sup⟩ := seg.result i ok
  have s := room (B:=B) (as:=as) (bs:=bs) a v width r lt
  exact ⟨s,R5ZTipExtend.entry a b src read go run write real o.1.1 sup i (ok.trans run.symm)
    nat.rename s pool budget size⟩

/-- 直接用联合压紧比较 Short 和低尾覆盖。反向图在同一次重装上成立。 -/
theorem packed (a : Frames A F) (b : Frames B D) (v : Parent F h c)
    (width : fresh (A.code.headLeaves c) ≤ m) {d : X} (e : F.dense c = some d)
    (pair : Frontier.Pair F D F.Fin D.Fin f g (J F h) (J D k)) (nat : NaturalOn F A.N D B.N (J F h) f)
    (src : A.Admits m x w) (read : A.code.compressTip m j x w = some (u,as))
    (real : F.real u) (sub : R5ZTipStruct.tails A.code.leaves w ⊆ A.code.headLeaves c)
    (short : R5ZTipRoom.Short F c d m u)
    (go : batch (stage A.code B.code q m n).convertTip as = some (log,bs))
    (run : q.head u = some z) (write : B.code.expandTip m j z bs = some (y,t))
    (ok : f u = some z) (pool : bs ⊆ B.pool)
    (budget : R5ZTipCompress.demand B.C (B.side.F.values z) ≤ B.fuel)
    (size : B.Ordered bs → sizeOf t < B.fuel) :
    Room A B F (J F h) m u as bs ∧ EntryAt A B (Below (J F h) f) m x w y t u as z bs ∧
    EntryAt A B (fun x y => Below (J D k) g y x) m x w y t u as z bs := by
  obtain ⟨r,p⟩ := R5ZTipRoom.finite a src read real
  have lt := (R5ZTipRoom.compare a.model v.1 e
    (((R5ZTipTails.head_width a.model v.1 a.leaves).2.2 m).mp width) r
    (R5ZTipRoom.old_tags a v.1 r p sub)).mp short
  obtain ⟨s,t⟩ := entry a b v width pair.send nat src read real lt go run write ok pool budget size
  rw [flip pair]
  exact ⟨s,t,t⟩
end R5ZFrontTipRoom
