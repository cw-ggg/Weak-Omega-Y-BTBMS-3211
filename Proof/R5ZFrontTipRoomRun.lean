import R5ZFrontTipRoomKeys

/-! 从机读字典转到有限比较书。每个成功运行保留同一预算、森林和逐次日志。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipOrder (Book All)
open R5ZTipStruct (Tip Tree Packet Scope stage forest fresh batch tipStep changeStep crossStep seq)
open R5ZTipCompress (codec Separate)
open R5ZTipRoom (pass)
open R5ZFrontBound (J)
open R5ZTipExtend (Frames Below)
open R5ZTipDepth (Machine limit batch_eq)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {m n : ℕ} {p : Scope X} {f : X → Option Z}
  {a : Tip X → ℕ} {b : Tip Z → ℕ}

abbrev code (A : Book X) (key : Tip X → ℕ) := codec A.C A.side.F key A.fuel

theorem Keys.separate (k : Keys A a) : Separate a A.pool := by
  intro x i y j h
  have l := R5ZTipOrder.localOrder A.native.sound A.good
  rcases l.total _ i _ j with u|u|u
  · exact ((k _ i _ j ((R5ZTipOrder.lt_iff _).mp u)).ne h).elim
  · exact u
  exact ((k _ j _ i ((R5ZTipOrder.lt_iff _).mp u)).ne h.symm).elim

theorem stages (left : Keys A a) (right : Separate b B.pool) (v : Bounds A B f p m) (n : ℕ) :
    let s := stage (code A a) (code B b) (pass A B f) m n
    let t := stage A.code B.code (pass A B f) m n
    (∀ x, p.tip x → s.convertTip x = t.convertTip x) ∧
    (∀ x, p.tree x → s.cross x = t.cross x) ∧ (∀ x, p.packet x → s.change x = t.change x) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let s := stage (code A a) (code B b) (pass A B f) m n
    let t := stage A.code B.code (pass A B f) m n
    obtain ⟨tip,tree,packet⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rintro (_|⟨i,c,h⟩|⟨j,x,w⟩) g
      · rfl
      · have eq : batch s.price c = batch t.price c := by
          refine batch_eq (fun u r => ?_)
          exact congrArg (Option.map _) (packet _ (v.fees g u r))
        change tipStep (code A a) (code B b) (pass A B f) m s (.odd i c h) = tipStep A.code B.code (pass A B f) m t (.odd i c h)
        rw [tipStep,tipStep,eq,batch_eq (fun u r => tree u (v.high g _ r))]
      obtain ⟨u,as,r,_⟩ := Book.packed (v.src g) j
      have eq : batch s.convertTip as = batch t.convertTip as :=
        batch_eq fun u r' => tip u (v.atom g _ ((r.cover _).mp r'))
      change tipStep (code A a) (code B b) (pass A B f) m s (.even j x w) =
        tipStep A.code B.code (pass A B f) m t (.even j x w)
      rw [tipStep,tipStep,show (code A a).compressTip m j x w = _ from compress left (v.src g) j,
        r.read,Option.bind_some,Option.bind_some,eq,seq,seq]
      cases d : batch t.convertTip as with
      | none => rfl
      | some pair =>
        obtain ⟨log,bs⟩ := pair
        simp only [Option.bind_some,show (pass A B f).head = f from rfl]
        cases e : f u with
        | none => rfl
        | some z =>
          have pool := v.pool g r.read d e
          have sep : Separate b bs := fun _ i _ l => right _ (pool i) _ (pool l)
          simp only [Option.bind_some,code,expand sep pool j m z]
    · rintro ⟨x,y⟩ g
      change crossStep s (.mk x y) = crossStep t (.mk x y)
      rw [crossStep,crossStep,tip _ (v.tree g).1,packet _ (v.tree g).2]
    rintro ⟨l,x⟩ g
    change changeStep (pass A B f) s (.mk l x) = changeStep (pass A B f) t (.mk l x)
    rw [changeStep,changeStep,batch_eq (fun u r => tree u (v.kids g _ r))]

variable {R : LiftRun X} {S : LiftRun Z} {P : Machine X Z} {F : Face X} {D : Face Z}
  {h : Option X} {k : Option Z} {c : X} {y : Z} {l : List (Tree X)} {r : List (Tree Z)}

/-- 两次比较可分别选择有限池。机器的 key 只在源池内核顺序，在目标池内核分离。 -/
def Fits (A : Book X) (B : Book Z) (R : LiftRun X) (S : LiftRun Z) (P : Machine X Z)
    (c : X) (l : List (Tree X)) :=
  R.site.c = A.C ∧ S.site.c = B.C ∧
  (∃ a b, P.src = code A a ∧ P.dst = code B b ∧ Keys A a ∧ Separate b B.pool) ∧
  ∃ p, All p.tree l ∧ Bounds A B (limit R S P) p (fresh (A.code.headLeaves c))

theorem moved (left : Frames A F) (right : Frames B D) (v : Parent F h c)
    (seg : Segment F D (J F h) (J D k) (limit R S P))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P))
    (fit : Fits A B R S P c l) (enter : R5ZTipDescent.Entry F P c)
    (tr : Frontier.Trace R S P c y l r) :
    Frontier.Moved A B (Below (J F h) (limit R S P)) (pass A B (limit R S P)) l r := by
  obtain ⟨ra,sb,⟨a,b,src,dst,ka,kb⟩,p,all,t⟩ := fit
  obtain ⟨log,mv⟩ := tr.move
  rw [R5ZTipStruct.resolveTrees,Frontier.callback,src,dst,ra,sb] at mv
  let m := fresh (A.code.headLeaves c)
  let n := P.fuel c l
  have raw : forest (code A a) (code B b) (pass A B (limit R S P)) m n l = some (log,r) := mv
  have run : forest A.code B.code (pass A B (limit R S P)) m n l = some (log,r) :=
    (batch_eq (fun x i => (stages ka kb t n).2.1 _ (all x i))).symm.trans raw
  have calls : log.map Prod.fst = R5ZTipDepth.inner P c := by
    rw [R5ZTipDepth.inner,tr.read,src]
    exact ((R5ZTipDepth.trace (code A a) (code B b) (A.C.changeSmall B.C) (limit R S P)
      (limit R S P) m n l).log _ _ raw).1
  have scan := ((R5ZTipDepth.trace A.code B.code (A.C.changeSmall B.C) (limit R S P)
    (limit R S P) m n l).log _ _ run).1
  refine ⟨_,m,n,log,order_local left right v le_rfl seg nat t (fun _ _ _ e => e),
    trees all run ?_,run⟩
  rw [← scan,calls]
  exact enter
end R5ZFrontTipRoom
