import R5ZFrontBook
import R5ZTipDepthChecks
import R5ZTipDescentChecks

/-! 深度反例、本侧物理读树与键冲突。 -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace R5ZFrontBook.Checks
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipStruct (Tip Packet Tree Grade resolveTrees)
open R5ZTipDepth (Port forward sourceY sourceB limit)
open R5ZTipOrder (All Valid Book tips)
open R5ZTipDescent.Gap (scanPort)
open R5ZStableScanY (branch sample ordinary empty evenTree two)
open R5ZRenameBT (least)
open Weak (Word)
open BTBMS (Forest)
open R5ZFrontTipRoom (Fits code)

/-- 对空字典解名一个非空纯尾区，足以区别深度零和任意正深度。 -/
theorem detects {p : Port Word} (z : p.depth = 0) {xs : List (Tip Word)}
    {g : All (Valid R5ZTipOrder.Y.weak).tip xs} {n : ℕ} {a : Tip Word → ℕ}
    (e : sourceY p = code (R5ZTipOrder.weak xs g n) a) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := congrArg (fun c : R5ZTipStruct.Codec Word => c.expandTip 2 two [4,7,8] []) e
    change (R5ZTipCompress.codec Codec.words R5ZTipCompress.YSide.frame p.key p.depth).expandTip 2 two [4,7,8] [] = _ at h
    rw [z] at h
    change none = some (R5ZTipCompress.YSide.frame.body [4,7,8],[Packet.mk [] [1]]) at h
    contradiction

noncomputable def shallow := { scanPort with depth := 0 }

theorem physical (q : Port Forest) :
    shallow.read sample = some [branch] ∧
    resolveTrees (sourceY shallow) (sourceB q) (Frontier.callback yRun bRun (forward shallow q))
      sample 4 [branch] = some ([([4],least)],[R5ZStableScanY.ordinary]) := by
  refine ⟨R5ZStableScanY.actual,?_⟩
  have e : limit yRun bRun (forward shallow q) [4] = some least :=
    R5ZTipDepth.equation.trans (firstY _ _)
  let g := fun _ : Word => some least
  have eq := (R5ZTipDepth.trace (sourceY shallow) (sourceB q) (Codec.words.changeSmall Codec.forests)
    (limit yRun bRun (forward shallow q)) g 0 4 [branch]).same
  have a := eq (show R5ZTipDepth.Agree (limit yRun bRun (forward shallow q)) g [[4]]
    from List.forall_mem_singleton.mpr e)
  exact a.trans rfl

theorem noFits (q : Port Forest) (xs : List (Tip Word))
    (g : All (Valid R5ZTipOrder.Y.weak).tip xs) (n : ℕ) (D : Book Forest) :
    ¬ Fits (R5ZTipOrder.weak xs g n) D yRun bRun (forward shallow q) sample [branch] := by
  rintro ⟨_,_,⟨_,_,a,_⟩,p,all,r⟩
  have h := detects (p:=shallow) rfl a
  subst n
  have t := (r.tree (all branch (.head _))).1
  have b := r.src (r.tree (r.high t evenTree (.head _))).1
  exact Nat.not_lt_zero _ b.1.budget

theorem nilTail : R5ZTipTails.Tail Y [] := by
  obtain ⟨u,k⟩ := R5ZTipOrder.Y.ones 0
  have h : Y.raw u = [] := k
  rw [← h]
  apply (R5ZTipTails.domain Codec.words_ok u).mpr
  rw [h]
  exact fun _ i => nomatch i

theorem reads : Reads (weak shallow) sample [branch] := by
  have z : ReadPacket (weak shallow) (Physical (weak shallow)) empty := .mk (by simp) nilTail
  have v := (R5ZTipExtend.weak_frames [] (by simp [All]) 0).valid _ R5ZStableScanY.small_head.1
  have y : ReadTree (weak shallow) (Physical (weak shallow)) evenTree := by
    exact .mk (.even ⟨⟨[4],v,rfl,rfl⟩,by simp [All],by simp,by simp⟩ (by simp [R5ZTipStruct.collect])) z
  exact ⟨List.forall_mem_singleton.mpr (.mk (.odd (List.forall_mem_singleton.mpr z)
    (List.forall_mem_singleton.mpr y)) z),by
      change ([Tree.mk (.odd 0 [(0,.mk [] [])]
      [.mk (.even two (R5ZTipCompress.YSide.encode [1,2,4]) []) (.mk [] [])]) (.mk [] [])] : List (Tree Word)).flatMap _ ⊆ _
      simp [Tree.support,
      R5ZTipStruct.chargeSupport,Tip.support,Packet.support];exact List.nil_subset _⟩

open R5ZTipDepth.Checks (src dst root)
open R5ZTipCompress.YSide (frame)

/-- 使用既有控制流测试端口，获取含实际写出和稳定判定的完整 Trace。 -/
theorem full :
    let p := {src [4,7] with depth := 0}
    ∃ l r, Frontier.Trace yRun bRun (forward p dst) [4,8] root l r ∧
      ∀ (xs : List (Tip Word)) (g : All (Valid R5ZTipOrder.Y.weak).tip xs) n (D : Book Forest),
        ¬ Fits (R5ZTipOrder.weak xs g n) D yRun bRun (forward p dst) [4,8] l := by
  intro p
  let P := forward p dst
  have a : limit yRun bRun P [4] = some least := R5ZTipDepth.equation.trans (firstY _ _)
  have b : limit yRun bRun P [4,7] = some second := R5ZTipDepth.equation.trans (stepY _ _ a)
  let t : Tree Word := .mk (.even ⟨0,by decide⟩ (frame.body [4,7]) []) (.mk [] [])
  let s : Tree Forest := .mk (.even ⟨0,by decide⟩ (R5ZTipCompress.BT.frame.body second) []) (.mk [] .empty)
  have eq := (R5ZTipDepth.trace (sourceY p) (sourceB dst) (Codec.words.changeSmall Codec.forests)
    (limit yRun bRun P) (fun _ => some second) 0 2 [t]).same
  have e := eq (show R5ZTipDepth.Agree (limit yRun bRun P) (fun _ => some second) [[4,7]]
    from List.forall_mem_singleton.mpr b)
  refine ⟨[t],[s],⟨rfl,⟨[([4,7],second)],e.trans rfl⟩,rfl,by decide +kernel⟩,?_⟩
  rintro xs g n D ⟨_,_,⟨_,_,j,_⟩,_,all,k⟩
  have h := detects (p:=p) rfl j
  subst n
  exact Nat.not_lt_zero _ (k.src (k.tree (all t (.head _))).1).1.budget

noncomputable def first : Tip Word := .odd 0 [] []
noncomputable def next : Tip Word := .odd 0 [(0,empty)] []
noncomputable def twoKids : List (Packet Word) :=
  [.mk [.mk next (.mk [] []),.mk first (.mk [] [])] []]

theorem order : tips R5ZTipOrder.Y.weak first next :=
  (R5ZTipOrder.tip_eq _ _ _).mpr (.inr ⟨rfl,.inl .nil⟩)

theorem material : ReadTip (weak scanPort) (Local (weak scanPort) 0)
    (.even two (frame.body R5ZTipDescent.Gap.u) twoKids) := by
  have z : ReadPacket (weak scanPort) (Local (weak scanPort) 0) empty := .mk (by simp) nilTail
  have v := (R5ZTipExtend.weak_frames [] (by simp [All]) 3).valid _ R5ZTipDescent.Gap.finite.2.1
  have bot : R5ZTipOrder.Low R5ZTipOrder.Y.weak empty := .mk (List.Pairwise.nil)
    (by simp) (by simp)
  have lo : R5ZTipOrder.Low R5ZTipOrder.Y.weak (.mk [.mk next empty,.mk first empty] []) := by
    refine .mk ?_ ?_ ?_
    · exact List.pairwise_cons.mpr ⟨List.forall_mem_singleton.mpr (.inl
        ((R5ZTipOrder.tree_eq _).mpr (.inl order))),by simp⟩
    · intro t p h
      simp only [List.mem_cons,Tree.mk.injEq,List.not_mem_nil,or_false] at h
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact bot
    intro t p h
    simp only [List.mem_cons,Tree.mk.injEq,List.not_mem_nil,or_false] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ _ i => nomatch i
  refine .even ⟨⟨⟨_,v,rfl,rfl⟩,List.forall_mem_singleton.mpr lo,?_,by simp [twoKids]⟩,?_⟩ ?_
  · simp [twoKids,Packet.walk,Tree.walk];exact nilTail
  · simp [twoKids,R5ZTipStruct.tails,Packet.walk,Tree.walk]
    exact fun _ i => nomatch i
  intro t i
  simp [twoKids,R5ZTipStruct.collect,Packet.walk,Tree.walk] at i
  rcases i with rfl|rfl
  · exact .odd (List.forall_mem_singleton.mpr z) (by simp)
  exact .odd (by simp) (by simp)

theorem collision :
    R5ZTipStruct.collect twoKids = [next,first] ∧
    ¬Sorted R5ZTipOrder.Y.weak scanPort.key [next,first] ∧
    ∃ y, (sourceY scanPort).compressTip 0 two (frame.body R5ZTipDescent.Gap.u) twoKids =
      some (y,[next]) ∧ first ∉ [next] := by
  refine ⟨by simp [twoKids,R5ZTipStruct.collect,Packet.walk,Tree.walk],
    fun h => lt_irrefl 1 (h first (.tail _ (.head _)) next (.head _) order),?_⟩
  let r := (sourceY scanPort).compressTip 0 two (frame.body R5ZTipDescent.Gap.u) twoKids
  have h : (match r with
    | some (_,[.odd 0 [(0,.mk [] [])] []]) => true
    | _ => false) = true := by unfold r;decide +kernel
  change ∃ y, r = some (y,[next]) ∧ _
  generalize r = result at h ⊢
  split at h
  · exact ⟨_,by first | assumption | rfl,by simp [first,next]⟩
  contradiction

open R5ZTipDescent.Gap (zone u uc one)

/-- 原机深度 3 读一枚双宿主。任意加头并重排键值，只要池和深度充足，读写结果不变。 -/
theorem enlarged {xs : List (Tip Word)} {g : All (Valid R5ZTipOrder.Y.weak).tip xs}
    {n : ℕ} (i : .dual ∈ xs) (d : sizeOf zone < n) :
    let A := R5ZTipOrder.weak xs g n
    ¬ sizeOf zone < scanPort.depth ∧
    A.code.compressTip 0 two (frame.body u) zone = some (uc,[.dual]) ∧
    A.code.expandTip 0 two uc [.dual] = some (frame.body u,zone) := by
  intro A
  have sub : [Tip.dual] ⊆ A.pool := by
    intro x k;obtain rfl := List.mem_singleton.mp k;exact i
  have v := (R5ZTipExtend.weak_frames xs g n).valid _ R5ZTipDescent.Gap.finite.2.1
  have lo : R5ZTipOrder.Low A.side (.mk [.mk .dual (.mk [] [])] []) := by
    refine .mk (List.pairwise_singleton _ _) ?_ ?_
    · intro t p h;obtain ⟨_,rfl⟩ := Tree.mk.inj (List.mem_singleton.mp h)
      exact .mk (List.Pairwise.nil) (by simp) (by simp)
    intro t p h;obtain ⟨_,rfl⟩ := Tree.mk.inj (List.mem_singleton.mp h)
    exact fun _ _ j => nomatch j
  have src : A.Admits 0 (frame.body u) zone := by
    refine ⟨⟨d,fun t k => sub ((one.cover t).mpr k),List.forall_mem_singleton.mpr lo,?_,?_,?_⟩,
      u,v,rfl,rfl⟩
    · simp [zone,Packet.walk,Tree.walk];exact nilTail
    · intro j k;exact ((one.low j).mp k).1
    simp [zone]
  have sep : R5ZTipCompress.Separate (@Tip.k Word) [.dual] := by
    intro x h y j _;exact (List.mem_singleton.mp h).trans (List.mem_singleton.mp j).symm
  have ord : Sorted A.side Tip.k (R5ZTipStruct.collect zone) := by
    refine (sorted_iff (A:=A) (fun t k => A.good _ (src.1.covers k))).mpr ?_
    exact fun x h y j => sep _ ((one.cover x).mpr h) _ ((one.cover y).mpr j)
  refine ⟨?_,(compress (A:=A) (a:=Tip.k) (n:=3) one.read ord src).1,
    expand (A:=A) (n:=3) one.write sep sub d⟩
  simp only [zone,List.cons.sizeOf_spec,Packet.mk.sizeOf_spec,Tree.mk.sizeOf_spec]
  change ¬ _ < 3
  omega

/-- 上述物理零深度反例在扩深后可用共同的有限书，原日志和输出均不变。 -/
theorem repaired (q : Port Forest) (key : q.key = Tip.k) :
    let A := weak shallow
    let D := regular q
    let f := limit yRun bRun (forward shallow q)
    ∃ (I : Stock A) (K : Stock D) (p : R5ZTipStruct.Scope Word),
      R5ZFrontTipRoom.Bounds I.book K.book f p 0 ∧ p.tree branch ∧
      R5ZTipStruct.forest I.book.code K.book.code (R5ZTipRoom.pass A D f) 0 4 [branch] =
        some ([([4],least)],[R5ZStableScanY.ordinary]) := by
  intro A D f
  have ok : D.side.valid least := by
    change R5ZZoneBTRun.Safe false [some 0] 1 [R5ZFan.doubleRoot]
    refine .keep rfl ?_ ?_ (.nil _ _)
    · intro e i
      change e ∈ [(0,.empty),(0,.empty)] at i
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at i
      subst e;exact ⟨0,rfl⟩
    intro e i
    change e ∈ [(0,.empty),(0,.empty)] at i
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at i
    subst e;exact .nil _ _
  have run : R5ZTipStruct.batch (raw A D Tip.k Tip.k f 0 4).cross [branch] =
      some ([([4],least)],[R5ZStableScanY.ordinary]) := by
    have h := (physical q).2
    have same : sourceB q = code D Tip.k := congrArg (code D) key
    rw [same] at h
    exact h
  obtain ⟨g,_,z⟩ := many (record A D Tip.k Tip.k f 0 4).tree
    (localize reads) run (List.forall_mem_singleton.mpr ok)
  have h : All (Good A D) ((notes A D Tip.k Tip.k f 0 4).tree branch) := by
    rw [List.flatMap_singleton] at g
    exact fun _ i => (g _ i).1
  have v : ReadTree A (DistinctGrade Word) branch := by
    have e : ReadPacket A (DistinctGrade Word) empty := .mk (by simp) nilTail
    have y : ReadTree A (DistinctGrade Word) evenTree := .mk
      (.even (fun _ i => nomatch i) (by simp [R5ZTipStruct.collect])) e
    exact .mk (.odd (List.forall_mem_singleton.mpr e) (List.forall_mem_singleton.mpr y)) e
  obtain ⟨I,K,p⟩ := Stock.pair h
  have ready : Ready I K Tip.k Tip.k ([branch].flatMap (notes A D Tip.k Tip.k f 0 4).tree) := by
    unfold All at g;rw [List.flatMap_singleton] at g ⊢
    exact fun _ i => ⟨p _ i,(sorted_iff (A:=A) (h _ i).1).mpr ((gradeNotes A D f 0 4).2.1 _ v _ i),
      R5ZTipCompress.separate_sorted ((g _ i).2 rfl)⟩
  obtain ⟨t,w⟩ := z _ _ ready
  exact ⟨I,K,_,bounds I.book K.book f 0,t _ (.head _),w⟩
end R5ZFrontBook.Checks
