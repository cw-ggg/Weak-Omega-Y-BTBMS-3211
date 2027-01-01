import R5ZFrontBook

/-! 来源证据只写在偶标上，按实际源键和实际压名深度提取直接请求。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontCallEntry
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBook
open R5ZFrontTipRoom (code)
open R5ZTipOrder (Book All Valid)
open R5ZTipStruct (Tip Tree Packet Grade collect tails fresh)
open R5ZTipDepth (Machine inner scan)
open R5ZTipDescent (Entry TipOK TreeOK PacketOK)
variable {X Z : Type} [LinearOrder X] [SizeOf X] {A : Book X} {a : Tip X → ℕ}
  {m : ℕ} {R : X → Prop} {c u : X} {l : List (Tree X)} {P : Machine X Z}

/-- 每次成功压名才查本区键与来源，不问是否解名或写出。 -/
def Source (A : Book X) (a : Tip X → ℕ) (m : ℕ) (R : X → Prop) : Rule X := fun j x w =>
  ∀ u as, (code A a).compressTip m j x w = some (u,as) → Sorted A.side a (collect w) ∧ R u

def Origins (A : Book X) (a : Tip X → ℕ) (c : X) (l : List (Tree X)) (R : X → Prop) :=
  All (ReadTree A (Source A a (fresh (A.code.headLeaves c)) R)) l

/-- 同一行既有原机的实际压名，又能在每个覆盖该行的有限书上重新压出。 -/
def Line (A : Book X) (a : Tip X → ℕ) (m : ℕ) (c u : X) (r : Row X) :=
  All (Valid A.side).tip r.1 ∧ ∃ j x w as,
    (code A a).compressTip m j x w = some (u,as) ∧ tails A.code.leaves w ⊆ A.code.headLeaves c ∧
    ∀ I : Stock A, I.Holds r → I.book.Admits m x w ∧ I.book.code.compressTip m j x w = some (u,as)

def Found (A : Book X) (a : Tip X → ℕ) (m : ℕ) (c : X) (R : X → Prop) (u : X) :=
  R u ∧ ∃ r, Line A a m c u r

theorem locate {t : Tree X} (r : ReadTree A (Local A m) t) (o : ReadTree A (Source A a m R) t)
    (s : t.support A.code.leaves ⊆ A.code.headLeaves c) : TreeOK (code A a) m (Found A a m c R) t := by
  let L := Local A m
  let F := Found A a m c R
  let f := A.code.leaves
  let b := A.code.headLeaves c
  refine ReadTree.rec (motive_1:=fun t _ => ReadTip A L t → t.support f ⊆ b → TipOK (code A a) m F t)
    (motive_2:=fun t _ => ReadTree A L t → t.support f ⊆ b → TreeOK (code A a) m F t)
    (motive_3:=fun t _ => ReadPacket A L t → t.support f ⊆ b → PacketOK (code A a) m F t)
    (by rintro _ _ (_|n) _ h <;> contradiction) ?_ ?_ ?_ ?_ o r s
  · intro j fees high _ _ ih it d h
    cases d with
    | odd p q =>
      rw [Tip.support,← List.flatMap_def,← List.flatMap_def,List.append_subset] at h
      refine R5ZTipDescent.odd ?_ (fun _ i => it _ i (q _ i) (fun _ k => h.2 (List.mem_flatMap.mpr ⟨_,i,k⟩)))
      rintro ⟨_,_⟩ i
      exact ih _ i (p _ i) fun _ k => h.1 (List.mem_flatMap.mpr ⟨_,i,by rw [R5ZTipStruct.chargeSupport];exact k⟩)
  · intro j x w e _ ih d h
    cases d with
    | even p q =>
      rw [Tip.support,← List.flatMap_def] at h
      have sub : tails f w ⊆ b := fun _ i => h ((R5ZTipStruct.zones_split f w _).mpr (.inl i))
      cases g : (code A a).compressTip m j x w with
      | none =>
        rintro (_|n) _ k
        · contradiction
        change _ ∈ (R5ZTipDepth.next (code A a) m (scan _ _ n)).tip (.even j x w) at k
        simp [R5ZTipDepth.next,g] at k
      | some t =>
        obtain ⟨u,as⟩ := t
        obtain ⟨ord,src⟩ := e u as g
        refine R5ZTipDescent.even g ⟨src,(collect w,sizeOf w+1),fun _ i => valid (q _ i),j,x,w,as,g,sub,?_⟩ ?_
        · rintro I ⟨pool,fuel⟩
          have ok : I.book.Admits m x w :=
            ⟨⟨fuel,pool,p.1.low,p.1.small,p.2,p.1.live⟩,p.1.frame⟩
          exact ⟨ok,(compress (A:=I.book) g ord ok).1⟩
        intro t i
        have y := R5ZTipDepth.nested A.C A.side.F a A.fuel g i
        exact ih t y (q _ y) fun _ k => h ((R5ZTipStruct.zones_split f w _).mpr (.inr ⟨_,y,k⟩))
  · rintro t p _ _ ih it ⟨p,q⟩ h
    rw [Tree.support,List.append_subset] at h
    exact R5ZTipDescent.tree (ih p h.1) (it q h.2)
  rintro l x _ _ ih ⟨p,_⟩ h
  rw [Packet.support,← List.flatMap_def,List.append_subset] at h
  exact R5ZTipDescent.packet fun _ i => ih _ i (p _ i) fun _ k => h.1 (List.mem_flatMap.mpr ⟨_,i,k⟩)

theorem gatherRows {xs : List X} (h : All (Found A a m c R) xs) :
    ∃ rs : List (Row X), (∀ r ∈ rs, All (Valid A.side).tip r.1) ∧
      ∀ u ∈ xs, R u ∧ ∃ r ∈ rs, Line A a m c u r := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons u xs ih =>
    obtain ⟨⟨v,r,p⟩,k⟩ := List.forall_mem_cons.mp h
    obtain ⟨rs,g,j⟩ := ih k
    refine ⟨r::rs,List.forall_mem_cons.mpr ⟨p.1,g⟩,List.forall_mem_cons.mpr ⟨⟨v,r,.head _,p⟩,?_⟩⟩
    intro x i
    obtain ⟨d,y,b,l⟩ := j _ i
    exact ⟨d,y,.tail _ b,l⟩

noncomputable abbrev width (A : Book X) (c : X) := fresh (A.code.headLeaves c)

theorem pool (e : P.src = code A a) (g : P.read c = some l) (r : Reads A c l) (o : Origins A a c l R) :
    ∃ I : Stock A, ∀ u ∈ inner P c, R u ∧ ∃ j x w as,
      P.src.compressTip (width A c) j x w = some (u,as) ∧ tails A.code.leaves w ⊆ A.code.headLeaves c ∧
      I.book.Admits (width A c) x w ∧ I.book.code.compressTip (width A c) j x w = some (u,as) := by
  have h : All (Found A a (width A c) c R) (inner P c) := by
    rw [inner,g,e]
    intro x i
    obtain ⟨t,m,k⟩ := List.mem_flatMap.mp i
    exact locate (c:=c) (localize r _ m) (o _ m) (fun _ t => r.2 (List.mem_flatMap.mpr ⟨_,m,t⟩)) _ x k
  obtain ⟨rs,v,q⟩ := gatherRows h
  obtain ⟨I,y⟩ := Stock.finite (A:=A) v
  refine ⟨I,?_⟩
  intro u i
  obtain ⟨src,b,k,_,j,x,w,as,z,t,d⟩ := q _ i
  exact ⟨src,j,x,w,as,by rw [e];exact z,t,d _ (y _ k)⟩

variable {F : Face X} {N : Names X} {S : X → Prop} {L : LiftRun X}

/-- 从升层原料的覆盖、各高叶共同计价和实际反装恢复实性。不比较母头。 -/
def Image (L : LiftRun X) (F : Face X) (N : Names X) (S : X → Prop) (u : X) :=
  ∃ b w, L.Cover N S F.real b w ∧ L.lower b w = some u ∧
    ∀ x ∈ b.high, ∃ d t, L.raise x = some (d,t) ∧ JointLT F d t b w

omit [SizeOf X] in
theorem Image.real (a : L.Rules F N S) (v : Image L F N S u) : F.real u := by
  obtain ⟨b,w,h,e,p⟩ := v
  obtain ⟨x,t,y⟩ := (a.image _ _ h).mpr p
  obtain rfl := Option.some.inj ((a.lower _ t _ _ y).symm.trans e)
  exact t

/-- 可先在另一张实物册上定位该头，按共同换名恢复实际压头。只需在并支撑保序。 -/
inductive Located (F : Face X) (N : Names X) (LStable : X → Prop) (D : X → X → Prop) (c : X) : X → Prop where
  | here {u : X} : D c u → Located F N LStable D c u
  | joint {u v h : X} {k : X → Option X} : F.Fin h → LStable h → D h v → On N N k (F.q.support v ++ F.q.support h) →
      F.rename k v = some u → F.rename k h = some c → Located F N LStable D c u
variable {D : X → X → Prop} {LStable : X → Prop}

omit [SizeOf X] in
theorem Located.real (a : F.Model N) (v : F.Fin c) (t : LStable c)
    (test : ∀ {h f}, F.Fin h → LStable h → D h f → F.real f ∧ f < h)
    (p : Located F N LStable D c u) : F.real u ∧ u < c := by
  cases p with
  | here d => exact test v t d
  | joint r s d j e g =>
    obtain ⟨q,m⟩ := test r s d
    obtain ⟨_,l,y,_⟩ := a.law.run _ q _ (j.sub (fun _ i => List.mem_append_left _ i))
    obtain rfl := Option.some.inj (l.symm.trans e)
    exact ⟨y,a.law.strict _ _ q r.1 m _ j _ _ l g⟩

/-- 原号、低号覆盖和任意保留旧号的扩表。 -/
structure Prior (A : Book X) (F : Face X) (c u : X) : Prop where
  fin : F.Fin u
  lt : u < c
  old : ∀ i < width A c, F.c.tag i ∈ F.q.support u → F.c.tag i ∈ F.q.support c
  stays : ∀ π : ℕ → ℕ, StrictMono π → (∀ i ∈ A.code.headLeaves c, π i = i) →
    ∃ z, F.rename (R5ZTipExtend.relabel F.c π) u = some z ∧ F.Fin z ∧ z < c

theorem prior (fr : R5ZTipExtend.Frames A F) (v : F.Fin c) (t : LStable c)
    (test : ∀ {h f}, F.Fin h → LStable h → D h f → F.real f ∧ f < h)
    (e : P.src = code A a) (g : P.read c = some l) (r : Reads A c l)
    (o : Origins A a c l (Located F A.N LStable D c)) : All (Prior A F c) (inner P c) := by
  obtain ⟨I,p⟩ := pool e g r o
  intro u i
  obtain ⟨z,_,_,_,_,_,sub,src,b⟩ := p _ i
  obtain ⟨real,lt⟩ := z.real fr.model v t test
  have f := frames I fr
  obtain ⟨fin,pack⟩ := R5ZTipRoom.finite f src b real
  refine ⟨fin,lt,R5ZTipRoom.old_tags f v fin pack sub,?_⟩
  intro π mono old
  obtain ⟨y,j,_,_⟩ := fr.model.law.run _ fin.1 _ (R5ZTipExtend.on_tags fr.model.ready.toCorrect fin.2 mono)
  have pc : R5ZFrontTipRoom.Parent F (some c) c := ⟨v,fun _ i => le_of_eq (Option.some.inj i)⟩
  have k := R5ZFrontTipRoom.fixed fr pc fin lt mono old j
  exact ⟨_,j,k.2.1,k.1⟩

theorem Prior.short (fr : R5ZTipExtend.Frames A F) (v : F.Fin c) {d : X} (e : F.dense c = some d)
    (p : Prior A F c u) : R5ZTipRoom.Short F c d (width A c) u :=
  (R5ZTipRoom.compare fr.model v e (((R5ZTipTails.head_width fr.model v fr.leaves).2.2 _).mp le_rfl)
    p.fin p.old).mpr p.lt

theorem entry (p : All (Prior A F c) (inner P c)) : Entry F P c :=
  fun _ i => ⟨(p _ i).fin,(p _ i).lt⟩
end R5ZFrontCallEntry
