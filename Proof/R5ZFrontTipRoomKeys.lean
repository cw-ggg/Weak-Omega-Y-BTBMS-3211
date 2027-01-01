import R5ZFrontTipRoomLocal

/-! 机器和比较书的有限键不必相同。源端只取字典顺序，目标端只取键的分离性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontTipRoom
open R5Z.Cantor R5Z.Cantor.Named R5ZTipCompress
open R5ZTipOrder (Book All Covered)
open R5ZTipStruct (Tip Tree Packet Grade Packed collect)
variable {X : Type} [LinearOrder X] [SizeOf X] {A : Book X}
  {m n : ℕ} {as : List (Tip X)} {key : Tip X → ℕ} {j : Grade} {x u : X} {w : List (Packet X)}

/-- 只在有限池内要求顺序正确。 -/
def Keys (A : Book X) (key : Tip X → ℕ) :=
  ∀ i ∈ A.pool, ∀ j ∈ A.pool, R5ZTipOrder.tips A.side i j → key i < key j

theorem cost (A : Book X) : Keys A A.cost := fun _ i _ j =>
  (R5ZTipOrder.key_same A.native.sound A.good i j).1.mp

theorem Keys.sorted (a : Keys A key) (o : A.Ordered as) : (as.map key).Pairwise (· < ·) :=
  List.pairwise_map.mpr (o.2.imp_of_mem (fun i j => a _ (o.1 i) _ (o.1 j)))

/-- 槽号由字典中的位置决定。 -/
theorem assign {p : Packet X} {s t : Named ℕ X} {l : R5Z.ChargeLabel.Layer}
    (a : Shape A.cost p s) (b : Shape key p t) (c : Covered as p)
    (o : A.Ordered as) (k : Keys A key)
    (i : Assigned A.C (book A.C m (as.map A.cost)) s l) :
    Assigned A.C (book A.C m (as.map key)) t l ∧ s.values = t.values := by
  generalize eq : p = q at b
  induction a generalizing l t q with
  | tail =>
    cases b with
    | tail => cases eq;cases i with | tail e => exact ⟨.tail e,rfl⟩
    | @node _ _ d => cases d;simp [R5ZTipCompress.push] at eq
  | @node h a d s r _ _ ih jh =>
    obtain ⟨mem,ca,cd⟩ := R5ZTipOrder.covered_push.mp c
    cases b with
    | tail => cases d;simp [R5ZTipCompress.push] at eq
    | node _ left right =>
      obtain ⟨rfl,rfl,rfl⟩ := R5ZTipOrder.push_eq.mp eq
      cases i with
      | node v e f =>
        obtain ⟨e',l'⟩ := ih ca e _ rfl left
        obtain ⟨f',r'⟩ := jh cd f _ rfl right
        obtain ⟨i,m',rfl⟩ := List.mem_iff_getElem.mp mem
        have p := List.getElem?_eq_getElem m'
        have z := (positions (m:=0) (List.pairwise_map.mp (Book.sorted o)) p p).1
        obtain rfl := Option.some.inj (v.symm.trans z)
        exact ⟨.node (positions (m:=0) (List.pairwise_map.mp (k.sorted o)) p p).1 e' f',
          congrArg₂ List.append l' r'⟩

theorem recode (k : Keys A key) (o : A.Ordered as) (c : ∀ a, a ∈ as ↔ a ∈ collect w)
    (img : A.Image m as x w u) (bound : sizeOf w < n) (j : Grade) :
    Packed (codec A.C A.side.F key n) m j x w u as := by
  obtain ⟨ts,_,sh,ht⟩ := flatten_total key bound
  refine R5ZTipCompress.packed A.native.ready A.side.F j (k.sorted o) c sh ht ?_ img.back img.frame rfl
  obtain ⟨len,s⟩ := List.forall₂_iff_get.mp sh
  obtain ⟨len',t⟩ := List.forall₂_iff_get.mp img.actual
  refine List.forall₂_iff_get.mpr ⟨len.symm.trans len',?_⟩
  intro i l r
  have h : i < w.length := by omega
  obtain ⟨_,a,layer,⟨u,v⟩,d,e⟩ := t _ h r
  obtain ⟨g,f⟩ := assign a (s _ h l) (fun _ m =>
    (c _).mpr (List.mem_flatMap.mpr ⟨_,List.getElem_mem h,m⟩)) o k u
  exact ⟨layer,⟨g,f ▸ v⟩,d,e⟩

theorem compress (k : Keys A key) (a : A.Admits m x w) (j : Grade) :
    (codec A.C A.side.F key A.fuel).compressTip m j x w = A.code.compressTip m j x w := by
  obtain ⟨_,_,p,o,i,_⟩ := Book.packed a j
  exact (recode k o p.cover i a.1.budget j).read.trans p.read.symm

open R5Z.ChargeLabel (Layer)

omit [LinearOrder X] [SizeOf X] in
private theorem node {I : Type} {find : I → Option (Tip X)} {i : I} {t : Tip X}
    (e : find i = some t) (a b : Option (Named I X)) (n : ℕ) :
    (a.bind fun x => b.bind fun y => some (.node i x y : Named I X)).bind (rebuildAt find (n+1)) =
    (a.bind (rebuildAt find n)).bind fun x =>
      (b.bind (rebuildAt find n)).map (R5ZTipCompress.push t x) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => simp
    | some y =>
      change rebuildStep find (rebuildAt find n) (.node i x y) = _
      simp [rebuildStep,e];cases rebuildAt find n y <;> rfl

omit [LinearOrder X] [SizeOf X] in
/-- 解名端按槽号取回头。子表可以有重复，无需预知顺序。 -/
theorem restore (C : Codec X) (l : List (Tip X)) (m r n : ℕ) (v : Layer)
    {k : Tip X → ℕ} (sep : Separate k l) :
    (unassign C (book C m (l.map k)) r v).bind (rebuildAt (fetch k l) n) =
    (unassign C (book C m l) r v).bind (rebuildAt some n) := by
  induction r generalizing n v with
  | zero => rfl
  | succ r ih =>
    have step {H : Type} (b : Books H X) : unassign C b (r+1) = unassignStep C b (r+1) (unassign C b r) := rfl
    rw [step,step]
    cases v with
    | low t =>
      rw [unassignStep,unassignStep,Option.bind_map,Option.bind_map]
      cases n <;> rfl
    | tree i a b =>
      rw [unassignStep,unassignStep]
      simp only [book,List.getElem?_map,Option.bind_eq_bind,Option.pure_def]
      cases e : l[i]? with
      | none => rfl
      | some h =>
        cases n with
        | zero => simp [rebuildAt]
        | succ n =>
          simp only [Option.map_some,Option.bind_some]
          rw [node (fetch_mem sep (List.mem_of_getElem? e)),node (find:=some) (i:=h) rfl]
          simpa only [book,ih n a,ih n b] using congrArg₂ (fun x y : Option (Packet X) =>
            x.bind fun v => y.map (R5ZTipCompress.push h v)) (ih n a) (ih n b)

omit [LinearOrder X] [SizeOf X] in
theorem read_one (C : Codec X) (l : List (Tip X)) (m n : ℕ) (v : X)
    {k : Tip X → ℕ} (sep : Separate k l) :
    (demoteOne C (book C m (l.map k)) v).bind (rebuildAt (fetch k l) n) =
    (demoteOne C (book C m l) v).bind (rebuildAt some n) := by
  simp only [demoteOne,Option.bind_eq_bind,Option.bind_assoc]
  exact congrArg (Option.bind (C.labels v)) (funext fun _ => restore _ _ _ _ _ _ sep)

theorem expand (sep : Separate key as) (pool : as ⊆ A.pool) (j : Grade) (m : ℕ) (z : X) :
    (codec A.C A.side.F key A.fuel).expandTip m j z as = A.code.expandTip m j z as := by
  have s : Separate A.cost as := (R5ZTipOrder.localOrder A.native.sound A.good).sep pool
  change expandTip A.C A.side.F key A.fuel m j z as = expandTip A.C A.side.F A.cost A.fuel m j z as
  simp only [expandTip,demote,Option.bind_eq_bind,Option.pure_def,← Option.bind_assoc,
    Table.map_bind]
  have eq (v : X) := (read_one A.C as m A.fuel v sep).trans (read_one A.C as m A.fuel v s).symm
  rw [Table.map_same (fun v _ => eq v)]
end R5ZFrontTipRoom
