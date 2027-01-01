import R5ZCantorReletter
import R5ZCantorQueryIdentity
import R5ZRenameBTFull

/-! 普通侧实头的精确支撑像、同一律与合成律。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZReletterBT
open BTBMS (Forest)
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5Z.Cantor.Queries (ordinary Fixed)
open R5ZSupportBT (Supplied)
open R5ZBTZone (atoms)
open R5ZZoneBTRun (RealHead values rename)
open R5ZRenameBT (Result Related)

variable {d a b : Forest} {f k l : Forest → Option Forest} {S T : List Forest}

theorem support (d : Forest) : ordinary.support d = atoms d := R5ZZoneBTRun.support_exact d

theorem raw_lt {x y : Forest} (p : Fixed B x) (q : Fixed B y) :
    x < y ↔ B.score x < B.score y := by simpa using forest_ready.lt x y p q

theorem on_atoms (h : Queries.On B B f S) : R5ZRenameBT.On S f := by
  refine ⟨fun x m => (h.values x m).2,?_⟩
  intro x y u v m n i j t
  obtain ⟨p,_,e,r⟩ := h.values x m
  obtain ⟨q,_,g,s⟩ := h.values y n
  obtain rfl := Option.some.inj (e.symm.trans i)
  obtain rfl := Option.some.inj (g.symm.trans j)
  exact (raw_lt r s).mpr (h.lt x m y n ((raw_lt p q).mp t) _ _ i j)

theorem image_order {xs ys : List Forest} (h : R5ZRenameBT.On S f)
    (o : xs.Pairwise (· < ·)) (sub : xs ⊆ S) (r : Table.Parallel f xs ys) :
    ys.Pairwise (· < ·) := by
  unfold Table.Parallel at r
  induction r with
  | nil => exact .nil
  | cons g p ih =>
    obtain ⟨t,u⟩ := List.pairwise_cons.mp o
    refine List.pairwise_cons.mpr ⟨?_,ih u (fun _ m => sub (.tail _ m))⟩
    intro y m
    obtain ⟨x,n,e⟩ := Table.memberRight p m
    exact h.strict (sub List.mem_cons_self) (sub (.tail _ n)) g e (t x n)

/-- 逐项像已经严格递增，故与新头的去重目录按顺序相等。 -/
theorem exact_image (u : Supplied d) (h : R5ZRenameBT.On (atoms d) f)
    (r : Result (atoms d) f d a) : (atoms d).mapM f = some (atoms a) := by
  obtain ⟨ys,e⟩ := (Table.map_all (xs:=atoms d) (f:=f)).mpr
    (fun x m => (h.defined x m).imp fun _ p => p.1)
  have p := Table.map_iff.mp e
  have old := R5ZBTZone.valid (R5ZBTMaterial.standard u)
  have new := forest_ready.valid r.native
  rw [R5ZZoneBTRun.support_eq] at new
  rw [e]
  apply congrArg some
  apply List.Pairwise.eq_of_mem_iff (image_order h old.order (fun _ m => m) p) new.order
  intro y
  rw [r.support]
  constructor
  · intro m
    obtain ⟨x,n,g⟩ := Table.memberRight p m
    exact ⟨x,n,n,g⟩
  rintro ⟨x,m,_,g⟩
  obtain ⟨z,n,i⟩ := Table.memberLeft p m
  rwa [← Option.some.inj (i.symm.trans g)]

theorem same_form (t : Form Forest) : Across Eq t t := by
  induction t with
  | zero => exact .empty
  | atom => exact .entry rfl
  | more _ _ p q => exact .join p q

/-- 同一律只要求在本头实际出现的叶上逐点不变。 -/
theorem identity (u : Supplied d) (h : ∀ x ∈ ordinary.support d, f x = some x) :
    rename f d = some d := by
  have e : (values d).mapM (forests.rename f) = some (values d) := by
    apply Queries.list_id
    intro x m
    obtain ⟨z,rfl⟩ := R5ZZoneBTRun.native u x m
    apply forests_ok.apply_rename (z:=z)
    apply (same_form _).refineGraph
    rintro y n _ rfl
    exact h y (Table.inside.mpr ⟨_,List.mem_map_of_mem (f:=forests.read) m,n⟩)
  rw [rename,e,Option.bind_some,R5ZZoneBTRun.identity u]

theorem compose_values {xs ys zs : List Forest}
    (p : List.Forall₂ (Related S f) xs ys) (q : List.Forall₂ (Related T k) ys zs)
    (h : ∀ x ∈ S, (f x).bind k = l x) : xs.mapM (forests.rename l) = some zs := by
  apply Table.map_iff.mpr
  induction p generalizing zs with
  | nil => cases q;exact .nil
  | cons i _ ih =>
    cases q with
    | cons j t =>
      refine List.Forall₂.cons ?_ (ih t)
      obtain ⟨_,⟨z,rfl⟩,g⟩ := j
      apply forests_ok.apply_rename (z:=z)
      apply (i.2.2.compose g).sub
      rintro x _ ⟨y,⟨m,e⟩,_,w⟩
      rw [← h x m,e,Option.bind_some,w]

/-- 用第一次换名保留的骨架直接安装第二次换名所得的值表。 -/
theorem compose (p : Result S f d a) (q : Result T k a b)
    (h : ∀ x ∈ S, (f x).bind k = l x) : rename l d = some b := by
  rw [rename,compose_values p.pairs q.pairs h,Option.bind_some,R5ZZoneBTRun.replace,
    ← p.change.body]
  exact q.change.run

theorem result (u : RealHead d) (h : Queries.On B B f (ordinary.support d))
    (e : rename f d = some a) : Result (atoms d) f d a ∧ RealHead a := by
  rw [support] at h
  obtain ⟨_,r,_,w⟩ := R5ZRenameBTFull.renamed u.1 (on_atoms h)
  rw [← Option.some.inj (r.run.symm.trans e)]
  exact ⟨r,w u⟩

theorem law : R5Z.Cantor.Queries.Reletter R5Z.Cantor.Queries.ordinary R5Z.Cantor.B
    R5ZZoneBTRun.RealHead R5ZZoneBTRun.rename where
  valid _ u := forest_ready.valid (R5ZZoneBTRun.native u.1)
  run d u f h := by
    rw [support] at h
    have g := on_atoms h
    obtain ⟨y,r,_,w⟩ := R5ZRenameBTFull.renamed u.1 g
    refine ⟨y,r.run,w u,?_⟩
    rw [support,support]
    exact exact_image u.1 g r
  strict d e u v t f h a b p q := by
    rw [support,support] at h
    have sub : R5ZRenameBT.joint d e ⊆ atoms d ++ atoms e :=
      fun _ m => List.mem_append.mpr (R5ZRenameBT.joint_mem.mp m)
    exact (R5ZRenameBT.compare u.1 v.1 (on_atoms (h.sub sub)) p q).mp t
  identity _ u _ h := identity u.1 h
  compose _ u _ h _ e _ j _ g _ w := by
    obtain ⟨p,v⟩ := result u h e
    rw [support] at w
    exact compose p (result v j g).1 w
end R5ZReletterBT
