import R5ZCantorReletter
import R5ZCantorQueryIdentity
import R5ZRenameYFull

/-! 实头换名只查询出现过的 ε 叶。重复区名按位置对齐，支撑按严格次序去重。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZReletterY
open R5Z.Cantor R5Z.Cantor.Queries R5ZZoneYRun
open R5Z.Cantor.Codec (words words_ok word_ready)
open R5Z.Cantor.Weak (Word)

variable {w a b : Word} {f k l : Word → Option Word}

/-- 在表中，严格保序也反映严格次序。等秩的固定点由原生名字唯一性处理。 -/
theorem increasing {xs : List Word} (p : On Y Y f xs) :
    Increasing Y.score Y.score (R5ZRenameY.Graph xs f) := by
  constructor
  · rintro x y ⟨m,e⟩ _
    obtain ⟨z,u,h⟩ := (p.values x m).2
    exact Option.some.inj (u.symm.trans e) ▸ h
  rintro x y u v ⟨m,e⟩ ⟨n,d⟩
  refine ⟨fun h => p.lt x m y n h u v e d, fun h => ?_⟩
  rcases lt_trichotomy (Y.score x) (Y.score y) with r|r|r
  · exact r
  · obtain rfl := Y.identify _ _ (p.values x m).1 r
    obtain rfl := Option.some.inj (e.symm.trans d)
    exact (lt_irrefl _ h).elim
  exact (h.not_ge (p.lt y n x m r v u d e).le).elim

/-- 恢复的是完整原生头，骨架中的每一个区都带上目标的实际区名。 -/
theorem assemble (i : R5ZYZone.Internal b)
    (h : (names w).mapM (words.rename f) = some (names b))
    (e : atHead false b = refill (atHead false w) (names b)) : rename f w = some b := by
  refine Option.map_eq_some_iff.mpr ⟨_,h,?_⟩
  change dropBase (render (refill (atHead false w) (names b))) = b
  rw [← e,restore i]
  rfl

theorem identity (i : RealHead w) (h : ∀ x ∈ supportLeaves w, f x = some x) :
    rename f w = some w := by
  refine assemble i.1 (list_id ?_) (refill_same _).symm
  intro x m
  obtain ⟨s,rfl⟩ := native_names i.1 x m
  apply words_ok.apply_rename
  have same (t : Form Word) : Across Eq t t := by
    induction t with
    | zero => exact .empty
    | atom => exact .entry rfl
    | more _ _ p q => exact .join p q
  apply (same _).refineGraph
  rintro y n _ rfl
  exact h y (member_directory.mpr ⟨_,m,n⟩)

/-- 对齐同一格的两次原生换名，再在整头上消去中间回装。 -/
theorem compose (i : RealHead w) (p : On Y Y f (supportLeaves w)) (e : rename f w = some a)
    (q : On Y Y k (supportLeaves a)) (d : rename k a = some b)
    (h : ∀ x ∈ supportLeaves w, (f x).bind k = l x) : rename l w = some b := by
  have u : Increasing Y.score Y.score (Used w f) := increasing p
  have v : Increasing Y.score Y.score (Used a k) := increasing q
  have j := R5ZRenameYFull.internal i.1 u e
  obtain ⟨s,_,r,_⟩ := renamed i.1 u e
  obtain ⟨t,_,z,_⟩ := renamed j v d
  refine assemble (R5ZRenameYFull.internal j v d) ?_ (by rw [z,r,refill_over])
  have m := R5ZRenameY.pairs i.1 u (fun _ _ => id) s
  have n := R5ZRenameY.pairs j v (fun _ _ => id) t
  apply Table.map_iff.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨m.length_eq.trans n.length_eq,?_⟩
  intro idx left right
  have mid : idx < (names a).length := m.length_eq ▸ left
  have first := (List.forall₂_iff_get.mp m).2 idx left mid
  have second := (List.forall₂_iff_get.mp n).2 idx mid right
  obtain ⟨y,hy⟩ := second.right
  rw [← hy]
  apply words_ok.apply_rename
  rw [hy]
  apply (first.across.compose second.across).sub
  rintro x z ⟨y,⟨mx,fx⟩,_,ky⟩
  rw [← h x mx,fx,Option.bind_some,ky]

theorem law : R5Z.Cantor.Queries.Reletter R5Z.Cantor.Queries.weak R5Z.Cantor.Y
    R5ZZoneYRun.RealHead R5ZZoneYRun.rename where
  valid _ i := word_ready.valid (native_names i.1)
  run w i f p := by
    have u : Increasing Y.score Y.score (Used w f) := increasing p
    obtain ⟨t,e⟩ := (rename_defined (w:=w) (f:=f)).mpr (by
      intro x m
      obtain ⟨y,h,_⟩ := (p.values x m).2
      exact ⟨y,h⟩)
    exact ⟨_,e,(R5ZRenameYFull.real i u e).1,aligned i.1 u e⟩
  strict w a i j h f p _ _ e d := by
    have u := increasing p
    have r := R5ZRenameY.walk i.1 u (fun _ _ g => ⟨List.mem_append_left _ g.1,g.2⟩) e
    have s := R5ZRenameY.walk j.1 u (fun _ _ g => ⟨List.mem_append_right _ g.1,g.2⟩) d
    exact (R5ZRenameY.Walk.order u r s).mp h
  identity _ i _ h := identity i h
  compose _ i _ p _ e _ q _ d _ h := compose i p e q d h
end R5ZReletterY
