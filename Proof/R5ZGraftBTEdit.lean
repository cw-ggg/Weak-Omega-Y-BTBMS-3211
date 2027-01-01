import R5ZGraftBTHistory

/-! 将双裸首父改为 2，或将空根改成单裸 2。非空查询及终点大于 2 的路径可双向搬运。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}

def Edit (A E : Forest) (c : ColAddr) :=
  E.colAt c = A.colAt c ∨ c.path = [] ∧ 2 < c.col ∧
  ((A.colAt c = some [] ∧ E.colAt c = some (bare 2)) ∨
    (A.colAt c = some doubleRoot ∧ E.colAt c = some (pair 2)))

structure Change (A E : Forest) : Prop where
  valid : InL A
  atCol : ∀ c, Edit A E c

namespace Change
variable (w : Change A E)
include w

theorem V : CondV E := by
  apply (condV_iff_lt _).mpr
  rintro ⟨c,i⟩ _ p F t
  rcases w.atCol c with l|⟨b,h,f⟩
  · rw [Tree.entryAt,l] at t;change A.entryAt ⟨c,i⟩ = _ at t
    exact (condV_iff_lt _).mp w.valid.1 _ (entry_mem t) _ _ t
  change p < c.num 0
  rw [Tree.entryAt] at t
  obtain ⟨d,m,e⟩ := Option.bind_eq_some_iff.mp t
  have k := List.mem_of_getElem? e
  rcases f with ⟨_,g⟩|⟨_,g⟩ <;> obtain rfl := Option.some.inj (m.symm.trans g) <;>
    simp [bare,pair,lowRoot] at k <;> simp [ColAddr.num,b] <;> omega

theorem ent (t : E.entryAt ⟨c,i⟩ = some (q,F)) (ne : F ≠ Tree.empty) : A.entryAt ⟨c,i⟩ = some (q,F) := by
  rw [Tree.entryAt] at t ⊢
  rcases w.atCol c with l|⟨_,_,f⟩
  · rwa [← l]
  obtain ⟨d,m,e⟩ := Option.bind_eq_some_iff.mp t
  have k := List.mem_of_getElem? e
  rcases f with ⟨_,g⟩|⟨_,g⟩ <;> obtain rfl := Option.some.inj (m.symm.trans g) <;>
    simp [bare,pair,lowRoot,ne] at k

theorem I : CondI E := by
  rintro ⟨c,i⟩ _ p F h ne
  exact w.valid.2.1 _ (entry_mem (w.ent h ne)) _ _ (w.ent h ne) ne

theorem H : CondH E := by
  intro c m i a b t s
  rcases w.atCol c with l|⟨_,_,f⟩
  · rw [Tree.mem_colAddrs_iff,l] at m;rw [l] at t s
    exact w.valid.2.2.1 c ((Tree.mem_colAddrs_iff _ _).mpr m) i _ _ t s
  rcases f with ⟨_,g⟩|⟨_,g⟩
  · simp [g,bare] at s
  rw [g,Option.getD_some] at t s
  cases i with
  | zero =>
    obtain rfl := Option.some.inj (show some (2,Tree.empty) = some a from t)
    obtain rfl := Option.some.inj (show some (0,Tree.empty) = some b from s)
    exact .inl (by decide)
  | succ i => simp [pair,bare,lowRoot] at s

theorem S : CondS E := by
  rintro ⟨o,i⟩ ho ⟨c,j⟩ _ ⟨t,p,G,e,f⟩
  obtain ⟨⟨m,H⟩,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_entryAddrs_iff _ _).mp ho)
  obtain ⟨π,g⟩ := t
  have l := (w.atCol c).resolve_right fun v => by
    rw [v.1,EntryAddr.heightPath] at g;simp at g
  have z : H ≠ Tree.empty := by
    intro e0
    rw [Tree.entryAt,Tree.colAt,← g,Tree.forestAt_append,Tree.forestAt_heightPath,
      Tree.heightAt,b,Option.map_some,Option.bind_some,e0] at e
    cases π with
    | nil => contradiction
    | cons y π => obtain ⟨_,_⟩ := y;contradiction
  have a : A.entryAt ⟨c,j⟩ = some (p,G) := by rw [Tree.entryAt] at e ⊢;rwa [← l]
  have v := w.valid.2.2.2.2 _ (entry_mem (w.ent b z)) _ (entry_mem a) ⟨⟨π,g⟩,_,_,a,f⟩
  rw [Tree.heightAt,Tree.heightAt,w.ent b z,a] at v
  rw [Tree.heightAt,Tree.heightAt,b,e];exact v

variable {W : List Key}
omit w in
theorem sender {A E : Forest} (f : Edit A E o) (l : W ≠ [] ∨ 2 < q) :
    g (R5Z.Phys.row E o) W = some q ↔ g (R5Z.Phys.row A o) W = some q := by
  rw [R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw]
  rcases f with h|⟨_,_,⟨a,b⟩|⟨a,b⟩⟩
  · rw [h]
  · rw [a,b];simp only [Option.getD_some,g,rest,List.head?_drop]
    change (([(2,Tree.empty)] : Row Key)[cursor [Tree.empty] W]?).map Prod.fst = some q ↔ none = some q
    cases W with
    | nil => have h := l.resolve_left (by simp);simp [cursor_nil_right,show 2 ≠ q by omega]
    | cons x xs =>
      have lo : (Tree.empty : Key) ≤ x := by cases x with
        | node cs => cases cs with
          | nil => exact le_rfl
          | cons => exact le_of_lt (by rfl)
      rcases lo.eq_or_lt with rfl|h <;> simp [cursor, *]
  rw [a,b]
  change (([(2,Tree.empty),(0,Tree.empty)] : Row Key).drop (cursor [Tree.empty,Tree.empty] W)).head?.map Prod.fst = some q ↔
    (([(0,Tree.empty),(0,Tree.empty)] : Row Key).drop (cursor [Tree.empty,Tree.empty] W)).head?.map Prod.fst = some q
  cases e : cursor [Tree.empty,Tree.empty] W with
  | zero =>
    have h := l.resolve_left (fun f => Site.cursor_pair f e)
    simp [show 2 ≠ q by omega,show 0 ≠ q by omega]
  | succ => rfl

theorem down (h : W ≠ [] ∨ 2 < q) (u : GPath E c W i q) : GPath A c W i q := by
  induction u with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨o,g,t⟩ := (read_edge _ _ _ _ _).mp e
    exact (ih (h.imp_right fun l => l.trans (edge_lt w.V e))).tail
      ((read_edge _ _ _ _ _).mpr ⟨_,g,(sender (w.atCol o) h).mp t⟩)

theorem up (h : W ≠ [] ∨ 2 < q) (u : GPath A c W i q) : GPath E c W i q := by
  induction u with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨o,g,t⟩ := (read_edge _ _ _ _ _).mp e
    exact (ih (h.imp_right fun l => l.trans (edge_lt w.valid.1 e))).tail
      ((read_edge _ _ _ _ _).mpr ⟨_,g,(sender (w.atCol o) h).mpr t⟩)

theorem down_at (b : E.colAt c = A.colAt c) (h : query E c k ≠ [] ∨ 2 < q) (u : Along E c k q) : Along A c k q := by
  have y := w.down h (to_along u rfl)
  rw [query,R5Z.Phys.row,R5Z.Phys.raw,cutStart,parents,b] at y
  exact of_along rfl y
end Change
end R5ZGraftBT
