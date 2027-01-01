import R5ZRenameYOne
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRenameY
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun
open OmegaY.Expansion.Dynamics (Expr)
open R5ZYZone (Internal Permitted Strict)
variable {w u v t : Word} {xs ys : Blocks} {f : Word → Option Word}

/-- 真实区名至多一个，位置不限。强制许可，无需检查目标的局部返回。 -/
theorem checked_single (i : RealHead w) (h : (names w).length ≤ 1)
    (e : (supportLeaves w).mapM f = some ys) (s : ys.Pairwise (· < ·))
    (c : ys.all YRestore.epsilon = true) :
    ∃ t, rename f w = some t ∧ RealHead t ∧ Permitted t ∧ R5ZYFirst.Native t ∧
      supportLeaves t = ys ∧ rename (lookup ys (supportLeaves w)) t = some w := by
  obtain ⟨t,r,_,_,_,_,y,z⟩ := checked_table i e s c
  obtain ⟨a,b,d⟩ := single_real i h (checked_increasing i.1 e s c) r
  exact ⟨_,r,a,b,d,y,z⟩

theorem compressed_single (i : RealHead w) (h : (names w).length ≤ 1) :
    ∃ t, compress w = some t ∧ RealHead t ∧ Permitted t ∧ Strict [t] ∧
      Admissible [t] ∧ rename (words.high (supportLeaves w)) t = some w := by
  obtain ⟨t,e,_,q,r⟩ := compressed_strict i.1
  obtain ⟨a,b,_⟩ := single_real i h (lower_increasing i.1) e
  exact ⟨t,e,a,b,q,R5ZYFirst.admissible_iff.mpr
    ⟨fun _ m => (List.mem_singleton.mp m).symm ▸ a.1,List.pairwise_singleton _ _,q⟩,r⟩

def Visible (w : Word) := ∀ t : Expr, t.val = fullHead w → VisibleTests t

theorem permitted_iff (p : Prepared w) : Permitted w ↔ Visible w := by
  rw [R5ZYZone.domain]
  obtain ⟨s,e,_⟩ := expr p.shape
  exact ⟨fun i _ f => (reduced p f).mp i,fun i => (reduced p e).mpr (i s e)⟩

theorem compressed_iff (p : ∀ w ∈ xs, Internal w) (s : Sorted xs) (b : xs ≠ [])
    (e : compressAll xs = some ys) : Admissible ys ↔ ∀ w ∈ ys, Visible w := by
  obtain ⟨ds,k,h,l,q,_⟩ := compressed_all p s
  obtain rfl := Option.some.inj (k.symm.trans e)
  cases ds with
  | nil =>
    have j := (Table.map_iff.mp k).length_eq
    exact (b (List.length_eq_zero_iff.mp j)).elim
  | cons w ds =>
    rw [R5ZYFirst.permitted_iff,and_iff_left (show Sorted (w::ds) ∧ Strict (w::ds) from ⟨l,q⟩)]
    exact forall_congr' fun _ => forall_congr' fun m => permitted_iff (h _ m)

/-- 共同压名。各字母可用不同的叶，每枚至多一片。 -/
theorem compressed_letters (p : ∀ w ∈ xs, Internal w) (s : Sorted xs) (b : xs ≠ [])
    (l : ∀ w ∈ xs, (names w).length ≤ 1) :
    ∃ ys, compressAll xs = some ys ∧ (∀ w ∈ ys, Permitted w) ∧ Sorted ys ∧ Strict ys ∧
      Admissible ys ∧ (∃! t : Expr, Epsilon t ∧ LetterRun.entry t.val = ys) ∧
      YRestore.read? ys = some (YRestore.restoreY ys) ∧
      ys.mapM (rename (words.high (directory xs))) = some xs := by
  obtain ⟨ys,e,a,d,q,r⟩ := compressed_all p s
  have per (v) (m : v ∈ ys) : Permitted v := by
    obtain ⟨w,y,k⟩ := Table.memberRight (Table.map_iff.mp e) m
    exact R5ZYZone.domain.mpr (single_internal (p _ y) (l _ y) (lower_restrict p y) k)
  have j := (compressed_iff p s b e).mpr (fun v m => (permitted_iff (a v m)).mp (per _ m))
  refine ⟨ys,e,per,d,q,j,LetterRun.image.mp j,?_,r⟩
  obtain ⟨t,⟨u,k⟩,_⟩ := entry_image.mp j
  rw [YRestore.restore_entry u k,←(LetterRun.graph u).mpr k];exact YRestore.readback_checked u

end R5ZRenameY
