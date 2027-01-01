import R5ZTreeBTPath
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

namespace Site
open R5ZBTAdmit
variable {x y : Cut} {o z a b : ColAddr} {A F G : Forest} {i k q j : ℕ} {W : List Key}
variable (u : Site x z p d)
include u

theorem first_high (h : Strong y.val.val) (v : 0 < a.num 0) (t : (parents d a)[0]? = some q) : 0 < q := by
  have hi := u.I (R5ZBTAdmit.positive h) (std_inL y.val.property).2.1
  have e : (parents (adjoin y.val.val d) (spot y.val.val a))[0]? = some (ren y.val.val q) := by
    rw [spot_parents,List.getElem?_map,t];rfl
  by_contra! l
  obtain rfl := Nat.eq_zero_of_le_zero l
  obtain ⟨π,i⟩ := a
  cases π with
  | nil =>
    cases i with
    | zero => exact (lt_irrefl 0 v).elim
    | succ i =>
      obtain ⟨c,g⟩ := Option.isSome_iff_exists.mp
        ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents t))
      have f := u.block.2 c (List.mem_of_getElem? (i:=i) (by rw [List.getElem?_tail];exact g))
      rw [parents,g] at t
      cases c with
      | nil => contradiction
      | cons m ls =>
        have k : 1 ≤ m.1 := of_decide_eq_true f
        exact (Nat.ne_of_gt k (Option.some.inj t))
  | cons b π =>
    obtain ⟨j,k⟩ := b
    have g := first_level hi e (le_refl _) rfl
    obtain ⟨σ,⟨c,b⟩,f⟩ := (List.eq_nil_or_concat ((y.val.val.cols.length+j,k)::π)).resolve_left (by simp)
    rw [List.concat_eq_append] at f
    have w := g σ c b f
    have l := R5ZBTAdmit.positive h
    change _ ≤ 0 at w
    unfold Present at l
    cases σ with
    | nil => simp [ColAddr.num] at w;cases f;omega
    | cons => simp [ColAddr.num] at w

theorem A_ok (h : Strong y.val.val) : CondA (adjoin y.val.val d) := by
  intro c m i q t
  change Along _ _ _ _
  rcases side y.val.val c with l|⟨a,rfl⟩
  · rw [parents,l.col,← parents] at t
    have b := (std_inL y.val.property).2.2.2.1 _ (mem_colAddrs_of_parents t) _ _ t
    rw [Along,cutStart,parents,actualKeys,l.col]
    exact transfer_path (fun _ m => ((l.stack m).col d).symm) b
  rcases Nat.eq_zero_or_pos (a.num 0) with a0|v
  · rw [zero_addr a0,first_spot] at t ⊢
    rw [parents,first_col u.block] at t
    cases i with
    | zero => obtain rfl := Option.some.inj t;exact begin_path h
    | succ i =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj t
        rw [Along,cutStart,if_neg (by decide),parents,first_col u.block];exact .refl
      | succ i => simp [doubleRoot,lowRoot] at t
  rw [spot_parents,List.getElem?_map] at t
  obtain ⟨j,r,rfl⟩ := Option.map_eq_some_iff.mp t
  have m := mem_colAddrs_of_parents r
  have b : (parents x.val.val (loc z a))[i]? = some (inc z j) := by rw [u.ps m v,List.getElem?_map,r];rfl
  have g := to_along ((std_inL x.val.property).2.2.2.1 _ (u.at_mem m) _ _ b) (u.query_at m i)
  rw [u.start_at m v] at g
  have l : liftQ z (R5ZBTAdmit.due d a i) ≠ [] ∨ z.num 0 ≤ inc z j := by
    rcases Nat.eq_zero_or_pos i with rfl|f
    · have k := u.first_high h v r;right;rw [inc,shiftVal,if_pos (by omega)];omega
    left;rw [← u.query_at m i];exact query_nonempty f (List.getElem?_eq_some_iff.mp b).1.le
  have l' : R5ZBTAdmit.due d a i ≠ [] ∨ z.num 0 ≤ inc z j :=
    l.imp_left (fun k e => k (by rw [e];rfl))
  obtain ⟨_,eq,y'⟩ := u.down_path m l' g
  obtain rfl := (inc_mono z).injective eq
  exact raise_along (R5ZBTAdmit.positive h) (by omega) y'

theorem legal (h : Strong y.val.val) : InL (adjoin y.val.val d) := by
  have a := R5ZBTAdmit.positive h
  have v := std_inL y.val.property
  exact ⟨u.V a v.1,u.I a v.2.1,u.H _ v.2.2.1,u.A_ok h,u.S a v.2.2.2.2⟩

theorem high (m : a ∈ d.colAddrs) (v : 0 < a.num 0) : stays 1 (R5Z.Phys.raw d a) = true := by
  obtain ⟨y,_,h⟩ := root_exists
  obtain ⟨c,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [R5Z.Phys.raw,t,Option.getD_some]
  cases c with
  | nil =>
    by_cases l : a.path = []
    · obtain ⟨π,j⟩ := a;change π = [] at l;subst π
      cases j with
      | zero => exact (lt_irrefl 0 v).elim
      | succ i => exact u.block.2 [] (List.mem_of_getElem? (i:=i) (by rw [List.getElem?_tail];exact t))
    have g : (loc z a).path ≠ [] := by
      unfold loc underCol;split
      · next k => exact (l k).elim
      simp
    exact (inside_ne (std_inL x.val.property).2.1 (u.at_col t v) g rfl).elim
  | cons a' cs => exact decide_eq_true (u.first_high h v (q:=a'.1) (by rw [parents,t];rfl) : 1 ≤ a'.1)
end Site
end R5ZTreeBT
