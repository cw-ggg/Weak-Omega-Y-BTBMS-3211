import R5ZFeeRaw
import R5ZFeeStarReduce
/-! §7.3 在真实紧后孩子上恢复末高以前的旧账。所有新增自由行的本父是 r。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Fee
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m u i k : ℕ} {a : Row} {M : Sheet α}

def front (A : Table) (r : ℕ) (H : Addr) := (rows A r).filter (fun a => decide (a.1 < H))

def chargedRow (M : Sheet α) (A : Table) (x : ℕ) (h : Addr) := M.nominal A x x h

def before (M : Sheet α) (A : Table) (r : ℕ) (H : Addr) :=
  ((front A r H).map Prod.fst).map (chargedRow M A r)

theorem at_front : a ∈ front A r H ↔ Pays (col A r) a.1 a.2 ∧ a.1 < H := by
  simp only [front,List.mem_filter,mem_rows,decide_eq_true_eq]

theorem row_bit : h ∈ (front A r H).map Prod.fst ↔ A h h.q r ∧ h < H := by
  constructor
  · intro e
    obtain ⟨a,p,rfl⟩ := List.mem_map.mp e
    exact ⟨Table.root (at_front.mp p).1.1,(at_front.mp p).2⟩
  rintro ⟨v,e⟩
  obtain ⟨i,_,f,k⟩ := last_on (P := fun i => A h i r) ⟨_,Table.lt v,v⟩
  exact List.mem_map.mpr ⟨(h,i),at_front.mpr ⟨⟨f,fun ⦃_⦄ y => k _ (Table.lt y) y⟩,e⟩,rfl⟩

theorem front_sorted (A : Table) (r : ℕ) (H : Addr) :
    ((front A r H).map Prod.fst).Pairwise (· < ·) :=
  ((rows_asc A r).filter _).map _ (fun _ _ t => t)

theorem child_old (v : A g r (r+1)) (l : H.tip r 0 ≤ g) :
    h ∈ ((front A (r+1) (H.tip r 0)).filter (fun a => decide (a.1.q < r))).map Prod.fst ↔
      h ∈ (front A r H).map Prod.fst := by
  rw [row_bit]
  constructor
  · intro y
    obtain ⟨a,e,rfl⟩ := List.mem_map.mp y
    obtain ⟨z,t⟩ := List.mem_filter.mp e
    obtain ⟨b,w⟩ := at_front.mp z
    exact ⟨(Table.branch v (of_decide_eq_true t) (w.le.trans l)).mp (Table.root b.1),
      w.trans (Addr.tip_lt _ _ _)⟩
  rintro ⟨b,t⟩
  have p := Table.lt b
  have y := Addr.lt_tip (Table.valid b) ((Addr.size_eq (Table.pos b)).trans_le p) t 0
  have w := Table.lower v (Loc.of_bit b) (y.le.trans l)
  exact List.mem_map.mpr ⟨(h,r),List.mem_filter.mpr ⟨at_front.mpr ⟨⟨w,
    fun ⦃_⦄ z => Nat.lt_succ_iff.mp (Table.lt z)⟩,y⟩,decide_eq_true p⟩,rfl⟩

theorem child_front (v : A g r (r+1)) (l : H.tip r 0 ≤ g) :
    ((front A (r+1) (H.tip r 0)).filter (fun a => decide (a.1.q < r))).map Prod.fst =
      (front A r H).map Prod.fst := by
  have e : (((front A (r+1) (H.tip r 0)).filter (fun a => decide (a.1.q < r))).map Prod.fst).Pairwise
      (· < ·) := (((rows_asc _ _).filter _).filter _).map _ (fun _ _ t => t)
  exact e.eq_of_mem_iff (front_sorted A r H) (fun _ => child_old v l)

/-- 私段的高料只决定较低的字，不会改变对应旧纯费。 -/
theorem new_charge (M : Sheet α) (p : A H H.q r) (y : A H r (r+1)) (t : k < H.deg) :
    chargedRow M A (r+1) (H.tip r k) < chargedRow M A (r+1) H := by
  have pos := Nat.zero_lt_of_lt t
  rw [chargedRow,chargedRow,Sheet.nominal,Sheet.nominal,if_neg pos.ne',Addr.deg_tip]
  by_cases z : k = 0
  · subst k
    have d : Direct A r (r+1) := ⟨⟨_,y⟩,fun ⦃_⦄ e => Nat.lt_succ_iff.mp e.left⟩
    have c : cover A r (r+1) = some (r+1) := cover_some.mpr ⟨d,.inl rfl⟩
    have f : main A (r+1) (H.tip r 0) = some H := by
      refine main_some.mpr ⟨⟨⟨y,fun ⦃_⦄ v => d.2 ⟨_,v⟩⟩,pos,?_⟩,?_⟩
      · rw [Addr.q_tip,low.eq_def,if_pos (Table.lt p)]
      intro h w
      obtain ⟨X,e,u⟩ := issued_shape w
      obtain rfl := (Addr.tip.inj e).1
      exact u.elim Eq.le (fun a => a.trans_le (Addr.tip_lt _ _ _).le)
    rw [if_pos rfl,Sheet.old,Addr.q_tip,c]
    simp only [Sheet.issue,f]
    exact private_lt pos _
  rw [if_neg z];exact Prod.Lex.lt_iff.mpr (.inl t)

theorem new_prefix (M : Sheet α) (p : LastPaid A r m H) (v : A g r (r+1)) (l : H.tip r 0 ≤ g)
    (w : a ∈ front A (r+1) (H.tip r 0)) (n : ¬ a.1.q < r) :
    ∃ b ∈ front A (r+1) (H.tip r 0), Asc a b ∧
      chargedRow M A (r+1) a.1 < chargedRow M A (r+1) b.1 := by
  obtain ⟨y,k⟩ := at_front.mp w
  have e := Table.lt y.1
  rcases (Table.loc y.1).atCol with z|⟨P,t,u,_⟩
  · exact (n ((Table.lt z).trans_le (Nat.lt_succ_iff.mp e))).elim
  have i : a.2 = r := le_antisymm (Nat.lt_succ_iff.mp e)
    ((le_of_not_gt n).trans (Table.le y.1))
  rw [i] at u
  rw [u] at k
  have ph := Addr.base_mono (Table.valid p.paid.1) ((Addr.size_eq (Table.pos p.paid.1)).trans_le
    (Table.lt (Table.root p.paid.1))) k.le
  have strict := ph.lt_of_ne (by
    rintro rfl
    exact k.not_ge ((Nat.zero_le t).eq_or_lt.elim (fun u => (congrArg (Addr.tip _ _) u).le)
      (fun u => (Addr.tip_right _ _ u).le)))
  have nz : P ≠ .sky := fun z => (Addr.lt_sky (Table.pos p.paid.1)).asymm (z ▸ strict)
  have y' := y.1
  rw [i,u] at y'
  have q := (Table.loc y').prefix.resolve_left nz
  have t0 := (Addr.permits_iff nz).mp (Table.valid y').2.2
  have low := Addr.lt_tip (Table.valid q) ((Addr.size_eq nz).trans_le (Table.lt q)) strict 0
  have b := Table.lower v (Loc.of_bit q) (low.le.trans l)
  refine ⟨(P,r),at_front.mpr ⟨⟨b,fun ⦃_⦄ h => Nat.lt_succ_iff.mp (Table.lt h)⟩,low⟩,?_,?_⟩
  · exact u.trans_lt (Addr.tip_lt _ _ _)
  rw [u]; exact new_charge M q b t0

/-- 未到末组以前，紧后孩子所有真实行的归约额恰为供应父原列的前额。
    只需本组低口已经达到。没有同胞价、私料或后续支付的假设。 -/
theorem front_eq (M : Sheet α) (p : LastPaid A r m H) (v : A g r (r+1)) (l : H.tip r 0 ≤ g) :
    reduce (before M A (r+1) (H.tip r 0)) = reduce (before M A r H) := by
  let X := front A (r+1) (H.tip r 0)
  let price := fun a : Row => [chargedRow M A (r+1) a.1]
  let keep := fun a : Row => decide (a.1.q < r)
  have o : X.Pairwise Asc := (rows_asc _ _).filter _
  have y := filter_reduce o price keep (by
    intro a w n b k
    obtain rfl := List.mem_singleton.mp k
    obtain ⟨b,u,t,z⟩ := new_prefix M p v l w (fun e => n (decide_eq_true e))
    exact ⟨_,u,t,_,List.mem_singleton_self _,z⟩)
  have flat (L : List Row) : L.flatMap price = (L.map Prod.fst).map (chargedRow M A (r+1)) := by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.flatMap_cons,ih];rfl
  rw [flat,flat,child_front v l] at y
  refine y.trans (congrArg reduce (List.map_congr_left ?_))
  intro h w
  have b := (row_bit.mp w).1
  unfold chargedRow Sheet.nominal
  rw [M.old_eq (Table.lt b) (.inr ⟨_,v⟩)]

end
end R5Z.Fee
