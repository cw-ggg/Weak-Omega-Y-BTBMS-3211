import R5ZFeeFront
import Mathlib.Data.Finset.Sort
/-! 真首段未到末组时，与可用表上闭至该低位以前的整额比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Fee
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m u x i k : ℕ} {a : Row} {M : Sheet α}

theorem under_charge (M : Sheet α) (x : ℕ) (t : k < H.deg) :
    chargedRow M A x (H.tip r k) < chargedRow M A x H := by
  have pos := Nat.zero_lt_of_lt t
  rw [chargedRow,chargedRow,Sheet.nominal,Sheet.nominal,if_neg pos.ne',Addr.deg_tip]
  by_cases z : k = 0
  · subst k
    rw [if_pos rfl,Sheet.old,Addr.q_tip]
    cases e : cover A r x with
    | none => exact Prod.Lex.lt_iff.mpr (.inl pos)
    | some f =>
      simp only [Sheet.issue]
      cases e : main A f (H.tip r 0) with
      | none => exact Prod.Lex.lt_iff.mpr (.inl pos)
      | some h =>
        obtain ⟨w,_⟩ := main_some.mp e
        obtain ⟨X,b,s⟩ := issued_shape w
        obtain rfl := (Addr.tip.inj b).1
        have d : h.deg ≤ H.deg := by
          rcases s with rfl|s
          · exact le_rfl
          have v := Table.valid w.1.1
          rw [s] at v
          have y : H ≠ .sky := fun e => by rw [e] at pos;exact (lt_irrefl 0 pos)
          exact ((Addr.permits_iff y).mp v.2.2).le
        exact Prod.Lex.lt_iff.mpr (.inl (show h.deg-1 < H.deg by omega))
  rw [if_neg z];exact Prod.Lex.lt_iff.mpr (.inl t)

def available (p : Loc A r H) :=
  ((Table.local_finite p).toFinset.sort (· ≤ ·)).filter (fun h => decide (h < H.tip r 0))

theorem available_mem (p : Loc A r H) : h ∈ available p ↔ Loc A r h ∧ h < H.tip r 0 := by
  rw [available,List.mem_filter,Finset.mem_sort,Set.Finite.mem_toFinset,decide_eq_true_eq]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,(a.2.trans (Addr.tip_lt _ _ _)).le⟩,a.2⟩⟩

theorem available_asc (p : Loc A r H) : (available p).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise.filter _

theorem available_old (p : A H m r) :
    (available (Table.dest p)).filter (fun g => decide (g.q < r)) = (front A r H).map Prod.fst := by
  apply List.Pairwise.eq_of_mem_iff ((available_asc _).filter _) (front_sorted _ _ _)
  intro g
  rw [List.mem_filter,available_mem,decide_eq_true_eq,row_bit]
  refine ⟨fun ⟨⟨v,e⟩,k⟩ => ⟨v.source k,e.trans (Addr.tip_lt _ _ _)⟩,fun ⟨y,l⟩ => ?_⟩
  exact ⟨⟨Loc.of_bit y,Addr.lt_tip (Table.valid y) ((Addr.size_eq (Table.pos y)).trans_le (Table.lt y)) l 0⟩,
    Table.lt y⟩

theorem available_new (M : Sheet α) (p : A H m r) (x : ℕ) (v : h ∈ available (Table.dest p))
    (n : ¬ h.q < r) : ∃ g ∈ available (Table.dest p), h < g ∧ chargedRow M A x h < chargedRow M A x g := by
  obtain ⟨b,t⟩ := (available_mem _).mp v
  rcases b.atCol with y|⟨P,k,rfl,_⟩
  · exact (n (Table.lt y)).elim
  have u := Addr.base_mono (Table.valid p) ((Addr.size_eq (Table.pos p)).trans_le
    (Table.lt (Table.root p))) t.le
  have strict := u.lt_of_ne (by
    rintro rfl
    exact t.not_ge ((Nat.zero_le k).eq_or_lt.elim (fun u => (congrArg (Addr.tip _ _) u).le)
      (fun u => (Addr.tip_right _ _ u).le)))
  have nz : P ≠ .sky := fun z => (Addr.lt_sky (Table.pos p)).asymm (z ▸ strict)
  have q := b.prefix.resolve_left nz
  have s := Addr.lt_tip (Table.valid q) ((Addr.size_eq nz).trans_le (Table.lt q)) strict 0
  exact ⟨P,(available_mem _).mpr ⟨Loc.of_bit q,s⟩,Addr.tip_lt _ _ _,
    under_charge M x ((Addr.permits_iff nz).mp b.valid.2.2)⟩

omit [OrderBot α] in
theorem erase_small {L : List Addr} (s : L.Pairwise (· < ·)) (t : Addr → α) (f : Addr → Bool)
    (k : ∀ h ∈ L, f h ≠ true → ∃ g ∈ L, h < g ∧ t h < t g) :
    reduce (L.map t) = reduce ((L.filter f).map t) := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    obtain ⟨z,u⟩ := List.pairwise_cons.mp s
    have tail := ih u (by
      intro b w n
      obtain ⟨c,m,e,v⟩ := k b (List.mem_cons_of_mem _ w) n
      exact ⟨c,(List.mem_cons.mp m).resolve_left (fun a => e.asymm (a.trans_lt (z _ w))),e,v⟩)
    rw [List.filter_cons,List.map_cons]
    split
    · rw [List.map_cons,reduce,reduce,tail]
    next n =>
      obtain ⟨g,m,l,y⟩ := k h List.mem_cons_self n
      have e := (List.mem_cons.mp m).resolve_left l.ne'
      obtain ⟨b,Q,a,d⟩ := maximum_head (List.mem_map_of_mem (f:=t) e)
      rw [reduce,← tail,a,credit,if_pos (y.trans_le d)]

theorem ceiling_eq (M : Sheet α) (p : A H m r) (b : Inside A r x) :
    reduce ((available (Table.dest p)).map (chargedRow M A x)) = reduce (before M A r H) := by
  rw [erase_small (available_asc _) _ (fun h => decide (h.q < r))
    (fun h w n => available_new M p x w (fun e => n (decide_eq_true e))),available_old p]
  apply congrArg reduce
  apply List.map_congr_left
  intro h t
  have e := (row_bit.mp t).1
  unfold chargedRow Sheet.nominal
  rw [M.old_eq (Table.lt e) b]

/-- 在 r 上实际支付的第一同父段。 -/
def block (A : Table) (r x : ℕ) :=
  ((rows A x).filter (fun a => decide (a.2 = r))).map Prod.fst

theorem block_mem : h ∈ block A r x ↔ Pays (col A x) h r := by
  simp only [block,List.mem_map,List.mem_filter,mem_rows,decide_eq_true_eq]
  exact ⟨fun ⟨a,⟨k,t⟩,u⟩ => by rw [← t,← u];exact k,
    fun v => ⟨(h,r),⟨v,rfl⟩,rfl⟩⟩

theorem block_sorted (A : Table) (r x : ℕ) : (block A r x).Pairwise (· < ·) :=
  ((rows_asc _ _).filter _).map _ (fun _ _ t => t)

theorem block_prefix (p : A H m r) (b : Direct A r x)
    (l : ∀ ⦃g⦄, A g r x → g < H.tip r 0) :
    ∃ V, available (Table.dest p) = block A r x ++ V := by
  obtain ⟨h,u⟩ := slotMax b.1
  let L := available (Table.dest p)
  have t : block A r x = L.filter (fun g => decide (g ≤ h)) := by
    apply List.Pairwise.eq_of_mem_iff (block_sorted _ _ _) ((available_asc _).filter _)
    intro g
    rw [block_mem,List.mem_filter,decide_eq_true_eq,available_mem]
    exact ⟨fun v => ⟨⟨Table.loc v.1,l v.1⟩,u.high v.1⟩,fun ⟨⟨v,_⟩,z⟩ =>
      ⟨Table.lower u.bit v z,fun ⦃_⦄ e => b.2 ⟨_,e⟩⟩⟩
  rw [t]
  have y : L.Pairwise (· < ·) := available_asc _
  change ∃ V, L = _ ++ V
  clear t
  suffices ∀ K : List Addr, K.Pairwise (· < ·) → ∃ V, K = K.filter (fun g => decide (g ≤ h)) ++ V from this L y
  intro L y
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons a L ih =>
    obtain ⟨w,k⟩ := List.pairwise_cons.mp y
    rw [List.filter_cons]
    split
    · obtain ⟨V,e⟩ := ih k
      exact ⟨V,congrArg (a::·) e⟩
    next z =>
      have m := lt_of_not_ge (fun e : a ≤ h => z (decide_eq_true e))
      rw [List.filter_eq_nil_iff.mpr (fun q f => by simp [(m.trans (w q f)).not_ge])]
      exact ⟨_,rfl⟩

theorem below_bound (M : Sheet α) (p : A H m r) (b : Direct A r x)
    (l : ∀ ⦃g⦄, A g r x → g < H.tip r 0) :
    reduce ((block A r x).map (chargedRow M A x)) ≤ reduce (before M A r H) := by
  obtain ⟨V,z⟩ := block_prefix p b l
  rw [← ceiling_eq M p (.inr b.1),z,List.map_append,reduce_split]
  simpa only [credit_nil] using (credit_strict (reduce ((block A r x).map (chargedRow M A x)))).monotone
    (nilLe (reduce (V.map (chargedRow M A x))))
end
end R5Z.Fee
