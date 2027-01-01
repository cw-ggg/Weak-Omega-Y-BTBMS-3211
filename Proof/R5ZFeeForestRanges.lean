import R5ZFeeBodyJoint
/-! 真底树的半开区间与全体直接孩子。每个格只属于一棵直接树。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {x y i j u v b m f q d r : ℕ} {g h : Addr} {s : Symbol} {L : List ℕ}

def rows (A : Table) (x y : ℕ) : Word := (List.range' x (y-x)).map (records A)

def roots (A : Table) (u x y : ℕ) :=
  (List.range' x (y-x)).filter (fun i => decide (Direct A u i))

theorem rows_length (A : Table) (x y : ℕ) : (rows A x y).length = y-x := by
  simp [rows]

theorem rows_cons (a : x < y) : rows A x y = records A x :: rows A (x+1) y := by
  rw [rows,rows,show y-x=y-(x+1)+1 by omega,List.range'_succ,List.map_cons]

theorem rows_split (A : Table) (a : x ≤ y) (b : y ≤ v) : rows A x v = rows A x y ++ rows A y v := by
  unfold rows
  rw [show v-x=y-x+(v-y) by omega,← List.range'_append,one_mul,Nat.add_sub_of_le a,List.map_append]

theorem rows_take (a : x < y) (b : y ≤ A.n) :
    (after A x).take (y-(x+1)) = rows A (x+1) y := by
  refine List.ext_getElem (by rw [List.length_take,rows_length,after_len];omega) ?_
  intro i _ _
  rw [List.getElem_take,real]
  simp [rows]

theorem roots_mem : i ∈ roots A u x y ↔ x ≤ i ∧ i < y ∧ Direct A u i := by
  rw [roots,List.mem_filter,List.mem_range'_1,decide_eq_true_eq, and_assoc]
  exact and_congr_right fun a => and_congr_left fun _ => by omega

theorem roots_sorted (A : Table) (u x y : ℕ) : (roots A u x y).Pairwise (· < ·) :=
  (List.pairwise_lt_range' 1).filter _

theorem roots_first (p : Direct A u i) (b : i < v) :
    roots A u i v = i :: roots A u (i+1) v := by
  rw [roots,roots,show v-i=v-(i+1)+1 by omega,List.range'_succ,List.filter_cons,if_pos (decide_eq_true p)]

theorem roots_start (p : RootRange A s u v) (b : u+1 < v) :
    roots A u (u+1) v = (u+1) :: roots A u (u+2) v :=
  roots_first ⟨(p.span _).mpr ⟨Nat.lt_succ_self _,b⟩,fun ⦃_⦄ t => Nat.lt_succ_iff.mp t.left⟩ b

theorem rows_internal (p : RootRange A s x y) : ∀ a ∈ rows A (x+1) y, s < a := by
  intro a l
  obtain ⟨i,t,rfl⟩ := List.mem_map.mp l
  have := List.mem_range'_1.mp t
  rw [← p.starts]
  exact record_above_root ((p.span i).mpr (by omega))

theorem rows_exit (o : A.Ordered) (p : RootRange A s x y) {a : Symbol} {W : Word}
    (l : rows A y v = a :: W) : a ≤ s := by
  have b : y < v := by have := rows_length A y v;rw [l,List.length_cons] at this;omega
  rw [rows_cons b] at l
  rw [← (List.cons.inj l).1,← p.starts]
  apply record_before o p.nonempty
  intro i h t
  by_contra! r
  have z : A.BelowCol x y := by
    rcases r.eq_or_lt with rfl|r
    · exact ⟨_,t⟩
    exact ((p.span _).mpr ⟨r,Table.lt t⟩).trans ⟨_,t⟩
  exact lt_irrefl y ((p.span _).mp z).2

/-- `i` 是未读区间的首位。每次删掉一棵完整底树，直到恰好读空。 -/
inductive Partition (A : Table) (u v : ℕ) : ℕ → List ℕ → Prop where
  | nil : Partition A u v v []
  | cons {i j : ℕ} {L : List ℕ} : Direct A u i → RootRange A (records A i) i j →
      Partition A u v j L → Partition A u v i (i::L)

theorem Partition.bound (p : Partition A u v i L) : i ≤ v := by
  induction p with
  | nil => exact le_rfl
  | cons _ r _ ih => exact r.nonempty.le.trans ih

theorem Partition.list (p : Partition A u v i L) : roots A u i v = L := by
  induction p with
  | nil => simp [roots]
  | @cons i j L t r a ih =>
    rw [roots_first t (r.nonempty.trans_le a.bound),← ih]
    apply congrArg (List.cons _)
    apply List.Pairwise.eq_of_mem_iff (roots_sorted _ _ _ _) (roots_sorted _ _ _ _)
    intro k;rw [roots_mem,roots_mem]
    refine ⟨fun ⟨b,c,d⟩ => ⟨le_of_not_gt fun z => ?_,c,d⟩,fun ⟨b,c,d⟩ => ⟨r.nonempty.trans_le b,c,d⟩⟩
    exact t.1.left.not_ge (d.2 ((r.span _).mpr ⟨b,z⟩))

theorem find_root (o : A.Ordered) (p : RootRange A s u v) (k : u < i) (b : i < v) :
    ∃ j ≤ v, RootRange A (records A i) i j := by
  have n : ∃ j, i < j ∧ ¬ A.BelowCol i j := by
    refine ⟨v,b,fun e => ?_⟩
    exact lt_irrefl v ((p.span _).mp (((p.span _).mpr ⟨k,b⟩).trans e)).2
  let j := Nat.find n
  obtain ⟨l,w⟩ := Nat.find_spec n
  have e : j ≤ v := Nat.find_min' n ⟨b,fun y =>
    lt_irrefl v ((p.span _).mp (((p.span _).mpr ⟨k,b⟩).trans y)).2⟩
  exact ⟨j,e,rfl,l,e.trans p.bound,fun t => ⟨fun h => ⟨h.left,lt_of_not_ge fun y =>
    w (interval o (.inr h) l y)⟩,fun ⟨a,c⟩ => byContradiction fun f => c.not_ge (Nat.find_min' n ⟨a,f⟩)⟩⟩

theorem partition_aux (o : A.Ordered) (p : RootRange A s u v) (l : u < i) (b : i ≤ v)
    (first : i < v → Direct A u i) : Partition A u v i (roots A u i v) := by
  suffices ∀ n, v ≤ i+n → Partition A u v i (roots A u i v) from this v (by omega)
  intro n
  induction n generalizing i with
  | zero =>
    intro t
    obtain rfl : i = v := by omega
    rw [Partition.nil.list];exact .nil
  | succ n ih =>
    intro t
    rcases b.eq_or_lt with rfl|b
    · rw [Partition.nil.list];exact .nil
    obtain ⟨j,e,a⟩ := find_root o p l b
    have k := a.nonempty
    have f := first b
    have h : j < v → Direct A u j := by
      intro c
      refine ⟨(p.span _).mpr ⟨l.trans k,c⟩,fun ⦃r⦄ y => le_of_not_gt fun z => ?_⟩
      have m : A.BelowCol i j := by
        rcases lt_trichotomy r i with m|rfl|m
        · exact ((f.2 (interval o (.inr y) m k.le)).not_gt z).elim
        · exact y
        exact ((a.span _).mpr ⟨m,y.left⟩).trans y
      exact lt_irrefl j ((a.span _).mp m).2
    have m := Partition.cons f a (ih (l.trans k) e h (by omega))
    rw [m.list];exact m

theorem partition (o : A.Ordered) (p : RootRange A s u v) :
    Partition A u v (u+1) (roots A u (u+1) v) :=
  partition_aux o p (Nat.lt_succ_self _) p.nonempty fun b =>
    ⟨(p.span _).mpr ⟨Nat.lt_succ_self _,b⟩,fun ⦃_⦄ t => Nat.lt_succ_iff.mp t.left⟩
end
end R5Z.Fee.Pieces.Forest
