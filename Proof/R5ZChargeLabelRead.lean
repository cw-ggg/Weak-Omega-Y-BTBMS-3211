import R5ZChargeLabelWrite

/-! 逆读所用的最大叶、首项删除、低尾与整数支撑。 -/
set_option autoImplicit false
namespace R5Z.ChargeLabel
open Cantor Cantor.Form
open Cantor.Small (Label score increase epsilon)
open Ordinal hiding zero
open scoped Ordinal
variable {m i j n : ℕ} {a e t : Term} {x y : Label} {u v : Layer}

/-- `top(-1)` 的可执行形式，`none` 对应 −1。 -/
def highestAt (n : ℕ) (a : Term) : Option ℕ :=
  match ((Cantor.Table.collect n a).map Nat.succ).foldl max 0 with
  | 0 => none
  | i+1 => some i

noncomputable def highest (a : Term) := highestAt (height a) a

theorem maximum (p : Normal score a) (h : first a = some i) :
    i ∈ leaves a ∧ ∀ j ∈ leaves a, j ≤ i := by
  refine ⟨first_mem h,fun j z => ?_⟩
  obtain ⟨k,w,b⟩ := greatest p z
  obtain rfl := Option.some.inj (h.symm.trans w)
  exact increase.le_iff_le.mp b

theorem fold_max {α : Type} [LinearOrder α] {z k : α} {xs : List α}
    (le : z ≤ k) (h : k ∈ xs) (q : ∀ j ∈ xs, j ≤ k) : xs.foldl max z = k := by
  have aux (ys : List α) (w : ∀ j ∈ ys, j ≤ k) : ys.foldl max k = k := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      rw [List.foldl_cons,max_eq_left (w _ List.mem_cons_self)]
      exact ih (fun j b => w _ (List.mem_cons_of_mem _ b))
  induction xs generalizing z with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.foldl_cons]
    have b := fun j (r : j ∈ xs) => q _ (List.mem_cons_of_mem _ r)
    rcases List.mem_cons.mp h with rfl|h
    · rw [max_eq_right le]; exact aux _ b
    exact ih (max_le le (q _ List.mem_cons_self)) h b

theorem highestAt_eq (p : Normal score a) (w : depth a ≤ n) : highestAt n a = first a := by
  rw [highestAt,Cantor.Table.collect_eq w]
  cases z : first a with
  | none =>
    have e : leaves a = [] := by
      by_contra ne
      obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨k,g,_⟩ := greatest p m
      rw [z] at g;contradiction
    rw [e];rfl
  | some i =>
    obtain ⟨w,b⟩ := maximum p z
    rw [fold_max (k:=i+1) (z:=0) (xs:=(leaves a).map Nat.succ) (Nat.zero_le _)
      (List.mem_map_of_mem w) (List.forall_mem_map.mpr (fun j k => Nat.succ_le_succ (b j k)))]

theorem highest_eq (p : Normal score a) : highest a = first a := highestAt_eq p (height_eq _).le

def erase (i : ℕ) : Term → Term
  | atom j => if j == i then zero else atom j
  | more (atom j) t => if j == i then t else more (atom j) t
  | t => t

def remove (i : ℕ) : List Term → List Term
  | atom j :: ts => if j == i then ts else atom j :: ts
  | ts => ts

theorem erase_eq (f : first a = some i) : erase i a = strip a := by
  cases a with
  | zero => contradiction
  | atom j => obtain rfl : j = i := Option.some.inj f; simp [erase,strip]
  | more e t => cases e with
    | zero | more => rfl
    | atom j => obtain rfl : j = i := Option.some.inj f; simp [erase,strip]

theorem erase_number (p : Normal score a) : erase i a = number (remove i (parts a)) := by
  have r := p.rebuild
  cases p with
  | empty => rfl
  | leaf => simp [erase,parts,remove];split <;> rfl
  | @add e t _ q _ _ =>
    cases e with
    | zero | more => exact r.symm
    | atom j =>
      change _ = number (remove i (atom j :: parts t))
      rw [remove,erase]
      split
      · exact q.rebuild.symm
      exact r.symm

theorem prefix_first (p : Normal score x.term) (b : val score x.term < score (i+1)) :
    first (prefixName i x).term = some i := by
  obtain ⟨h,w⟩ := prefix_spec i p
  obtain ⟨j,e,l⟩ := h.find (epsilon i) (le_self_add.trans_eq w.symm)
  have g : IsPrincipal (· + ·) (score (i+1)) := (epsilon _) ▸ isPrincipal_add_omega0_opow _
  have hi := (low_iff h).mpr (w.trans_lt (g (increase (Nat.lt_succ_self _)) b)) j (first_mem e)
  exact e.trans (congrArg some (le_antisymm (Nat.le_of_lt_succ hi) (increase.le_iff_le.mp l)))

theorem prefix_erase (p : Normal score x.term) (b : val score x.term < score (i+1)) :
    erase i (prefixName i x).term = x.term := by
  have f := prefix_first p b
  obtain ⟨h,w⟩ := prefix_spec i p
  obtain ⟨q,z⟩ := divide h
  rw [price,f,Option.map_some,Option.getD_some] at z
  rw [erase_eq f]
  exact q.unique (fun _ _ _ k => increase.injective k) p (add_left_cancel (z.trans w))

theorem leaves_put (e t : Term) : leaves (put e t) = leaves e ++ leaves t := by
  cases e <;> cases t <;> rfl

theorem prefix_member (p : Normal score x.term) (b : val score x.term < score (i+1)) :
    j ∈ leaves (prefixName i x).term ↔ j = i ∨ j ∈ leaves x.term := by
  have k := first_mem (prefix_first p b)
  rw [prefix_eq _ p] at k ⊢
  split
  · next h =>
    rw [if_pos h] at k
    exact ⟨.inr,fun r => r.elim (fun e => e.symm ▸ k) id⟩
  rw [leaves_put];exact List.mem_cons

noncomputable def oldLeaves : Layer → List ℕ
  | .low l => Cantor.Table.collect (height (number l)) (number l)
  | .tree _ u v => oldLeaves u ++ oldLeaves v

theorem Valid.support (p : Valid m u) (j : ℕ) :
    j ∈ leaves (promote m u).term ↔ j ∈ oldLeaves u ∨ ∃ i ∈ Charge.trace u, j = m+i := by
  induction p with
  | @low l _ _ =>
    rw [promote,oldLeaves,Cantor.Table.collect_eq (height_eq _).le]
    change _ ↔ _ ∨ ∃ i ∈ ([] : List ℕ), _
    simp [sized]
  | @tree i u v pu _ c _ iu iv =>
    have b : val score (promote m u).term < score (m+i+1) :=
      pu.spec.2.1.trans_lt (pu.bound (i:=i+1) (fun j k => Nat.lt_succ_of_le (c j k)))
    rw [tree_eq,leaves_put,List.mem_append,prefix_member pu.spec.1 b,iu,iv,oldLeaves]
    change _ ↔ _ ∨ ∃ k ∈ i :: (Charge.trace u ++ Charge.trace v), _
    simp only [List.mem_append,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    simp only [or_assoc,or_left_comm]

theorem Valid.old (p : Valid m u) : ∀ j ∈ oldLeaves u, j < m := by
  induction p with
  | low _ b => rw [oldLeaves,Cantor.Table.collect_eq (height_eq _).le];exact b
  | tree _ _ _ _ iu iv => rw [oldLeaves,List.forall_mem_append];exact ⟨iu,iv⟩

theorem Valid.high (p : Valid m u) (i : ℕ) :
    m+i ∈ leaves (write m u).term ↔ i ∈ Charge.trace u := by
  rw [p.written,p.support]
  exact ⟨fun h => h.elim (fun b => ((p.old _ b).not_ge (Nat.le_add_right _ _)).elim)
    (fun ⟨j,k,e⟩ => (Nat.add_left_cancel e).symm ▸ k),fun b => .inr ⟨i,b,rfl⟩⟩

theorem Valid.low_members (p : Valid m u) (k : j < m) :
    j ∈ leaves (write m u).term ↔ j ∈ oldLeaves u := by
  rw [p.written,p.support]
  exact ⟨fun h => h.elim id (fun ⟨_,_,e⟩ => (k.not_ge (e.symm ▸ Nat.le_add_right _ _)).elim),.inl⟩

/-- `parts` 的首个指数与余列。单个 ε 原子也要进入一次循环。 -/
def front : Term → Option (Term × Term)
  | zero => none
  | atom j => some (atom j,zero)
  | more e t => some (e,t)

theorem front_put (e t : Term) : front (put e t) = some (e,t) := by
  cases e <;> cases t <;> rfl

def readStep (m fuel : ℕ) (prev : Term → Layer) (a : Term) : Layer :=
  match front a with
  | none => .low []
  | some (e,t) =>
    match highestAt fuel e with
    | some j => if m ≤ j then .tree (j-m) (prev (erase j e)) (prev t)
                else .low (unroll fuel a)
    | none => .low (unroll fuel a)

def readAt (m : ℕ) : ℕ → Term → Layer :=
  Nat.rec (motive:=fun _ => Term → Layer) (fun _ => .low []) (fun k => readStep m (k+1))

def read (m : ℕ) (x : Label) := readAt m x.budget x.term

theorem read_next (m n : ℕ) (a : Term) : readAt m (n+1) a = readStep m (n+1) (readAt m n) a := rfl

theorem read_low (d : depth a ≤ n+1) (p : Normal score a) (b : ∀ j ∈ leaves a, j < m) :
    readAt m (n+1) a = .low (parts a) := by
  rw [read_next,readStep]
  have stop {e : Term} (w : depth e ≤ n+1) (h : Normal score e) (le : ∀ j ∈ leaves e, j < m) :
      ∀ j, highestAt (n+1) e = some j → ¬m ≤ j := by
    rw [highestAt_eq h w]; exact fun j eq => (le _ (first_mem eq)).not_ge
  cases p with
  | empty => rfl
  | @leaf j f =>
    have lt := b j (List.mem_singleton_self _)
    simp only [front,highestAt_eq (Normal.leaf f) d,show first (atom j) = some j from rfl,
      if_neg lt.not_ge,unroll_eq d]
  | @add e t h _ _ _ =>
    simp only [front,unroll_eq d]
    split
    · next j eq => rw [if_neg (stop ((subdepth (a:=more e t) List.mem_cons_self).trans d) h (fun k r => b k (List.mem_append_left _ r)) _ eq)]
    rfl

def Enough (n : ℕ) (a : Term) := depth a ≤ n ∨ a = zero

theorem Enough.next (b : Enough (n+1) a) : depth a ≤ n+1 := by
  rcases b with d|rfl
  · exact d
  exact Nat.succ_le_succ (Nat.zero_le _)

theorem read_high (w : Enough (n+1) (put e t)) (p : Normal score e) (h : first e = some (m+i)) :
    readAt m (n+1) (put e t) = .tree i (readAt m n (strip e)) (readAt m n t) := by
  rw [read_next,readStep,front_put]
  have d : depth e ≤ n+1 := (subdepth (a:=put e t) (by rw [parts_put];exact List.mem_cons_self)).trans w.next
  simp only [highestAt_eq p d,h,if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,erase_eq h]

theorem enough_children (w : Enough (n+1) (put e t)) : Enough n (strip e) ∧ Enough n t := by
  unfold put at w
  split at w
  · exact ⟨.inr rfl,.inr rfl⟩
  have b := strip_depth e
  rcases w with w|w
  · change max (depth e) (depth t) + 1 ≤ n+1 at w
    exact ⟨.inl (by omega),.inl (by omega)⟩
  contradiction

theorem Valid.read_promote (p : Valid m u) (b : Enough n (promote m u).term) :
    readAt m n (promote m u).term = u := by
  induction p generalizing n with
  | @low l p q =>
    rw [promote] at b ⊢
    change readAt m n (number l) = _
    cases n with
    | zero =>
      have z : number l = zero := b.resolve_left (depth_pos _).not_ge
      have e := parts_number l
      rw [z] at e
      rw [← e];rfl
    | succ => rw [read_low (a:=number l) b.next p q,parts_number]
  | @tree i u v pu _ c _ iu iv =>
    have h := (prefix_spec (m+i) pu.spec.1).1
    have bnd : val score (promote m u).term < score (m+i+1) :=
      pu.spec.2.1.trans_lt (pu.bound (i:=i+1) (fun j k => Nat.lt_succ_of_le (c j k)))
    have f := prefix_first pu.spec.1 bnd
    have g := prefix_erase pu.spec.1 bnd
    rw [erase_eq f] at g
    rw [tree_eq] at b ⊢
    cases n with
    | zero =>
      have z := b.resolve_left (depth_pos _).not_ge
      have w := congrArg parts z
      rw [parts_put] at w;contradiction
    | succ n =>
      obtain ⟨k,l⟩ := enough_children b
      rw [g] at k
      rw [read_high b h f,g,iu k,iv l]

theorem Valid.read_eq (p : Valid m u) (b : x.term = (write m u).term) : read m x = u := by
  rw [p.written] at b
  rw [read,b]
  exact p.read_promote (.inl (b ▸ x.bound))

theorem Valid.inverse (p : Valid m u) : read m (write m u) = u := p.read_eq rfl

end R5Z.ChargeLabel
