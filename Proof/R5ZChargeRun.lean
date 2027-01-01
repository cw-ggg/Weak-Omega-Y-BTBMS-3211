import R5ZChargeRead
/-! 可计算的计价与反读。整数界可以取任意大于等于输入树大小的数。 -/
set_option autoImplicit false
namespace R5Z.Charge
variable {α : Type}

def dropHead (h : Nat) : Layer α → Bool
  | .tree _ (.low []) _ => false
  | .tree i _ _ => i == h
  | .low _ => false

def packStep (f : Layer α → Code α) : Layer α → Code α
  | .low t => .low t
  | .tree h u v => put (if dropHead h u then f u else put (.atom h) (f u)) (f v)

def encode : Nat → Layer α → Code α :=
  Nat.rec (motive := fun _ => Layer α → Code α) (fun _ => .low []) (fun _ f => packStep f)

def readStep (f : Code α → Option Nat × Layer α × Layer α) :
    Code α → Option Nat × Layer α × Layer α
  | .low t => (none, .low t, .low t)
  | .atom h => (some h, .tree h (.low []) (.low []), .low [])
  | .plus e v =>
    let (i,_,x) := f e
    let (_,t,_) := f v
    let u := Layer.tree (i.getD 0) x t
    (i, u, match e with | .atom _ => t | _ => u)

def scan : Nat → Code α → Option Nat × Layer α × Layer α :=
  Nat.rec (motive := fun _ => Code α → Option Nat × Layer α × Layer α)
    (fun _ => (none,.low [],.low [])) (fun _ f => readStep f)

def decode (n : Nat) (c : Code α) := (scan n c).2.1

theorem charge_shape (h : Nat) (c : Code α) (w : c ≠ .low []) :
    ∃ e v, charge h c = .plus e v ∧ top e = some h := by
  unfold charge
  split
  · next a => unfold absorbs at a;split at a <;> first | exact ⟨_,_,rfl,eq_of_beq a⟩ | contradiction
  cases c with
  | low l => cases l with
    | nil => contradiction
    | cons => exact ⟨_,_,rfl,rfl⟩
  | atom | plus => exact ⟨.atom h,_,rfl,rfl⟩

theorem put_not_low (e v : Code α) : put e v ≠ .low [] := by
  cases e <;> cases v <;> try exact fun h => by contradiction
  rename_i t
  cases t <;> exact fun h => by contradiction

theorem dropHead_eq (h : Nat) (u : Layer α) : dropHead h u = absorbs h (pack u) := by
  cases u with
  | low => rfl
  | tree i t v =>
    by_cases z : t = .low []
    · subst t
      rw [pack_tree]
      change false = absorbs h (put (.atom i) (pack v))
      cases pack v with
      | low l => cases l <;> rfl
      | atom | plus => rfl
    have n : pack t ≠ .low [] := by
      intro w
      have e := congrArg read w
      rw [read_pack] at e
      exact z e
    obtain ⟨e,a,r,q⟩ := charge_shape i (pack t) n
    have l : dropHead h (.tree i t v) = (i == h) := by
      cases t with
      | low x => cases x with
        | nil => contradiction
        | cons => rfl
      | tree => rfl
    rw [l,pack_tree,r]
    change (i == h) = (top e == some h)
    rw [q];rfl

theorem encode_ok {n : Nat} {t : Layer α} (b : sizeOf t ≤ n) : encode n t = pack t := by
  induction t generalizing n with
  | low v => cases n with
    | zero => simp at b
    | succ => rfl
  | tree h u v iu iv =>
    simp only [Layer.tree.sizeOf_spec] at b
    cases n with
    | zero => omega
    | succ n =>
      change put (if dropHead h u then encode n u else put (.atom h) (encode n u)) (encode n v) = _
      rw [dropHead_eq,iu (by omega),iv (by omega),pack_tree]; rfl

theorem scan_ok {n : Nat} {c : Code α} (b : sizeOf c ≤ n) : scan n c = (top c, splitRead c) := by
  induction c generalizing n with
  | low | atom => cases n with
    | zero => simp at b
    | succ => rfl
  | plus e v ie iv =>
    simp only [Code.plus.sizeOf_spec] at b
    cases n with
    | zero => omega
    | succ n =>
      change readStep (scan n) (.plus e v) = _
      rw [readStep,ie (by omega),iv (by omega)];rfl

theorem decode_ok {n : Nat} {c : Code α} (b : sizeOf c ≤ n) : decode n c = read c := by
  rw [decode,scan_ok b];rfl

theorem size_put (e v : Code α) : sizeOf (put e v) ≤ 1 + sizeOf e + sizeOf v := by
  unfold put
  split
  · omega
  rw [Code.plus.sizeOf_spec]; exact Nat.le_refl _

theorem size_charge (h : Nat) (c : Code α) :
    sizeOf (charge h c) ≤ 2 + sizeOf h + sizeOf c := by
  unfold charge
  split
  · omega
  have b := size_put (.atom h) c
  rw [Code.atom.sizeOf_spec] at b
  omega

theorem size_pack (u : Layer α) : sizeOf (pack u) ≤ 3 * sizeOf u := by
  induction u with
  | low v =>
    change sizeOf (Code.low v) ≤ _
    rw [Code.low.sizeOf_spec,Layer.low.sizeOf_spec];omega
  | tree h u v iu iv =>
    rw [pack_tree,Layer.tree.sizeOf_spec]
    exact Nat.le_trans (size_put _ _) (by have := size_charge h (pack u);omega)

theorem decode_encode {n : Nat} {t : Layer α} (b : sizeOf t ≤ n) :
    decode (3 * n) (encode n t) = t := by
  rw [encode_ok b,decode_ok (Nat.le_trans (size_pack t) (Nat.mul_le_mul_left _ b)),read_pack]

theorem encode_decode {m n : Nat} {c : Code α} (ok : Reduced c) (a : sizeOf c ≤ n)
    (b : sizeOf (read c) ≤ m) : encode m (decode n c) = c := by
  rw [decode_ok a,encode_ok b,pack_read ok]

end R5Z.Charge
