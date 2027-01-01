import R5ZBTHistory

/-! 真实最高额来自第一件非早价。这里只用价的相对键，早价测试看所有外号。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS Scan Closure

abbrev Slot := (Bool × ℕ) × Key

def duo : List Slot := [((true,0),Tree.empty),((true,0),Tree.empty)]

def pureFee (j : ℕ) : Key := Tree.node (List.replicate j duo)

def floorFee (j p : ℕ) : Key := Tree.node (List.replicate j duo ++
  [[((true,0),Tree.empty),((false,p),Tree.empty)]])

def degree (h : Key) := (h.cols.takeWhile fun c => decide (c = duo)).length

def positivePure (h : Key) := decide (h ≠ Tree.empty ∧ h = pureFee (degree h))

/-- 每个外号从 p 起升一位。价不动当且仅当没有用到这些号。 -/
def early (p : ℕ) (h : Key) : Bool := decide (kappa p 1 1 h = h)

def unpaidTail : List Key → Bool
  | [] => false
  | [h] => !positivePure h
  | _ => true

def fine (p : ℕ) (s : List Key) : Bool :=
  match s.dropWhile (early p) with
  | [] => false
  | a :: t => if a = floorFee (degree a) p then unpaidTail t else true

theorem no_fine {p : ℕ} {s : List Key} (h : Early p s) : fine p s = false := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨H,rfl⟩ := h a List.mem_cons_self
    have e : early p (relKey p H) = true := decide_eq_true (kappa_fix _ _ _ _ le_rfl _)
    rw [fine,List.dropWhile_cons,if_pos e]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

def unpaid (c : Row Key) (i : ℕ) : Bool :=
  match c[i]? with
  | none => false
  | some (p,_) => fine p (cutQuery (keys c) (i+1))

def mark (c : Row Key) := (List.range c.length).find? (unpaid c)

def due (c : Row Key) (i : ℕ) := cutQuery (keys c) (i+1)

theorem mark_spec {c : Row Key} {i : ℕ} (m : mark c = some i) :
    i < c.length ∧ unpaid c i = true := by
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some m),List.find?_some m⟩

theorem mark_after_bill {p : ℕ} {s : List Key} (h : Early p s) (r : Row Key)
    {j : ℕ} (m : mark (bill p s ++ r) = some j) : s.length ≤ j := by
  by_contra! lt
  have v := (mark_spec m).2
  rw [unpaid,List.getElem?_append_left (by simpa [bill] using lt),
    show (bill p s)[j]? = some (p,s[j]) by simp [bill,lt]] at v
  change fine p (cutQuery (keys (bill p s ++ r)) (j+1)) = true at v
  rw [cutQuery,keys_append,keys_bill,List.take_append_of_le_length lt] at v
  have e : Early p (nu (s.take (j+1))) := by
    intro k hk
    exact h k (List.mem_of_mem_take ((Closure.nu_sublist _).subset hk))
  rw [no_fine e] at v
  contradiction

theorem due_rest {c : Row Key} {i : ℕ} (m : mark c = some i) :
    rest c (due c i) = c.drop (i+1) := by
  have e : pos c (due c i) = i+1 := by
    apply cursor_unique (cutQuery_noninc _ _) (by rw [keys_length]; exact (mark_spec m).1) le_rfl
    exact fun h => cutQuery_lt_succ _ h
  rw [rest,e]

/-- 降低末件 L 不动余槽数，故长度条件同时涵盖完整及最低回复。 -/
theorem next_rest_shorter {c : Row Key} {i : ℕ} (_m : mark c = some i) {p : ℕ}
    (h : Early p (due c i)) {r : Row Key} (len : r.length = (rest c (due c i)).length)
    {j : ℕ} (n : mark (bill p (due c i) ++ r) = some j) :
    (rest (bill p (due c i) ++ r) (due (bill p (due c i) ++ r) j)).length <
      (rest c (due c i)).length := by
  have a := mark_after_bill h r n
  have b := (mark_spec n).1
  rw [due_rest n,List.length_drop,List.length_append,bill,List.length_map]
  rw [List.length_append,bill,List.length_map] at b
  omega

theorem due_early {p i : ℕ} (c : Column) : Early p (due (priceRow p c) i) := by
  intro k hk
  exact earlyKeys p c k (List.mem_of_mem_take ((Closure.nu_sublist _).subset hk))

/-- 保护口的列内测试。外部另查全早、超过两裸与跳过首次纯口。 -/
def port (c : Row Key) (t : List Key) : Bool :=
  if hit c t then false else
  match g c t with
  | none => true
  | some p => fine p t

/-- (6.8) 的同步动作只在严格较高的额上传递。 -/
theorem port_match (c z : Row Key) {s t : List Key} (hs : Noninc s) (ht : Noninc t)
    (h : s < t) (he : rest z s = rest c s) : port z t = port c t := by
  let b := bill 0 s
  have hb : amount b = s := by rw [amount,keys_bill,nu_of_noninc hs]
  have a := (past_rebase z b ht (hb.le.trans_lt h)).1
  have a' := (past_rebase c b ht (hb.le.trans_lt h)).1
  rw [hb,he] at a
  rw [hb] at a'
  have e := a.symm.trans a'
  simp only [port,g,e,rest_match c z hs ht h.le he]

theorem no_port_reply (p : ℕ) (c : Row Key) {s : List Key} (hs : Noninc s) :
    port (reply p c s) s = false := by
  have u := hit_amount (bill p s) (rest c s)
  rw [amount,keys_bill,nu_of_noninc hs] at u
  rw [port,reply,if_pos u]

end R5Z.BT
