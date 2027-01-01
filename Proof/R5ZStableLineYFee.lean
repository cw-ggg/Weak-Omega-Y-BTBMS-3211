import R5ZStableScanY
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZStableLineY
open R5ZStableScanY R5ZTipStruct

/-- 在连续双宿主后只接受单位串。双宿主本身也须无低孩子和普通值。 -/
def bare : YTree → Bool
  | .mk .dual (.mk [] []) => true
  | _ => false

def split : YPacket → Option (ℕ × ℕ)
  | .mk ks v =>
    let ds := ks.takeWhile bare
    if (ks.dropWhile bare).isEmpty ∧ v.all (· == 1) then some (ds.length,v.length) else none

theorem split_up (d n : ℕ) : split (up (d,n)) = some (d,n) := by
  have h : (List.replicate d (.mk .dual empty : YTree)).dropWhile bare = [] := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ,List.dropWhile_cons,if_pos (by rfl)]; exact ih
  have a := List.takeWhile_append_dropWhile (p:=bare) (l:=List.replicate d (.mk .dual empty : YTree))
  rw [h,List.append_nil] at a
  simp [split,up,a,h]

theorem uniform {X : Type} (xs : List X) (x : X) (h : ∀ y ∈ xs, y = x) :
    xs = List.replicate xs.length x := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [List.length_cons,List.replicate_succ,← ih (fun z m => h z (.tail _ m)),h y (.head _)]

theorem split_spec {p : YPacket} {u : ℕ × ℕ} (h : split p = some u) : p = up u := by
  cases p with
  | mk ks v =>
    rw [split] at h
    split at h
    next b =>
      obtain rfl := (Option.some.inj h).symm
      have a := List.isEmpty_iff.mp b.1
      have e := List.takeWhile_append_dropWhile (p:=bare) (l:=ks)
      rw [a,List.append_nil] at e
      rw [e,up]
      congr 1
      · apply uniform;intro t m
        have q := List.all_eq_true.mp (List.all_takeWhile (l:=ks) (p:=bare)) t (e.symm ▸ m)
        unfold bare at q;split at q <;> first | rfl | contradiction
      · exact uniform _ _ fun t m => eq_of_beq (List.all_eq_true.mp b.2 _ m)
    contradiction

/-- 同一双宿主数时，普通单位串严格低于最高偶头包 highest(1)。 -/
abbrev Key := Lex (ℕ × Lex (ℕ × ℕ))
def leaf (d n : ℕ) : Key := toLex (d,toLex (0,n))
def cap (d : ℕ) : Key := toLex (d,toLex (1,0))
def unit := leaf 0 0
def base := [unit,unit]

def add (xs ys : List Key) : List Key :=
  match ys with
  | [] => xs
  | y::_ => (xs.reverse.dropWhile (fun x => decide (x < y))).reverse ++ ys

def difference (xs ys : List Key) :=
  ys.drop (((xs.zip ys).takeWhile (fun t => decide (t.1 = t.2))).length)

def price : ℕ × YPacket → Option Key
  | (0,p) => (split p).map (fun u => leaf u.1 u.2)
  | _ => none

/-- 固定路径 [2]。父轴 L,B 不超过新轴尾。自由行取差额并在越过最高价时剪到首包。
    只在低行已经付清时返回，仍须进入高行循环的输入在此停止。 -/
def allocate (r : List (ℕ × YPacket)) : Option (List Key) := do
  let charge ← r.mapM price
  let target := add base charge
  let rem := difference base target
  let a ← rem.head?
  let D := (ofLex a).1 + if (ofLex (ofLex a).2).2 = 0 then 0 else 1
  let crossing := [cap (D-1)]
  let pay := if D = 0 then [unit] else
    if target < add base crossing then rem.take 1 else crossing
  if add base pay = target then some pay else none

theorem reduce_base {x : Key} (h : unit < x) (ys : List Key) : add base (x::ys) = x::ys := by
  simp [add,base,h]

theorem diff_base {x : Key} (h : unit < x) (ys : List Key) :
    difference base (x::ys) = x::ys := by simp [difference,base,h.ne]

theorem leaf_cap (d n : ℕ) : leaf d n < cap d := by
  simp [leaf,cap,Prod.Lex.lt_iff]

theorem unit_pos (d n : ℕ) : unit < leaf d (n+1) := by
  simp [unit,leaf,Prod.Lex.lt_iff];omega

theorem fee (d n : ℕ) : allocate [(0,up (d,n+1))] = some [leaf d (n+1)] := by
  have z := unit_pos d n
  have k := leaf_cap d (n+1)
  have l : [leaf d (n+1)] < [cap d] := List.cons_lt_cons_iff.mpr (.inl k)
  simp only [allocate,List.mapM_cons,List.mapM_nil,price,split_up,Option.map_some,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,reduce_base z,diff_base z,List.head?_cons]
  simp only [leaf,ofLex_toLex,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,List.take_succ_cons,List.take_zero]
  unfold leaf at l z k
  simp only [reduce_base (z.trans k),if_pos l,reduce_base z,if_true]

theorem no_fee : allocate [(0,empty)] = some [unit] := by decide +kernel
end R5ZStableLineY
