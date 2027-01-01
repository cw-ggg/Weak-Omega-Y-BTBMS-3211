/-! (3.3) 的高叶计价。低项是完整旧普通尾的幂指数，所有高名位于它们之上。
`Code` 单独折叠单项高叶。`Layer` 用首棵树和余片递归表示有序森林。 -/
set_option autoImplicit false
namespace R5Z.Charge
variable {α β : Type}

inductive Layer (α : Type) where
  | low (tail : List α)
  | tree (h : Nat) (children rest : Layer α)

inductive Code (α : Type) where
  | low (tail : List α)
  | atom (h : Nat)
  | plus (exponent rest : Code α)

/-- 在非增的指数列中，最高的高名由最左一条链给出。 -/
noncomputable def top : Code α → Option Nat :=
  Code.rec (motive := fun _ => Option Nat) (fun _ => none) some (fun _ _ i _ => i)

/-- 折叠 ω^ε = ε。 -/
def put : Code α → Code α → Code α
  | .atom h, .low [] => .atom h
  | e, v => .plus e v

/-- 已知孩子头不高于母头。只有同头非单叶的首指数会吸收母头。 -/
noncomputable def absorbs (h : Nat) : Code α → Bool
  | .plus (.plus e _) _ => top e == some h
  | _ => false

noncomputable def charge (h : Nat) (v : Code α) : Code α :=
  if absorbs h v then v else put (.atom h) v

noncomputable def pack : Layer α → Code α :=
  Layer.rec (motive := fun _ => Code α) Code.low (fun h _ _ u v => put (charge h u) v)

/-- 同时给出原片和删去单个首叶之后的片。 -/
noncomputable def splitRead : Code α → Layer α × Layer α :=
  Code.rec (motive := fun _ => Layer α × Layer α)
    (fun v => (.low v, .low v)) (fun h => (.tree h (.low []) (.low []), .low []))
    (fun e _ a b =>
      let u := Layer.tree ((top e).getD 0) a.2 b.1
      (u, match e with | .atom _ => b.1 | _ => u))

noncomputable def read (e : Code α) := (splitRead e).1
noncomputable def inside (e : Code α) := (splitRead e).2

@[simp] theorem pack_tree (h : Nat) (u v : Layer α) :
    pack (.tree h u v) = put (charge h (pack u)) (pack v) := rfl

@[simp] theorem top_put (e v : Code α) : top (put e v) = top e := by
  cases e <;> cases v <;> try rfl
  rename_i l
  cases l <;> rfl

@[simp] theorem top_charge (h : Nat) (v : Code α) : top (charge h v) = some h := by
  unfold charge
  split
  · next a =>
    unfold absorbs at a
    split at a
    · exact eq_of_beq a
    contradiction
  rw [top_put]; rfl

@[simp] theorem read_put (e v : Code α) :
    read (put e v) = .tree ((top e).getD 0) (inside e) (read v) := by
  cases e <;> cases v <;> try rfl
  rename_i l
  cases l <;> rfl

@[simp] theorem inside_charge (h : Nat) (v : Code α) : inside (charge h v) = read v := by
  unfold charge
  split
  · next a => unfold absorbs at a; split at a <;> first | rfl | contradiction
  cases v with
  | low t => cases t <;> rfl
  | atom | plus => rfl

@[simp] theorem read_pack (t : Layer α) : read (pack t) = t := by
  induction t with
  | low => rfl
  | tree h u v iu iv => simp only [pack_tree,read_put,top_charge,Option.getD_some,inside_charge,iu,iv]

end R5Z.Charge
