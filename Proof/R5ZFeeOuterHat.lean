import R5ZJoint
import Mathlib.Data.List.Lex
/-! §§11.2, 11.4. 在 Y 相对数字上扫描完整弱区、截首段、末降、吸收、取根实头。
每个词省去共同的首数 4。空列表表示最小实头，空双裸词另用 none。 -/
set_option autoImplicit false
namespace R5Z.Outer.Y
abbrev Word := List ℕ

/-- `rev` 是已经读过的倒序前段，`weak` 是尚未退出的普通片的挂点，0 表示没有。 -/
structure State where
  rev : Word
  weak : ℕ

def initial : State := ⟨[4,2,1],0⟩

def owner (x : ℕ) (t : Word) := t.foldr (fun y r => if y < x then y else r) 0

theorem owner_cons {x y : ℕ} {t : Word} : owner x (y :: t) = if y < x then y else owner x t := rfl

def hidden (c : State) (x : ℕ) := 0 < c.weak ∧ c.weak < x
instance (c : State) (x : ℕ) : Decidable (hidden c x) := by unfold hidden;infer_instance

def delta (c : State) (x : ℕ) := if hidden c x then 0 else x - owner x c.rev

def advance (c : State) (x : ℕ) : State :=
  ⟨x :: c.rev,if hidden c x then c.weak else if delta c x = 1 then x-1 else 0⟩

noncomputable def good (c : State) : Word → Prop
  | [] => True
  | x :: t => 7 < x ∧ delta c x ≠ 2 ∧ (t = [] → delta c x ≠ 3) ∧ good (advance c x) t

def Candidate (v : Word) := v ≠ [] ∧ good initial v

/-- 用右折叠保留末位标志，真正读数仍从左到右传状态。 -/
def walk {α : Type} (nil : α) (last : State → ℕ → α) (keep : ℕ → α → α)
    (c : State) (w : Word) : α :=
  (w.foldr (fun x (r : Bool × (State → α)) =>
    (false, fun s => if r.1 then last s x else keep x (r.2 (advance s x))))
    (true,fun _ => nil)).2 c

def star := walk false (fun c x => delta c x == 3) (fun _ r => r)
def hat := walk [] (fun c x => [if delta c x = 3 then x-1 else x]) List.cons

variable {x y : ℕ} {c : State} {v t : Word}

@[simp] theorem star_nil : star c [] = false := rfl
@[simp] theorem star_one : star c [x] = (delta c x == 3) := rfl
@[simp] theorem star_cons : star c (x::y::t) = star (advance c x) (y::t) := rfl
@[simp] theorem hat_nil : hat c [] = [] := rfl
@[simp] theorem hat_one : hat c [x] = [if delta c x = 3 then x-1 else x] := rfl
@[simp] theorem hat_cons : hat c (x::y::t) = x :: hat (advance c x) (y::t) := rfl

theorem owner_lower (w : Word) (h : owner x w < y) (l : y ≤ x) : owner y w = owner x w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [owner_cons] at h ⊢
    rw [owner_cons]
    split at h <;> split <;> omega

/-- 可见差三降为可见差二，保持实际的最后一个较小数。 -/
theorem lower_three (h : delta c x = 3) :
    owner (x-1) c.rev = owner x c.rev ∧ delta c (x-1) = 2 := by
  unfold delta at h ⊢
  split at h
  · contradiction
  next n =>
    have a := owner_lower c.rev (x:=x) (y:=x-1) (by omega) (by omega)
    refine ⟨a,?_⟩
    have e : ¬ hidden c (x-1) := fun y => n ⟨y.1,y.2.trans_le (by omega)⟩
    rw [if_neg e,a];omega

theorem no_star (h : good c v) : star c v = false ∧ hat c v = v := by
  induction v generalizing c with
  | nil => exact ⟨rfl,rfl⟩
  | cons x t ih =>
    rw [good] at h
    cases t with
    | nil => simp [h.2.2.1 rfl]
    | cons y t =>
      obtain ⟨e,k⟩ := ih h.2.2.2
      rw [star_cons,hat_cons,e,k];exact ⟨rfl,rfl⟩

theorem cons_le : (y::v : Word) ≤ (x::t : Word) ↔ y < x ∨ y=x ∧ v ≤ t := by
  rw [← not_lt,List.cons_lt_cons_iff,← not_lt (a:=t) (b:=v)]
  rcases lt_trichotomy x y with h|rfl|h
  · simp [h,h.not_gt,h.ne']
  · simp
  simp [h,h.not_gt,h.ne']

theorem hat_ge (h : good c v) (l : v ≤ t) : v ≤ hat c t := by
  induction t generalizing c v with
  | nil => exact l
  | cons x t ih =>
    cases v with
    | nil => exact le_of_not_gt (List.not_lt_nil _)
    | cons y v =>
      rw [good] at h
      rw [cons_le] at l
      cases t with
      | nil =>
        rw [hat_one,cons_le]
        split
        · next a =>
          have n := h.2.1
          have z : y ≠ x-1 := fun e => n (e.symm ▸ (lower_three a).2)
          left
          rcases l with b|⟨rfl,b⟩
          · omega
          exact (h.2.2.1 (le_antisymm b (le_of_not_gt (List.not_lt_nil _))) a).elim
        exact l
      | cons z t =>
        rw [hat_cons,cons_le]
        exact l.imp_right fun ⟨e,b⟩ => ⟨e,ih (e ▸ h.2.2.2) b⟩

theorem cut_ge {ok : ℕ → Bool} (a : ∀ x, 7 < x → ok x = true)
    (h : good c v) (l : v ≤ t) : v ≤ t.takeWhile ok := by
  induction t generalizing c v with
  | nil => exact l
  | cons x t ih =>
    cases v with
    | nil => exact le_of_not_gt (List.not_lt_nil _)
    | cons y v =>
      rw [good] at h
      rw [cons_le] at l
      have b : 7 < x := h.1.trans_le (l.elim le_of_lt fun e => e.1.le)
      rw [List.takeWhile_cons_of_pos (a _ b),cons_le]
      exact l.imp_right fun ⟨e,b⟩ => ⟨e,ih h.2.2.2 b⟩

/-- `rest` 是后续 7 块降回 4 后的字母，仍略去共同首数 4。 -/
def encode (u : Word) (rest : List Word) : List Word :=
  let high := u.takeWhile (· != 7)
  let h := hat initial high
  if high = [] then rest else
  match rest with
  | [] => [h]
  | a :: r => if h < a then a :: r else h :: a :: r

def first (u : Word) (rest : List Word) : Option Word :=
  (encode u rest).head?.map (fun a => a.takeWhile (· > 6))

theorem first_ge (h : Candidate v) (l : v ≤ t) (rest : List Word) :
    ∃ w, first t rest = some w ∧ v ≤ w := by
  have b := cut_ge (ok:=(· != 7)) (fun _ x => by simp [x.ne']) h.2 l
  have n : t.takeWhile (· != 7) ≠ [] := fun e => h.1
    (le_antisymm (b.trans_eq e) (le_of_not_gt (List.not_lt_nil _)))
  have y := hat_ge h.2 b
  have m := fun {a : Word} (r : v ≤ a) => cut_ge (ok:=(· > 6)) (fun _ x => by simp;omega) h.2 r
  unfold first encode
  simp only [if_neg n]
  cases rest with
  | nil => exact ⟨_,rfl,m y⟩
  | cons a r =>
    simp only
    split
    · next k => exact ⟨_,rfl,m (y.trans k.le)⟩
    exact ⟨_,rfl,m y⟩

end R5Z.Outer.Y
