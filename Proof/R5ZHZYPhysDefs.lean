import R5ZFullPairRankNative

/-! HZY 整数篇 §3.1。`m` 为允许的双宿主数，`b` 为满额后的裸尾上限。 -/
set_option autoImplicit false
namespace R5ZHZYPhys
open BTBMS BTBMS.Scan BTBMS.Closure

def S (j : ℕ) : Forest := .node [[(j,.empty),(j,.empty)]]

def cap : Key := .node [[((true,0),.empty),((true,0),.empty)]]

def letters (j : ℕ) (C : Column) : List Key := C.map fun x => relKey j x.2

/-- 从左向右计数，剩余配额为零时只许长度不超过 b 的裸尾。 -/
noncomputable def Fits (m b : ℕ) : List Key → Prop
  | [] => True
  | x :: xs => if m = 0 then x = .empty ∧ xs.length < b ∧ (∀ y ∈ xs, y = .empty)
    else x ≤ cap ∧ Fits (if x = cap then m-1 else m) b xs

abbrev All (m b a : ℕ) (E : Forest) :=
  spxAll (fun j C => Fits m b (letters j C)) a E

def First (E : Forest) : Prop := ∀ (c : ColAddr) (C : Column), E.colAt c = some C →
  ∀ x ∈ C, x.2 ≠ .empty → ∃ rest, x.2.cols.head? = some ((c.num 0, .empty) :: rest)

def P (m b : ℕ) (E : Forest) : Prop := First E ∧ All m b 0 E
end R5ZHZYPhys
