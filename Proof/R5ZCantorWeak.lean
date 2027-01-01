import R5ZCantorTop
/-! The two cuts of arithmetic.cpp. The one-block operations are separate arguments
so the calls can be checked independently of their implementations. -/
set_option autoImplicit false
namespace R5Z.Cantor.Weak
open R5ZCheck.Outer (chunks)
open Form
abbrev Word := List ℕ
abbrev Pack := Sized Word

def beforeDigit (n : ℕ) (w : Word) := w.takeWhile (fun i => i != n)
def suffix (n : ℕ) (w : Word) := w.dropWhile (fun i => i != n)

def down (b : Word) := 1 :: (suffix 3 b).map (· - 1)

def head (primitive : Word → Word) (b : Word) : Pack :=
  let a := beforeDigit 3 b
  if a.length = 1 then Sized.nil else Sized.single (primitive (1 :: a))

def thinStep (primitive : Word → Word) (prev : Word → Pack) (w : Word) :=
  normalize Ylt ((chunks 2 w).map (fun b => plus Ylt (head primitive b) (prev (down b))))

def thinAt (primitive : Word → Word) : ℕ → Word → Pack :=
  Nat.rec (motive:=fun _ => Word → Pack) (fun _ => Sized.nil) (fun _ => thinStep primitive)

def thinLog (primitive : Word → Word) (w : Word) := thinAt primitive w.length w

def exponent (primitive : Word → Word) (x : Word) : Pack :=
  let a := beforeDigit 2 x
  plus Ylt (if a.length = 1 then Sized.nil else Sized.single a) (thinLog primitive (1 :: suffix 2 x))

def cnf (primitive : Word → Word) (v : Word) := normalize Ylt ((chunks 1 v).map (exponent primitive))

def putBlock (strong : Word → Word) (prev : Pack → Word) (a : Pack) :=
  let start := match top a with
    | none => [2]
    | some x => (strong x).tail
  start ++ (prev (offset a)).tail.map (· + 1)

def buildStep (strong : Word → Word) (prev : Pack → Word) (v : Pack) :=
  1 :: (pieces v).flatMap (putBlock strong prev)

def buildAt (strong : Word → Word) : ℕ → Pack → Word :=
  Nat.rec (motive:=fun _ => Pack → Word) (fun _ => [1]) (fun _ => buildStep strong)

def thin (strong : Word → Word) (v : Pack) := buildAt strong v.budget v

def expand (strong crown : Word → Word) (v : Pack) :=
  (pieces v).flatMap (fun a => match a.term with
    | atom x => x
    | _ => crown (thin strong a))

open R5ZCheck.Outer (split split_cons)

theorem split_le (w : Word) : (split 2 w).1.length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a t ih => rw [split_cons];split <;> simp_all

theorem length_chunks {w b : Word} (m : b ∈ chunks 2 w) :
    ∃ t, b = 2 :: t ∧ t.length < w.length := by
  induction w with
  | nil => exact (List.not_mem_nil m).elim
  | cons a w ih =>
    rw [chunks,split_cons] at m
    split at m
    · rw [List.map_cons] at m
      rcases List.mem_cons.mp m with h|h
      · exact ⟨_,h,Nat.lt_succ_of_le (split_le w)⟩
      obtain ⟨t,e,l⟩ := ih h
      exact ⟨t,e,Nat.lt_succ_of_lt l⟩
    · obtain ⟨t,e,l⟩ := ih m
      exact ⟨t,e,Nat.lt_succ_of_lt l⟩

theorem decrease {w b : Word} (m : b ∈ chunks 2 (1::w)) : (down b).length ≤ w.length := by
  change b ∈ chunks 2 w at m
  obtain ⟨t,rfl,l⟩ := length_chunks m
  have h : (suffix 3 (2::t)).length ≤ t.length := by
    change (t.dropWhile (fun i => i != 3)).length ≤ _
    exact (List.dropWhile_sublist _).length_le
  rw [down,List.length_cons,List.length_map]
  omega

theorem thin_stable (p : Word → Word) (w : Word) (n m : ℕ)
    (a : w.length < n) (b : w.length < m) : thinAt p n (1::w) = thinAt p m (1::w) := by
  induction n generalizing w m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      change thinStep p (thinAt p n) (1::w) = thinStep p (thinAt p m) (1::w)
      unfold thinStep
      apply congrArg _ (List.map_congr_left ?_)
      intro t k
      have l := decrease k
      rw [down,List.length_cons] at l
      exact congrArg _ (ih (down t).tail m (by rw [down,List.tail_cons];omega)
        (by rw [down,List.tail_cons];omega))
