import R5HighBodyActual

/-! 对固定长度的内部旧序数向量及行号作全称量化。 -/
set_option autoImplicit false
namespace R5HighBody
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open OneY.PairPTO.ACA.Second R5HighAux.Old
noncomputable section
variable {B : Base} {K r m : ℕ} {J : Oracle K r B} {v : Env B}

def stack (w : Fin m → O B.H) (v : Env B) (i : ℕ) :=
  if h : i < m then ordObj B (w ⟨i,h⟩) else v (i-m)

theorem stack_snoc (w : Fin m → O B.H) (a : O B.H) :
    stack (Fin.snoc w a) v = stack w (Hist.cons (ordObj B a) v) := by
  funext i
  rcases lt_trichotomy i m with l|e|g
  · simp only [stack,dif_pos l,dif_pos (Nat.lt_succ_of_lt l)]
    change ordObj B ((Fin.snoc w a : Fin (m+1) → O B.H) (Fin.castSucc ⟨i,l⟩)) = _
    rw [Fin.snoc_castSucc]
  · subst i
    simp only [stack,dif_pos (Nat.lt_succ_self _),dif_neg (lt_irrefl _),Nat.sub_self]
    change ordObj B ((Fin.snoc w a : Fin (m+1) → O B.H) (Fin.last m)) = ordObj B a
    rw [Fin.snoc_last]
  simp only [stack,dif_neg (Nat.not_lt.mpr g),dif_neg (not_lt.mpr g.le)]
  rw [show i-m = (i-(m+1))+1 by omega]
  rfl

def allVec (p : Code K r) : ℕ → Code K r :=
  Nat.rec (motive:=fun _ => Code K r) p (fun _ q => allOrd q)

theorem allVec_succ (p : Code K r) (d : ℕ) : allVec p (d+1) = allOrd (allVec p d) := rfl

theorem allVec_eval (p : Code K r) (m : ℕ) :
    (allVec p m).eval J v ↔ ∀ w : Fin m → O B.H, p.eval J (stack w v) := by
  induction m generalizing v with
  | zero =>
    have h (w : Fin 0 → O B.H) : stack w v = v := by funext i; simp [stack]
    simp only [allVec,h]
    exact ⟨fun t _ => t,fun f => f Fin.elim0⟩
  | succ m ih =>
    simp only [allVec_succ,allOrd_eval,ih]
    constructor
    · intro l w
      simpa only [← stack_snoc,Fin.snoc_init_self] using l (w (Fin.last m)) (Fin.init w)
    exact fun l a u => (stack_snoc u a) ▸ l (Fin.snoc u a)

def allRows : (m : ℕ) → (Fin m → Code K r) → Code K r :=
  Nat.rec (motive:=fun m => (Fin m → Code K r) → Code K r)
    (fun _ => (pureCode K r (Def.top (Set.range slot))).choose)
    (fun _ q p => .both (p 0) (q (p ∘ Fin.succ)))

theorem allRows_succ (d : ℕ) (p : Fin (d+1) → Code K r) :
    allRows (d+1) p = .both (p 0) (allRows d (p ∘ Fin.succ)) := rfl

theorem allRows_eval (m : ℕ) (p : Fin m → Code K r) :
    (allRows m p).eval J v ↔ ∀ j, (p j).eval J v := by
  induction m with
  | zero =>
    refine ((pureCode K r (Def.top (Set.range slot))).choose_spec J v).trans ?_
    exact ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  | succ d ih =>
    rw [allRows_succ,both_eval,ih]
    exact ⟨fun h => Fin.cases h.1 h.2,fun h => ⟨h _,fun j => h _⟩⟩

end
end R5HighBody
