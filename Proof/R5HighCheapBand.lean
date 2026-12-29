import R5HighCheapPos
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace R5HighCheap
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighLevels R5HighUp
open R5WFreeze R5WKeys R5WChanges R5WInternal R5WPool R5WPrices Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {X : Ty} {v : Layout X} {i j : Fn X N} {x y : Fn X U}

variable (K d : ℕ)

def band (m : World) (x : U m) (k s : N m) : WithBot m.e.A :=
  @ite _ ((raw m).lo d ≤ full K m x k (position K d m x k s)) (Classical.propDecidable _)
    (↑(m.e.split.height x (physical K d m x k s))) ⊥

theorem diffRead (p : At v x) (q : At v y) (h : Calc v i) (g : Calc v j) :
    Read v (fun m t => Diff (band K d m (x m t) (i m t)) (band K d m (y m t) (j m t))) := by
  have w := Calc.var (snd v nat)
  have a := R5HighLevels.sum ((origins K d p h).fst nat) w
  have b := R5HighLevels.sum ((origins K d q g).fst nat) w
  have p' := p.fst nat
  have q' := q.fst nat
  have u := indices K p' (successor (h.fst nat)) a
  have t := indices K q' (successor (g.fst nat)) b
  have cmp := Cmp.mk (L:=fun m => m.e.A) (heightLt p' q' u t) (heightLt q' p' t u)
  have c := cmp.pad (levelAt K d p' (h.fst nat) a) (levelAt K d q' (g.fst nat) b)
  exact Cmp.first (f:=fun m t => band K d m (x m t) (i m t))
    (g:=fun m t => band K d m (y m t) (j m t)) c

abbrev Tickets : Ty := fun m => N m × U m × N m × U m × Env m.B

def tickets : Layout Tickets := fun m t =>
  nat m t.1 ::: t.2.1 ::: nat m t.2.2.1 ::: t.2.2.2.1 ::: t.2.2.2.2

theorem twoRead : Read tickets (fun m t =>
    Diff (band K d m t.2.1 t.1) (band K d m t.2.2.2.1 t.2.2.1)) := by
  apply diffRead
  · exact ⟨1,fun _ _ => rfl⟩
  · exact ⟨3,fun _ _ => rfl⟩
  · exact Calc.var ⟨0,fun _ _ => rfl⟩
  exact Calc.var ⟨2,fun _ _ => rfl⟩

abbrev Ticket : Ty := fun m => N m × U m × Env m.B

def ticket : Layout Ticket := fun m t => nat m t.1 ::: t.2.1 ::: t.2.2

theorem oneRead (a : ℕ) : Read ticket (fun m t =>
    origin K K m t.2.1 t.1 = R5WRegister.num m.B.H a) := by
  have p : At ticket (fun _ t => t.2.1) := ⟨1,fun _ _ => rfl⟩
  have h : Calc ticket (fun _ t => t.1) := Calc.var ⟨0,fun _ _ => rfl⟩
  exact (Cmp.numbers (origins K K p h) (numeral ticket a)).eq

def earlier (K r : ℕ) (j : Fin (K+1)) : Code K r := (twoRead K (K-j.val) K r).choose

def start (K r : ℕ) {n : ℕ} (h : Fin (n+2)) : Code K r := (oneRead K h.val K r).choose

section
variable {A C : Type} [LinearOrder A] [LinearOrder C] (F : Alphabet A C)

def mask (d : ℕ) (a : WithBot A) := if F.lo d ≤ a then a else ⊥

/-- 同一段内保留原字即可比较，空位和低段均读作底。 -/
theorem mask_lt {a b : WithBot A} (l : a < F.lo (d+1)) (r : b < F.lo (d+1)) :
    mask F d a < mask F d b ↔ F.extract d a < F.extract d b := by
  by_cases hb : F.lo d ≤ b
  · by_cases ha : F.lo d ≤ a
    · rw [mask,if_pos ha,mask,if_pos hb]
      refine ⟨fun t => F.extract_lt d t hb r,fun t => lt_of_not_ge fun z => ?_⟩
      exact z.eq_or_lt.elim (fun e => t.ne (congrArg (F.extract d) e.symm))
        (fun w => t.asymm (F.extract_lt d w ha l))
    rw [mask,if_neg ha,mask,if_pos hb]
    exact iff_of_true ((WithBot.bot_lt_coe _).trans_le hb)
      (F.extract_lt d ((lt_of_not_ge ha).trans_le hb) hb r)
  simp only [mask,Alphabet.extract,if_neg hb,not_lt_bot]

end
end
end R5HighCheap
