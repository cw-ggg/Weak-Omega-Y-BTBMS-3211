import R5GlobalPowerBack

/-! 新程序与两个任意自然参数的显式点族。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Global.Power
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open BTBMS (Forest)
variable {p : Data}

def sums := run Combined.source

theorem inherited (h : Combined.Domain p) : Domain Combined.source p := extend _ h

theorem both (h : Domain Combined.source p) : sums.toOrdinary p.1 = some p.2 ∧
    sums.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 := pair _ h

theorem seed (K : ℕ) : Range Combined.source (stamp K) := by
  apply base
  rw [Combined.source,Translation.merge_iff]
  exact .inr (Nested.heads_iff.mpr (.inl ⟨_,rfl⟩))

def startCap (K n : ℕ) := Closure.iterateCap (stamp K) n

def sample (K n : ℕ) := lift (startCap K n)

theorem before (K n : ℕ) : (startCap K n).1 = [1,K+4] ++ List.replicate n 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (startCap K n).1 ++ [2] = _
    rw [ih,List.replicate_succ',List.append_assoc]

theorem can (K n : ℕ) : Can (startCap K n).1 := by
  rw [before,Can,show tag ([1,K+4] ++ List.replicate n 2) = K by simp [tag]]
  refine ⟨⟨by simp,?_⟩,?_,?_⟩
  · simp [List.mem_replicate]
  · exact le_of_not_gt (List.prefix_append [1,K+4] (List.replicate n 2)).le
  cases n with
  | zero => exact .cons (.cons .nil)
  | succ n =>
    rw [List.replicate_succ]
    cases n with
    | zero => exact .cons (.cons (.cons .nil))
    | succ n => rw [List.replicate_succ];exact .cons (.cons (.cons (.rel (by omega))))

theorem preRange (K n : ℕ) : Range Combined.source (startCap K n) := by
  induction n with
  | zero => exact seed K
  | succ n ih => exact Range.cap ih (can K n).1

theorem family (K n : ℕ) : Range Combined.source (sample K n) := Range.lift (preRange K n) (can K n)

theorem form (K n : ℕ) : (sample K n).1 = [1,K+4,2,K+6] ++ List.replicate n 3 := by
  rw [sample,lift,before,liftY]
  change [1,K+4,2,K+6] ++ (List.replicate n 2).map Nat.succ = _
  rw [List.map_replicate]

theorem core (K n : ℕ) : Closure.Core (sample K n).1 := by
  apply image_core
  obtain ⟨s,_,e,_⟩ := rank _ (preRange K n)
  exact ⟨s,by rw [e];exact can K n,by rw [e];rfl⟩

theorem result (K n : ℕ) : let q := sample K n
    sums.toOrdinary q.1 = some q.2 ∧ sums.toWeak q.2 = some q.1 ∧ EqualRank q.1 q.2 :=
  both (power _ (family K n))

end R5Global.Power
