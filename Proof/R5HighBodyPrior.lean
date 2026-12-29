import R5HighBodyQuantify

/-! 一次量化早事件。早切的活性公式即使读自己的早历史，重加掩码仍给原值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5HighBody
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open OneY.PairPTO.ACA.Second R5HighAux.Old
open R5HighAux (index)
noncomputable section
variable {B : Base} {K r : ℕ} (T : Oracle K r B) (i : Fin r) (t : Time K B)
  (j : Fin (i.val+1)) (s : Time K B) (x z : Obj B)

theorem double_mask (l : index i j = i → s < t) :
    earlier (earlier T i t) j s = earlier T (index i j) s := by
  funext k u y
  apply propext
  simp only [earlier,Fin.ext_iff,index]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  intro e
  exact (h.1 (by omega)).trans (l (Fin.ext (show j.val = i.val by omega)))

def oldArgs (s t : Time K B) (x z : Obj B) := stack (ofLex s) (Hist.cons x (base t z))

theorem first_digits : digits B s = oldArgs s t x z ∘ Fin.val := by
  funext a
  simp only [oldArgs,comp_apply,stack,dif_pos a.isLt]; rfl

def now (K : ℕ) (a : Fin (K+1)) := a.val + (K+1) + 1

theorem next_digits : digits B t = oldArgs s t x z ∘ now K := by
  funext a
  have e : a.val + (K+1) + 1 - (K+1) = a.val+1 := by omega
  simp only [oldArgs,comp_apply,now,stack,dif_neg (show ¬a.val+(K+1)+1 < K+1 by omega),e,
    Hist.cons,base,inputs,dif_pos a.isLt]

def shiftBase (K n : ℕ) := if n < K+1 then n else K+1+(K+1)+1

theorem shifted : oldArgs s t x z ∘ shiftBase K = base s z := by
  funext a
  by_cases h : a < K+1
  · simpa only [comp_apply,shiftBase,if_pos h,base,inputs,dif_pos h] using
      (congrFun (first_digits t s x z) ⟨a,h⟩).symm
  have e : K+1+(K+1)+1-(K+1) = K+1+1 := by omega
  simp only [comp_apply,shiftBase,if_neg h,oldArgs,stack,
    dif_neg (show ¬K+1+(K+1)+1 < K+1 by omega),e,Hist.cons,base,inputs,dif_neg h]
  simp

def before (K : ℕ) : Code K (i.val+1) :=
  if index i j = i then (pureCode K _ (pre_def Fin.val (now K))).choose
  else (pureCode K _ (Def.top (Set.range slot))).choose

theorem before_eval (J : Oracle K (i.val+1) B) :
    (before i j K).eval J (oldArgs s t x z) ↔ (index i j = i → s < t) := by
  unfold before
  split
  · next e =>
    rw [(pureCode K _ (pre_def Fin.val (now K))).choose_spec,
      pre_iff (first_digits t s x z) (next_digits t s x z)]
    simp [e]
  next e =>
    rw [(pureCode K _ (Def.top (Set.range slot))).choose_spec]
    simp [e]

variable (p : Tables K r) (b : Bool)

/-- p 为逐行活性测试，含第一行。 -/
def pastAt : Code K (i.val+1) :=
  implies (before i j K) (implies
    (reindex (removeMask j (p (index i j)) Fin.val).choose (shiftBase K))
    (read j Fin.val b (K+1)))

theorem pastAt_eval : (pastAt i j p b).eval (earlier T i t) (oldArgs s t x z) ↔
    (index i j = i → s < t) →
    (p (index i j)).eval (earlier T (index i j) s) (base s z) → T (index i j) s (bit B b x) := by
  rw [pastAt,implies_eval,before_eval]
  refine imp_congr_right fun l => ?_
  have a : digits B s = base s z ∘ Fin.val := by
    funext d
    simp only [base,inputs,comp_apply,dif_pos d.isLt]
  rw [implies_eval,reindex_eval,shifted,
    (removeMask j (p (index i j)) Fin.val).choose_spec _ _ _ a,double_mask T i t j s l,
    read_earlier _ _ _ _ _ _ (first_digits t s x z), and_iff_right l]
  simp only [oldArgs,stack,dif_neg (lt_irrefl _),Nat.sub_self,Hist.cons]
  exact Iff.rfl

def everyPrior : Code K (i.val+1) :=
  allRows (i.val+1) fun j => allVec (pastAt i j p b) (K+1)

theorem everyPrior_eval :
    (everyPrior i p b).eval (earlier T i t) (Hist.cons x (base t z)) ↔
      ∀ j : Fin (i.val+1), ∀ s : Time K B, (index i j = i → s < t) →
        (p (index i j)).eval (earlier T (index i j) s) (base s z) → T (index i j) s (bit B b x) := by
  rw [everyPrior,allRows_eval]
  refine forall_congr' fun k => ?_
  rw [allVec_eval]
  exact forall_congr' fun w => pastAt_eval T i t k (toLex w) x z p b

abbrev Stage (K r : ℕ) (B : Base) := Lex (Fin r × Time K B)

theorem prior_iff {valid : Stage K r B → Prop}
    (act : ∀ k u, toLex (k,u) < toLex (i,t) →
      ((p k).eval (earlier T k u) (base u z) ↔ valid (toLex (k,u)))) :
    (everyPrior i p b).eval (earlier T i t) (Hist.cons x (base t z)) ↔
      ∀ e : {e // valid e}, e.val < toLex (i,t) → T (ofLex e.val).1 (ofLex e.val).2 (bit B b x) := by
  rw [everyPrior_eval]
  constructor
  · intro a e l
    obtain ⟨⟨k,u⟩,eq⟩ := toLex.surjective e.val
    rw [← eq] at l ⊢
    have d := Prod.Lex.lt_iff.mp l
    have le : k ≤ i := d.elim le_of_lt (fun h => h.1.le)
    let j : Fin (i.val+1) := ⟨k.val,Nat.lt_succ_of_le le⟩
    have h : k = i → u < t := fun f => d.elim (fun q => (q.ne f).elim) And.right
    exact a j u h ((act k u l).mpr (eq.symm ▸ e.property))
  intro a j u h f
  have le : index i j ≤ i := Nat.le_of_lt_succ j.isLt
  have l : toLex (index i j,u) < toLex (i,t) := Prod.Lex.lt_iff.mpr
    (le.lt_or_eq.imp_right fun e => ⟨e,h e⟩)
  exact a ⟨_,(act _ _ l).mp f⟩ l

end
end R5HighBody
