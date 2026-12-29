import R5HighEventsRows

/-! 量化真实事件时只在每个固定行号中量化序数键。
    循环内把表查询重新遮蔽到所量化的事件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighUp.Window
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighAux.Old R5HighBody
open R5HighEvents (Grid History Plan)
noncomputable section
variable {B : Base} {K n r : ℕ} {T : Oracle K r B} {v : Env B} {z : Obj B}
  {G : Grid K n B} {A : History G} {p : Plan K n}

def push (s : Time K B) (v : Env B) : Env B := stack (ofLex s) v

def off (K d : ℕ) (j : Fin (K+1)) := j.val+d

theorem head (s : Time K B) (v : Env B) : digits B s = push s v ∘ off K 0 := by
  funext j
  change _ = push s v j.val
  simp only [push,stack,dif_pos j.isLt]; rfl

theorem tail (s : Time K B) (v : Env B) (j : ℕ) : push s v (j+(K+1)) = v j := by
  simp only [push,stack,dif_neg (show ¬ j+(K+1) < K+1 by omega),Nat.add_sub_cancel]

theorem lift (s t : Time K B) {d : ℕ} (l : digits B t = v ∘ off K d) :
    digits B t = push s v ∘ off K (d+(K+1)) := by
  funext j
  rw [comp_apply,off,← Nat.add_assoc,tail]
  exact congrFun l j

def putBase (K d i : ℕ) := if i < K+1 then i else d+(K+1)

theorem putBase_eval (s : Time K B) {d : ℕ} (w : v d = z) :
    push s v ∘ putBase K d = R5HighBody.base s z := by
  funext i
  by_cases h : i < K+1
  · simp only [comp_apply,putBase,if_pos h,R5HighBody.base,inputs,dif_pos h]
    exact (congrFun (head s v) ⟨i,h⟩).symm
  simp only [comp_apply,putBase,if_neg h,tail,w,R5HighBody.base,inputs,dif_neg h,ite_self]

def less (i j : Fin r) (d : ℕ) : Code K r :=
  let t := (pureCode K r (Def.top (Set.range slot))).choose
  if i < j then t else if i = j then (pureCode K r (pre_def (off K 0) (off K d))).choose else t.neg

theorem less_eval (T : Oracle K r B) (i j : Fin r) (s t : Time K B) {d : ℕ}
    (w : digits B t = push s v ∘ off K d) :
    (less i j d).eval T (push s v) ↔ toLex (i,s) < toLex (j,t) := by
  simp only [less,Prod.Lex.lt_iff,ofLex_toLex]
  by_cases l : i < j
  · rw [if_pos l,(pureCode K r (Def.top (Set.range slot))).choose_spec]
    exact iff_of_true trivial (.inl l)
  by_cases a : i = j
  · rw [if_neg l,if_pos a,(pureCode K r (pre_def (off K 0) (off K d))).choose_spec,
      pre_iff (head s v) w,or_iff_right l,and_iff_right a]
  rw [if_neg l,if_neg a]
  exact iff_of_false (fun h => h (((pureCode K r (Def.top (Set.range slot))).choose_spec T _).mpr trivial))
    (fun h => h.elim l (fun e => a e.1))

def every (active : Tables K r) (d : ℕ) (q : Fin r → Code K r) : Code K r :=
  allRows r fun i => allVec (implies
    (reindex (removeMask i (active i) Fin.val).choose (putBase K d)) (q i)) (K+1)

theorem every_eval (m : p.Matches A z) {d : ℕ} (w : v d = z) (q : Fin (n+6) → Code K (n+6)) :
    (every p.active d q).eval A.table v ↔
      ∀ u : G.E, (q (ofLex u.val).1).eval A.table (push (ofLex u.val).2 v) := by
  rw [every,allRows_eval]
  have row (i : Fin (n+6)) (s : Time K B) :
      (reindex (removeMask i (p.active i) Fin.val).choose (putBase K d)).eval A.table (push s v) ↔
        G.Valid (toLex (i,s)) := by
    rw [reindex_eval,putBase_eval s w,(removeMask i (p.active i) Fin.val).choose_spec _ _ s,m.onStage]
    funext j
    simp only [comp_apply,R5HighBody.base,inputs,dif_pos j.isLt]
  simp only [allVec_eval,implies_eval]
  constructor
  · intro a u
    exact a _ (ofLex (ofLex u.val).2) ((row _ _).mpr (by rw [Prod.mk.eta,toLex_ofLex];exact u.property))
  intro a i s h
  exact a ⟨_,(row i (toLex s)).mp h⟩

def someEvent (active : Tables K r) (d : ℕ) (q : Fin r → Code K r) : Code K r :=
  (every active d fun i => (q i).neg).neg

theorem some_eval (m : p.Matches A z) {d : ℕ} (w : v d = z) (q : Fin (n+6) → Code K (n+6)) :
    (someEvent p.active d q).eval A.table v ↔
      ∃ u : G.E, (q (ofLex u.val).1).eval A.table (push (ofLex u.val).2 v) := by
  have h := not_congr (every_eval m w fun i => (q i).neg)
  exact h.trans (not_forall.trans (exists_congr fun _ => not_not))

end
end R5HighUp.Window
