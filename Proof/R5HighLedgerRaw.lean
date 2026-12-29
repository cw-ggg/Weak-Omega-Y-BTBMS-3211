import R5WPrices
import R5WCrossStepStack

/-! 终词的可见栈逐行检查。外部自然数 m 固定，内部位置不要求标准。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighLedger
open OneY.PairPTO.ACA R5WInternal R5WCode
open R5WPrices (val)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {d : ℕ} (D : Decoder d) {f g h : Raw.Func}

/-- 在 t 以前不能依次选出 m 个值为 a 的位置。由最后一位向前递归。 -/
def Short (c a : N) : ℕ → N → Prop :=
  Nat.rec (motive := fun _ => N → Prop) (fun _ => False)
    (fun _ prev t => ∀ i < t, val R c i = a → prev i)

theorem short_pr (m : ℕ) (c : Raw.PR f) (a : Raw.PR g) (t : Raw.PR h) :
    Raw.PRPred (fun A z => Short A (f A z) (g A z) m (h A z)) := by
  induction m generalizing f g h with
  | zero =>
    refine (Raw.PR.zero.lt Raw.PR.zero).of_iff ?_
    intro M _ _ V A z
    simp [Short]
  | succ m ih =>
    have left := Raw.PR.id.left
    have i := Raw.PR.id.right
    have eq := (get_pr (c.comp left) i).right.eq (a.comp left)
    refine ((eq.imp (ih (c.comp left) (a.comp left) i)).allBound t).of_iff ?_
    intro M _ _ V A z
    simp only [Short,val,A.left_pair,A.right_pair]

theorem Short.reject {m : ℕ} {c a t : N} (b : Short R c a m t) (p : Fin m → N)
    (strict : StrictMono p) (hit : ∀ i, p i < t ∧ val R c (p i) = a) : False := by
  induction m generalizing t with
  | zero => exact b
  | succ m ih =>
    have l := hit (Fin.last m)
    apply ih (t := p (Fin.last m)) (b _ l.1 l.2) (fun i => p i.castSucc)
    · exact fun _ _ e => strict (Fin.castSucc_lt_castSucc_iff.mpr e)
    exact fun i => ⟨strict (Fin.castSucc_lt_last i),(hit _).2⟩

theorem short_of_reject {m : ℕ} {c a t : N}
    (h : ∀ p : Fin m → N, StrictMono p → (∀ i, p i < t ∧ val R c (p i) = a) → False) :
    Short R c a m t := by
  induction m generalizing t with
  | zero => exact h Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ m ih =>
    intro i lt e
    apply ih
    intro p inc hit
    apply h (Fin.snoc (α := fun _ => N) p i)
    · intro u v
      induction u using Fin.lastCases with
      | last => exact fun l => ((Fin.le_last v).not_gt l).elim
      | cast u =>
        induction v using Fin.lastCases with
        | last => simp only [Fin.snoc_castSucc,Fin.snoc_last];exact fun _ => (hit u).1
        | cast v =>
          simp only [Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff]
          exact fun l => inc l
    intro u
    induction u using Fin.lastCases with
    | last => rw [Fin.snoc_last];exact ⟨lt,e⟩
    | cast u => rw [Fin.snoc_castSucc];exact ⟨(hit u).1.trans lt,(hit u).2⟩

def Line (k m : ℕ) (b c : N) :=
  (∀ i < len R c, W (indexOf D.compare.program) (val R c i) (cap R b k) ∨
    val R c i = cap R b k) ∧ Short R c (cap R b k) (m+1) (len R c)

theorem line_pr (k m : ℕ) (b : Raw.PR f) (c : Raw.PR g) :
    Raw.PRPred (fun A z => Line A D k m (f A z) (g A z)) := by
  have a := cap_pr k b
  have i := Raw.PR.id.right
  have v := (get_pr (c.comp Raw.PR.id.left) i).right
  have u := a.comp Raw.PR.id.left
  have l := (call_pr _ D.compare.bounded v u).or (v.eq u)
  refine ((l.allBound (len_pr c)).and (short_pr (m+1) c a (len_pr c))).of_iff ?_
  intro M _ _ V A z
  simp only [Line,val,A.left_pair,A.right_pair]

open R5WHistory (index index_pr Inspect Listed inspect_pr)

def Audit (k m : ℕ) (x : N) := Inspect R x ∧ ∀ j < len R (index R x),
  let s := R.right (get R (index R x) j)
  ∀ i < len R s, Line R D k m i (get R s i)

theorem audit_pr (k m : ℕ) : Raw.PRPred (fun A x => Audit A D k m x) := by
  have i := Raw.PR.id.right
  have s := (get_pr (index_pr.comp Raw.PR.id.left) i).right
  have p := line_pr D k m i (get_pr (s.comp Raw.PR.id.left) i)
  refine (inspect_pr.and ((p.allBound (len_pr s)).allBound (len_pr index_pr))).of_iff ?_
  intro M _ _ V A z
  simp only [Audit,A.left_pair,A.right_pair]

variable {R D} {k m : ℕ} {x b s i z : N}

theorem Audit.listed (a : Audit R D k m x) (l : Listed R x b s) (hi : i < len R s) :
    Line R D k m i (get R s i) := by
  obtain ⟨j,h,e⟩ := l
  have f := a.2 j h
  simp only [e,R.right_pair] at f
  exact f i hi

theorem Audit.atAddress (a : Audit R D k m (R.left z)) (v : R5WCrossStep.Valid R z) :
    Line R D k m (R5WFreeze.phys R z) (R5WFreeze.row R z) := by
  obtain ⟨s,l,att,w⟩ := R5WCrossStep.visible R a.1 v
  have h : R5WFreeze.phys R z < len R s := by
    rw [att.1]; exact R5WBlocks.shift_strict R _ v.2.1
  rw [← w z (.inl rfl)]
  exact a.listed l h
end
end R5HighLedger
