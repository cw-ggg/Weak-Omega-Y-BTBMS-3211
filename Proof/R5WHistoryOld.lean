import R5WHistoryPaths

/-! All reading programs have old graphs on the very same book of least
histories. The remaining exclusion is stated separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WHistory
open R5WInternal R5WCode OneY.PairPTO.ACA Second Formula OmegaY.PTO.Gap Thin Reduct
open R5WDescent R5WRead Function R5KProgram
noncomputable section
variable {m k : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}

theorem Verified.left {P : Extra m} (v : Verified D (Q.and P)) : Verified D Q := by
  intro N _ _ W R i n h
  obtain ⟨a,b⟩ := v R i n h
  exact ⟨a,fun j l => (b j l).1⟩

theorem Verified.right {P : Extra m} (v : Verified D (Q.and P)) : Verified D P := by
  intro N _ _ W R i n h
  obtain ⟨a,b⟩ := v R i n h
  exact ⟨a,fun j l => (b j l).2⟩

theorem Verified.marked {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    {R : RawModel W} (v : Verified D Q) {x : N} (h : Marked R D x) : Q.check R x := by
  obtain ⟨_,_,i,ne,b,rfl⟩ := h
  obtain ⟨a,c⟩ := v R i ne b
  rcases R.cases_num (time R i) with e|⟨j,e⟩
  · exact (a.1.ne' e).elim
  have d := c j (by rw [e,R.s,R.M.lt_next_iff])
  rw [← e,a.2.2.2.2.1,R.right_pair] at d;exact d

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d h : Num V → Num V}


def fact (V : Nat → U → U → Prop) (f : Num V → Prop) :=
  ∃ g : Thin.Old V, ∀ z : Num V, Graph.Entry V g.val z.val z.val ↔ f z

theorem fact_pr (names : BareRun.Named H) {p : Raw.Pred} (pr : Raw.PRPred p) : fact V (p R) := by
  obtain ⟨c,_,run⟩ := pr.pre Raw.PR.id.left
  obtain ⟨g,hg⟩ := TestGraphs.graph H (indexOf c) (BareRun.formula _) (names.dom _) (names.ok _)
  refine ⟨g,fun z => ?_⟩
  rw [← hg]
  change Tests V (indexOf c) z z ↔ _
  rw [R.test,← show R.one = R.S R.zero from rfl,run]
  simp only [R.left_pair]

structure Tables (m : Nat) (h : Num V → Num V) : Prop where
  layers : NumGraph V (fun z => index R (state R m (h (R.left z)) (R.right z)))
  reader : NumGraph V (fun z => get R (R.left z) (R.right z))
  size : NumGraph V (len R)
  replies : NumGraph V (respond R)
  paths : NumGraph V (lookup R)
  above : fact V (fun z => Below R (R.left z) (R.left (R.right z)) (R.right (R.right z)))
  old : fact V (fun z => Prior R (R.left (R.left z)) (R.right (R.left z))
    (R.left (R.right z)) (R.right (R.right z)))

theorem tables (names : BareRun.Named H) (b : Book R H D Q d h) : Tables R m h := by
  obtain ⟨_,w⟩ := b.words
  have old := R5WLogic.precomp H w (R5WLogic.numeral_graph H)
  have i := Raw.PR.id
  exact ⟨of_old (project_old R names index_pr old),run_graph R names (get_pr i.left i.right),
    run_graph R names (len_pr i),run_graph R names respond_pr,run_graph R names lookup_pr,
    fact_pr R names (below_pr i.left i.right.left i.right.right),
    fact_pr R names (prior_pr i.left.left i.left.right i.right.left i.right.right)⟩

theorem physical_histories (names : BareRun.Named H) (c : Certified D T)
    (v : Verified D (fullAudit m)) (old : Admissible H (OldInduction.old H ∘ d))
    (ok : ∀ i, Marked R D (d i)) :
    ∃ h, Book R H D (fullAudit m) d h ∧ Tables R m h ∧
      (∀ i, Inspect R (d i) ∧ Readable R (d i)) ∧
      ∀ i j, j < time R (h i) → let x := state R m (h i) (R.S j)
        Physical R m x ∧ Inspect R x ∧ Readable R x := by
  obtain ⟨h,b⟩ := histories R names c v old ok
  refine ⟨h,b,tables R names b,b.finalCheck,?_⟩
  intro i j l
  have s := (b.next i j l).2.2.2
  exact ⟨s.1,s.2.1⟩

def NoBooks (D : Decoder m) (k : Nat) :=
  ∀ {U : Type} (V : Nat → U → U → Prop) (M : Thin.Model true k V), BareRun.Named M.toHeadData →
    ∀ [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)),
      ¬ ∃ d h : Num V → Num V, Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d) ∧
        Book R M.toHeadData D (fullAudit m) d h ∧ Tables R m h ∧
        (∀ i, Marked R D (d i)) ∧ ∀ i j, i < j → Earlier R (d j) (d i)

theorem safe_iff_books (c : Certified D T) (l : D.Linear) (v : Verified D (fullAudit m)) :
    D.SafeWords k ↔ NoBooks D k := by
  rw [safe_iff c l]
  constructor
  · intro n U V M names ord z A
    rintro ⟨d,_,ad,_,_,ok,fall⟩
    exact n V M names A ⟨d,ad,ok,fall⟩
  intro n U V M names ord z A
  rintro ⟨d,ad,ok,fall⟩
  obtain ⟨h,b,t,_⟩ := physical_histories A names c v ad ok
  exact n V M names A ⟨d,h,ad,b,t,ok,fall⟩

theorem books_iff (m k : Nat) : (∃ D : Decoder m, D.SafeWords k) ↔
    ∃ (D : Decoder m) (T : BitTest (good m)),
      Certified D T ∧ D.Linear ∧ Verified D (fullAudit m) ∧ NoBooks D k := by
  constructor
  · intro h
    obtain ⟨D,T,c,l,v,n⟩ := (layer_iff (fullAudit m) k).mp h
    exact ⟨D,T,c,l,v,(safe_iff_books c l v).mp ((safe_iff c l).mpr n)⟩
  rintro ⟨D,T,c,l,v,n⟩
  exact ⟨D,(safe_iff_books c l v).mpr n⟩
end
end R5WHistory

#check R5WHistory.available
#check R5WHistory.physical_histories
#check R5WHistory.Inspect.laws
#check R5WHistory.Inspect.continuous
#check R5WHistory.Inspect.owner
#check R5WHistory.books_iff
