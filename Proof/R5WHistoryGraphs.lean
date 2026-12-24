import R5WHistorySeal

/-! One old graph for all states indexed by (word position, internal time). -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WCode R5WInternal OneY.PairPTO.ACA Second Formula OmegaY.PTO.Gap Thin Reduct R5WDescent R5WRead
open Function _root_.OmegaY.PTO.Gap.Thin.Canonical R5KProgram
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {d h : Num V → Num V}

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem of_old (old : Admissible H (OldInduction.old H ∘ h)) : NumGraph V h := by
  obtain ⟨g,rep⟩ := old
  exact ⟨g,fun x y =>
    (Image.entry_part H g (OldInduction.old H x) (OldInduction.old H y)).symm.trans
      ((rep.2 _ _).trans ((OldInduction.old_inj H).eq_iff.trans eq_comm))⟩

theorem lift_old (names : BareRun.Named H) (old : Admissible H (OldInduction.old H ∘ h)) :
    Admissible H (OldInduction.old H ∘ fun z => R.pair (h (R.left z)) (R.right z)) := by
  obtain ⟨l,hl⟩ := run_graph R names Raw.PR.id.left
  obtain ⟨r,hr⟩ := run_graph R names Raw.PR.id.right
  obtain ⟨g,hg⟩ := of_old old
  let q := bounded 10 6 (bounded 11 6 (bounded 12 6 (.and (Graph.entry 7 0 10)
    (.and (Graph.entry 8 0 11) (.and (Graph.entry 9 10 12)
    (.and (Graph.entry 7 5 12) (Graph.entry 8 5 11)))))))
  have mat : Matrix false q := .bd _ _ (by decide) (.bd _ _ (by decide) (.bd _ _ (by decide)
    (.both (Pure.entry_matrix _ _ _) (.both (Pure.entry_matrix _ _ _)
      (.both (Pure.entry_matrix _ _ _) (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))))))
  have fr (i) (e : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have a := Pure.entry_slots 7 0 10 i
    have b := Pure.entry_slots 8 0 11 i
    have c := Pure.entry_slots 9 10 12 i
    have t := Pure.entry_slots 7 5 12 i
    have v := Pure.entry_slots 8 5 11 i
    simp only [q,bounded,bel,free] at e
    grind
  let σ := update (update (update (fun _ => NatPlus.wObj H) 7 l) 8 r) 9 g
  suffices u : NumGraph V (fun z => R.pair (h (R.left z)) (R.right z)) by
    obtain ⟨_,w⟩ := u
    exact R5WLogic.precomp H w (R5WLogic.numeral_graph H)
  refine RowMatrix.unary H _ q mat fr σ (by simp [σ]) ?_
  intro x y
  simp (disch := decide) only [q,σ,Real,bounded,bel,Graph.entry_real,update_self,update_of_ne]
  constructor
  · rintro ⟨i,a,j,b,k,c,u,v,w,s,t⟩
    obtain ⟨i,rfl⟩ := NatPlus.numbers H i a
    obtain ⟨j,rfl⟩ := NatPlus.numbers H j b
    obtain ⟨k,rfl⟩ := NatPlus.numbers H k c
    obtain rfl := (hl x i).mp ((Image.entry_part H _ _ _).mp u)
    obtain rfl := (hr x j).mp ((Image.entry_part H _ _ _).mp v)
    obtain rfl := (hg _ k).mp ((Image.entry_part H _ _ _).mp w)
    have el := (hl y _).mp ((Image.entry_part H _ _ _).mp s)
    have er := (hr y _).mp ((Image.entry_part H _ _ _).mp t)
    change y = R.pair (h (R.left x)) (R.right x)
    rw [el,er,R.pair_unpair]
  rintro rfl
  exact ⟨_,NatPlus.mem H (R.left x),_,NatPlus.mem H (R.right x),_,NatPlus.mem H (h (R.left x)),
    (Image.entry_part H l _ _).mpr ((hl _ _).mpr rfl),
    (Image.entry_part H r _ _).mpr ((hr _ _).mpr rfl),
    (Image.entry_part H g _ _).mpr ((hg _ _).mpr rfl),
    (Image.entry_part H l _ _).mpr ((hl _ _).mpr (R.left_pair _ _).symm),
    (Image.entry_part H r _ _).mpr ((hr _ _).mpr (R.right_pair _ _).symm)⟩

variable {T : BitTest (good m)} {Q : Extra m}

def suffix (m : Nat) (i j : Num V) := R.left (atTime R m i j)
def state (m : Nat) (i j : Num V) := R.right (atTime R m i j)

structure Book (H : HeadData V) (D : Decoder m) (Q : Extra m) (d h : Num V → Num V) : Prop where
  history : Admissible H (OldInduction.old H ∘ h)
  least : ∀ i, Witness R D d i (h i) ∧ ∀ j < h i, ¬ Witness R D d i j
  clock : NumGraph V (time R ∘ h)
  rest : NumGraph V (fun z => suffix R m (h (R.left z)) (R.right z))
  words : NumGraph V (fun z => state R m (h (R.left z)) (R.right z))
  index : NumGraph V (fun z => R.left (pred R (suffix R m (h (R.left z)) (R.right z))))
  basicGraph : NumGraph V (basic R)
  start : ∀ i, R.zero < time R (h i) ∧ state R m (h i) R.zero = origin R m ∧
    ∃ k l, h i = R.S (R.pair k (R.pair l (ledger R (d i)))) ∧
      suffix R m (h i) R.zero = R.S (R.pair k l)
  finish : ∀ i, suffix R m (h i) (time R (h i)) = R.zero ∧ state R m (h i) (time R (h i)) = d i
  next : ∀ i j, j < time R (h i) →
    let u := suffix R m (h i) j
    let n := R.left (pred R u)
    let x := state R m (h i) j
    let y := state R m (h i) (R.S j)
    u = R.S (R.pair n (suffix R m (h i) (R.S j))) ∧ x ≠ R.zero ∧ run R x n = R.S y ∧
      Physical R m y ∧ Q.check R y ∧ Earlier R y x
  finalCheck : ∀ i, Q.check R (d i)

theorem histories (names : BareRun.Named H) (c : Certified D T) (v : Verified D Q)
    (old : Admissible H (OldInduction.old H ∘ d)) (ok : ∀ i, Marked R D (d i)) :
    ∃ h, Book R H D Q d h := by
  obtain ⟨h,a,b⟩ := histories_old R names old ok
  have t i := v R (h i) (b i).1.1 (b i).1.2.1
  have ends i : atTime R m (h i) (time R (h i)) = R.pair R.zero (d i) := by
    rw [← (b i).1.2.2];exact (t i).1.2.2.2.2.1
  have lift := lift_old R names a
  refine ⟨h,a,b,of_old (project_old R names time_pr a),
    of_old (project_old R names (frame_pr m).left lift),
    of_old (project_old R names (frame_pr m).right lift),
    of_old (project_old R names (pred_pr.comp (frame_pr m).left).left lift),
    run_graph R names basic_pr,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨l,e,g,p,_⟩ := (t i).1
    rw [(b i).1.2.2] at g
    refine ⟨l,by rw [state,p,R.right_pair],_,_,?_,by rw [suffix,p,R.left_pair]⟩
    rw [← g,R.pair_unpair,R.pair_unpair];exact e
  · intro i;rw [suffix,state,ends,R.left_pair,R.right_pair];exact ⟨rfl,rfl⟩
  · intro i j lt
    obtain ⟨step,nz,out,core,audit,cmp⟩ := (t i).1.2.2.2.2.2 j lt
    have law := c R _ audit
    exact ⟨step,nz,out,R5WInternal.physical R D T law,(t i).2 j lt,(core_pair R D law.1 core).mp cmp⟩
  · intro i
    rcases R.cases_num (time R (h i)) with e | ⟨j,e⟩
    · exact ((t i).1.1.ne' e).elim
    have l : j < time R (h i) := by rw [e,R.s,R.M.lt_next_iff]
    have p := (t i).2 j l
    rw [← e,ends,R.right_pair] at p;exact p
end
end R5WHistory
