import R5WPoolStandard
import R5WPoolAddress

/-! Check all local triples up to the current word code and match empty roots. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5WPool
open R5WInternal R5WCode R5WBlocks OneY.PairPTO.ACA Classical R5KProgram R5WHistory
open scoped R5WBlocks.Standard R5WCode
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f : Raw.Func} {P : Raw.Pred}

def All (u : N) (p : N → Prop) := ∀ y ≤ u, ∀ b ≤ u, ∀ i < len R y, p (site R y b i)

theorem all_pr (a : Raw.PR f) (p : Raw.PRPred P) :
    Raw.PRPred (fun A z => All A (f A z) (fun t => P A (A.pair z t))) := by
  have left := Raw.PR.id.left
  have t := site_pr left.left.right left.right Raw.PR.id.right
  have run := p.pre (left.left.left.pair t)
  refine (((run.allBound (len_pr left.right)).allBound (a.comp left).succ).allBound a.succ).of_iff ?_
  intro M _ _ V B z
  simp only [All,B.left_pair,B.right_pair,B.s,B.M.lt_next_iff]

def Coherent (u : N) := All R u fun x => All R u fun y => All R u fun z =>
  Triple (CleanLT R D) x y z

theorem coherent_pr : Raw.PRPred (fun A z => Coherent A D z) := by
  have x := Raw.PR.id.left.left.right
  have y := Raw.PR.id.left.right
  have z := Raw.PR.id.right
  have p := clean_pr D x y
  have q := clean_pr D y z
  have r := clean_pr D x z
  have tri := (clean_pr D x x).neg.and ((p.imp (q.imp r)).and (p.neg.imp (q.neg.imp r.neg)))
  refine (all_pr Raw.PR.id (all_pr Raw.PR.id.left (all_pr Raw.PR.id.left.left tri))).of_iff ?_
  intro M _ _ V B u
  simp only [Coherent,All,Triple,B.left_pair,B.right_pair]

theorem coherent_std (u : Nat) : Coherent StdM D u := by
  intro x _ a _ i hi y _ b _ j hj z _ c _ k hk
  let n := 2 * (a+i+(b+j)+(c+k))
  rw [Triple,clean_std D x a i x a i n hi hi (by unfold n;omega),
    clean_std D x a i y b j n hi hj (by unfold n;omega),
    clean_std D y b j z c k n hj hk (by unfold n;omega),
    clean_std D x a i z c k n hi hk (by unfold n;omega)]
  exact ⟨lt_irrefl _,lt_trans,fun g h => not_lt.mpr ((not_lt.mp h).trans (not_lt.mp g))⟩

def Exterior (u : N) := ∀ x ≤ u, ∀ i < len R x, roots.sees R x i →
  ∀ y ≤ u, ∀ j < len R y, roots.sees R y j →
  (CleanLT R D (site R x R.zero i) (site R y R.zero j) ↔ OuterLT R D (R.pair x i) (R.pair y j))

theorem exterior_pr : Raw.PRPred (fun A z => Exterior A D z) := by
  have l := Raw.PR.id.left
  have j := Raw.PR.id.right
  have x := l.left.left.right
  have i := l.left.right
  have y := l.right
  have c := clean_pr D (site_pr x Raw.PR.zero i) (site_pr y Raw.PR.zero j)
  have p := roots.test.pre (y.pair j)
  have q := p.imp (c.iff (outer_pr D (x.pair i) (y.pair j)))
  have e := (q.allBound (len_pr j)).allBound l.left.succ
  refine (((p.imp e).allBound (len_pr j)).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V B u
  simp only [Exterior,Scan.sees,B.left_pair,B.right_pair,B.s,B.M.lt_next_iff]

theorem script_eq (a x i : Nat) (h : i < len StdM x) (p : roots.sees StdM x i) :
    R5WPool.script a x 0 i = Standard.text a (StdM.pair x i) := by
  have e (k) : present StdM (site StdM x 0 i) k ↔ active StdM (StdM.pair x i) k := by
    simp only [present,site,layer,raw,StdM.left_pair,StdM.right_pair,p,not_true,false_and,
      or_false,true_and]
    exact and_iff_right_of_imp fun t => by simpa only [StdM.left_pair,StdM.right_pair] using t.1
  apply congrArg toLex
  funext k
  by_cases t : k = 0
  · subst k
    have v : active StdM (StdM.pair x i) 0 := by
      rw [active,StdM.left_pair,StdM.right_pair,add_std,Nat.add_zero]
      exact start_in StdM h p rfl
    have n : Denumerable.ofNat TBMS.Native.Column (get StdM x i) = .nil := by
      obtain ⟨c,ec⟩ : ∃ c : TBMS.Native.Column, Encodable.encode c = get StdM x i :=
        ⟨_,Denumerable.encode_ofNat _⟩
      rw [sees_iff,← ec,len_col] at p
      rw [← ec,Denumerable.ofNat_encode]
      cases c with
      | nil => rfl
      | snoc => simp [TBMS.Native.Column.entries,show StdM.zero = 0 from rfl] at p
    simp only [v,if_true,Standard.read,Standard.rawCol,colAt,StdM.left_pair,StdM.right_pair,
      add_std,Nat.add_zero,n]
    rfl
  simp only [if_neg t,e,Standard.read,Standard.base,Standard.rawCol,colAt,
    StdM.left_pair,StdM.right_pair,add_std,Nat.zero_add]

theorem exterior_std (u : Nat) : Exterior StdM D u := by
  intro x _ i hi p y _ j hj q
  have r : Standard.Root (StdM.pair y j) :=
    ⟨by simp [Standard.base,StdM.left_pair,StdM.right_pair,hj],q⟩
  rw [show StdM.zero = 0 from rfl,clean_std D x 0 i y 0 j (i+j) hi hj (by omega),
    script_eq _ _ _ hi p,script_eq _ _ _ hj q,Standard.lt_text D _ _ (i+j) r
      (by simp only [Standard.base,StdM.right_pair,le_refl])]

def extra : Extra m where
  check A u := Coherent A D u ∧ Exterior A D u
  pr := (coherent_pr D).and (exterior_pr D)
  std _ _ := ⟨coherent_std D _,exterior_std D _⟩
end
end R5WPool
