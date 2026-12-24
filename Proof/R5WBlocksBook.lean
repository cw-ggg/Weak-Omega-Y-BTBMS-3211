import R5WBlocksKeys

/-! Every frame of a single old book is split using the same scan. The
additional sibling test concerns only ordinary standard descendants. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Second Classical R5KProgram R5WHistory R4Forest
open OmegaY.PTO.Gap Thin Reduct R5WDescent R5WSeed Function R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open scoped R5WBlocks.Standard R5WCode
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {T : BitTest (good m)} {d : Num V → Num V}

/-- This is the remaining *standard* sibling invariant. The two texts
use the same target base. Each entry retains its complete attached tree. -/
def Siblings (m : Nat) := ∀ x, Relation.TransGen TBMSY.BTBMS.NER.Raw.Step x (WeakE.Fn m) →
  ∀ (i j : Nat) (a : i < x.columns.length) (b : j < x.columns.length), i < j →
  x.columns[i].entries = [] → x.columns[j].entries = [] →
    Standard.text (i+j) (StdM.pair (Encodable.encode x) j) ≤
    Standard.text (i+j) (StdM.pair (Encodable.encode x) i)

theorem siblings_std (D : Decoder m) (s : Siblings m) (x : TBMS.Native.Expr)
    (p : Relation.TransGen TBMSY.BTBMS.NER.Raw.Step x (WeakE.Fn m)) :
    Decreasing StdM D (Encodable.encode x) := by
  rw [Decreasing,len_expr]
  intro i a j b l q r
  have root : Standard.Root (StdM.pair (Encodable.encode x) j) := by
    refine ⟨?_,r⟩
    rw [Standard.base,StdM.right_pair,StdM.left_pair,len_expr]; exact b
  rw [Standard.lt_text D _ _ (i+j) root (by rw [Standard.base,Standard.base,
    StdM.right_pair,StdM.right_pair])]
  apply not_lt.mpr
  rw [sees_iff,get_expr _ _ a,len_col] at q
  rw [sees_iff,get_expr _ _ b,len_col] at r
  exact s x p i j a b l (List.length_eq_zero_iff.mp q) (List.length_eq_zero_iff.mp r)

def audit (D : Decoder m) (s : Siblings m) : Extra m :=
  ⟨fun B x => Guard B D x ∧ Decreasing B D x,(guard_pr D).and (decreasing_pr D),
    fun x h => ⟨guard_std D _,siblings_std D s x h⟩⟩

theorem tight (s : Siblings m) (c : Certified D T) (l : D.Linear) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (audit E s) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,o,a,b,u,v,w,t⟩ := tighten D (audit D s) c l
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,?_⟩
  have eq : EntryLT B E = EntryLT B D := by
    funext x y; rw [EntryLT,EntryLT,b]
  simpa only [audit,Guard,Triple,Decreasing,OuterLT,ltCol,EarlierCol,eq] using h

theorem rows_old (names : BareRun.Named H) {h : Num V → Num V} {Q : Extra m}
    (book : Book R H D Q d h) :
    ∃ g : Scan.Grid H R roots len,
      Admissible H (fun z => g.row (state R m (h (R.left z)) (R.right z))) ∧
      NumGraph V (fun z => total R (state R m (h (R.left z)) (R.right z))) := by
  obtain ⟨g⟩ := roots.grid len R names (len_pr Raw.PR.id)
  obtain ⟨_,w⟩ := book.words
  have words := R5WLogic.precomp H w (R5WLogic.numeral_graph H)
  refine ⟨g,g.rule.map words (fun z => g.read _),?_⟩
  have f := roots.count_pr.comp (Raw.PR.id.pair (len_pr Raw.PR.id))
  have old := project_old R names f words
  exact R5WHistory.of_old old

section Base
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
  (A : RawModel W) {u x p t : N}

theorem snoc (h : Core A D u) (l : x ≤ u) (e : x = A.S (A.pair p t)) :
    p < x ∧ len A x = A.S (len A p) ∧ get A x (len A p) = t ∧ Agree A x p (len A p) := by
  have pos : A.zero < x := by rw [e,lt_next]; exact zero_le A _
  obtain ⟨q,a,v,_,r,eq⟩ := (h x l).1.2.2.resolve_left pos.ne'
  have g := A.succ_injective (r.symm.trans e)
  have f := congrArg A.left g
  have b := congrArg A.right g
  rw [A.left_pair,A.left_pair] at f
  rw [A.right_pair,A.right_pair] at b
  subst q v
  exact ⟨a,eq⟩

theorem origin_root (h : Core A D (R5WHistory.origin A m)) :
    roots.sees A (R5WHistory.origin A m) A.zero := by
  unfold R5WHistory.origin at *
  obtain ⟨q,_,_,e⟩ := snoc A h le_rfl rfl
  obtain ⟨_,w,s,_⟩ := snoc A h q.le rfl
  have z := le_antisymm (h A.zero (zero_le A _)).1.1 (zero_le A _)
  rw [z] at s
  rw [sees_iff,e _ (by rw [w,lt_next]; exact zero_le A _),s,z]
end Base

theorem tracked (names : BareRun.Named H) (c : Certified D T) {Q : Extra m} (v : Verified D Q)
    (old : Admissible H (OldInduction.old H ∘ d)) (ok : ∀ i, Marked R D (d i)) :
    ∃ h, Book R H D Q d h ∧ ∃ g : Scan.Grid H R roots len,
      Admissible H (fun z => g.row (state R m (h (R.left z)) (R.right z))) ∧
      ∀ i t, t < time R (h i) →
        let x := state R m (h i) (R.S t)
        let y := state R m (h i) t
        ∃ j, j < total R y ∧ (∀ k < j, k < total R y ∧ k < total R x ∧ EqualSlice R x y k) ∧
          (j < total R x → OuterLT R D (recAt R x j) (recAt R y j)) := by
  obtain ⟨h,b⟩ := histories R names c v old ok
  obtain ⟨g,l,_⟩ := rows_old R names b
  refine ⟨h,b,g,l,?_⟩
  intro i t a x y
  have step := (v R _ (b.least i).1.1 (b.least i).1.2.1).1.2.2.2.2.2 t a
  obtain ⟨_,_,_,cy,check,edge⟩ := step
  have cx := (c R x check).1
  have lt : WordLT R D x y := by
    rcases le_total x y with e|e
    · exact ((cy x e).2 y le_rfl).mp edge
    exact ((cx x le_rfl).2 y e).mp edge
  have py : R.zero < len R y → roots.sees R y R.zero := by
    rcases R.cases_num t with eq|⟨k,e⟩
    · have z : y = R5WHistory.origin R m := by unfold y; rw [eq,(b.start i).2.1]
      change Core R D y at cy
      rw [z] at cy ⊢; exact fun _ => origin_root R cy
    have q : k < time R (h i) := (((lt_next R).mpr (le_refl k)).trans_eq e.symm).trans a
    unfold y
    rw [e]
    exact R5WBlocks.origin R (b.next i k q).2.2.2.1
  obtain ⟨j,l',p,f⟩ := first_from_root R py lt
  exact ⟨j,l',p,fun u => outer_first R cx u l' (f u)⟩

/-- The keys given here compare all exterior cells. Interior keys are
not used by Forest. Their genuine extension is required by `input`. -/
theorem verified_forest (names : BareRun.Named H) (c : Certified D T) {s : Siblings m}
    (v : Verified D (audit D s)) (old : Admissible H (OldInduction.old H ∘ d))
    (ok : ∀ i, Marked R D (d i)) {J : Type} (size : Old V → J) :
    ∃ h, Book R H D (audit D s) d h ∧ ∃ (K : Type) (_ : LinearOrder K) (key : Old V → K),
      Realizes R d H D key ∧
      ∃ F : Forest H D d (⟨member H R d,fun _ => (),key,size⟩ : Table (Old V) Unit K J),
        F.len = total R ∘ d ∧ F.kid = kid H R d ∧
        (∀ i j, (letI := numOrder H; j < F.len i) → member H R d (F.kid i j)) := by
  obtain ⟨h,b⟩ := histories R names c v old ok
  obtain ⟨K,inst,key,p⟩ := keys R D d H (fun i => (b.finalCheck i).1)
  obtain ⟨F,l,e⟩ := forest R d (⟨member H R d,fun _ => (),key,size⟩ : Table (Old V) Unit K J)
    names c ok (fun i => (b.finalCheck i).2) p
  refine ⟨h,b,K,inst,key,p,F,l,e,?_⟩
  intro i j a
  rw [e]
  rw [l] at a
  apply cover
  exact (congrFun (congrFun R.less j) _).mp ((num_lt names _ _).mpr a)

end
end R5WBlocks
