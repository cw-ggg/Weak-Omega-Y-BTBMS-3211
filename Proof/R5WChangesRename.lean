import R5WChangesCut

/-! Renaming at nonstandard depth. Compare the first unequal column and
entry, then descend to its attached height only if the two names agree. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WCode
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder K] {m : Nat} (D : Decoder m)
  {x : Old V} {z t i j : Num V}

/-- All internal letters are above all external letters. Within one root
absolute and relative internal coordinates have the same comparison. -/
abbrev Symbol (H : HeadData V) := WithTop (Label H) ×ₗ Num V

def letter (H : HeadData V) (x : Old V) (t i : Num V) : Symbol H :=
  if t < i then toLex (⊤,i) else toLex (↑(lookup R H x i),R.zero)

def supported (H : HeadData V) (x : Old V) (t i : Num V) := t < i ∨ used R H x i

theorem strict_letter (h : StrictMonoOn (lookup R H x) (used R H x)) :
    StrictMonoOn (letter R H x t) (supported R H x t) := by
  intro i li j lj lt
  by_cases p : t < i
  · rw [letter,letter,if_pos p,if_pos (p.trans lt)]
    exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,lt⟩)
  rw [letter,if_neg p,letter]
  split
  · exact Prod.Lex.lt_iff.mpr (.inl (WithTop.coe_lt_top _))
  rename_i q
  exact Prod.Lex.lt_iff.mpr (.inl (WithTop.coe_lt_coe.mpr (h (li.resolve_left p) (lj.resolve_left q) lt)))

/-- The two-level lexical reading at one physical node. `key` also reads
its heights. No transitive comparison or pre-existing order embedding is required. -/
structure Render (H : HeadData V) (K : Type) [LinearOrder K] (x : Old V) (t : Num V) where
  valid : Num V → Prop
  key : Num V → K
  domain : Def V {nat} valid
  less : Def V (up {nat} nat) (fun z => key z.1 < key z.2)
  nested : ∀ a, valid a → ∀ c < len R a, ∀ j < len R (get R a c),
    let u := get R (get R a c) j
    supported R H x t (R.left u) ∧ valid (R.right u)
  read : ∀ a b, valid a → valid b →
    First R (First R (fun p q =>
      toLex (letter R H x t (R.left p), key (R.right p)) <
      toLex (letter R H x t (R.left q), key (R.right q)))) a b → key a < key b

variable {R} (r : Render R H K x t)
include r

theorem Render.lex (h : StrictMonoOn (lookup R H x) (used R H x))
    (vi : r.valid i) (vj : r.valid j) (left : ArrayOK R i) (right : ArrayOK R j)
    (sub : ∀ a < i, ArrayOK R a) (sub₂ : ∀ b < j, ArrayOK R b)
    (step : ∀ a < i, r.valid a → ∀ b < j, r.valid b →
      Tests V (indexOf D.compare.program) a b → r.key a < r.key b)
    (w : WordLT R D i j) : r.key i < r.key j := by
  apply r.read _ _ vi vj
  obtain ⟨c,cj,e,z|⟨ci,u⟩⟩ := w
  · exact ⟨_,cj,e,.inl z⟩
  refine ⟨_,cj,e,.inr ⟨ci,?_⟩⟩
  obtain ⟨k,kj,f,z|⟨ki,lt⟩⟩ := u
  · exact ⟨_,kj,f,.inl z⟩
  refine ⟨_,kj,f,.inr ⟨ki,Prod.Lex.lt_iff.mpr ?_⟩⟩
  obtain ⟨used₁,vi'⟩ := r.nested i vi _ ci _ ki
  obtain ⟨used₂,vj'⟩ := r.nested j vj _ cj _ kj
  rcases lt with a|⟨a,b⟩
  · exact .inl (strict_letter R h used₁ used₂ a)
  have ic := left.2.1 _ ci
  have d := (right_le R _).trans_lt (((sub _ ic).2.1 _ ki).trans ic)
  have jc := right.2.1 _ cj
  have g := (right_le R _).trans_lt (((sub₂ _ jc).2.1 _ kj).trans jc)
  exact .inr ⟨congrArg (letter R H x t) a,step _ d vi' _ g vj' b⟩

theorem Render.compare (names : BareRun.Named H) (strict : StrictMonoOn (lookup R H x) (used R H x))
    (vi : r.valid i) (vj : r.valid j) (ci : Core R D i) (cj : Core R D j) (lt : Earlier R i j) :
    r.key i < r.key j := by
  let M := max i j
  have core : Core R D M := by
    rcases le_total i j with h|h
    · rw [show M = j from max_eq_right h];exact cj
    rw [show M = i from max_eq_left h];exact ci
  have l : Def V {nat} (fun a => a ≤ M) := by
    have t : Term {nat} (nat (V := V)) := .inl rfl
    refine (Def.mem (Term.const M.val) t).neg.congr fun a => ?_
    rw [← not_lt,← congrFun (congrFun R.less M) a];exact not_congr (num_lt names _ _).symm
  have t : Term {nat} (nat (V := V)) := .inl rfl
  have cmp := R5WDescent.test_def names (indexOf D.compare.program) (a := Prod.fst) (b := Prod.snd)
    (t.fst nat) (Term.snd _ _)
  have snd : Def V (up {nat (V := V)} nat) (fun v => v.2 ≤ M ∧ r.valid v.2) :=
    (l.and r.domain).comp Prod.snd (by rintro _ rfl;exact Term.snd _ _)
  have bad := (l.and r.domain).and ((snd.and (cmp.and r.less.neg)).ex (numbers H))
  by_contra no
  obtain ⟨a,⟨⟨am,va⟩,b,⟨bm,vb⟩,w,fail⟩,min⟩ := leastNum H bad
    ⟨i,⟨le_max_left _ _,vi⟩,j,⟨le_max_right _ _,vj⟩,(core_pair R D ci cj).mpr lt,no⟩
  refine fail (r.lex D strict va vb (core a am).1 (core b bm).1
    (fun _ l => (core _ (l.le.trans am)).1) (fun _ l => (core _ (l.le.trans bm)).1) ?_
    (((core _ am).2 _ bm).mp w))
  intro p pa vp q qb vq f
  by_contra miss
  have e := pa
  rw [← congrFun (congrFun R.less _) _] at e
  exact min p ((num_lt names _ _).mp e) ⟨⟨pa.le.trans am,vp⟩,q,⟨qb.le.trans bm,vq⟩,f,miss⟩
end
end R5WChanges
