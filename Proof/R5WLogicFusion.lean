import R5WDescentFusion

/-! Pointwise fusion along a cofinal old-ordinal coordinate. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion R5WDescent HullClosure
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {i : ℕ} {ex : Bool} [LinearOrder E] {C : Events V E} {d : E → Num V → Old V}

/-- A cofinal coordinate. Its range can skip old ordinals. -/
structure Unbounded (H : HeadData V) (C : Events V E) where
  index : E → O H
  small : Eval V {C.code} mark index
  mono : Monotone index
  high : ∀ a, ∃ e, a < index e

namespace Unbounded
variable (F : Unbounded H C)

def Stable (d : E → Num V → Old V) (n : Num V) (z : Cut H) :=
  ∃ r, ∀ e, z.val < (F.index e).val → d e n = r

theorem stable_def (w : Readable C d) :
    Def V (up {nat} label) (fun z => F.Stable d z.1 z.2) := by
  let Γ := up {nat (V := V)} (label (H := H))
  let Δ := up Γ (old (V := V))
  let Θ := up Δ C.code
  let n : Term {nat} (nat (V := V)) := .inl rfl
  have later : Def V Θ (fun z => z.1.1.2.val < (F.index z.2).val) := by
    have f : Eval V Θ mark (fun z => F.index z.2) := by
      apply Eval.comp F.small Prod.snd
      rintro _ rfl
      exact Term.snd _ _
    exact f.bind (bounded H) (S := fun z => z.1.1.1.2.val < z.2.val)
      (Def.mem ((((Term.snd {nat} label).fst old).fst C.code).fst mark) (Term.snd _ _))
  have read : Def V Θ (fun z => d z.2 z.1.1.1 = z.1.2) := by
    apply Def.comp w (fun z : ((Num V × Cut H) × Old V) × E => ((z.2,z.1.1.1),z.1.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
    · exact (Term.snd Γ old).fst C.code
    · exact ((n.fst label).fst old).fst C.code
    obtain rfl : j = C.code := hj
    exact Term.snd _ _
  exact ((later.imp read).all C.cover).ex (olds H)

/-- Every coordinate stabilizes by one common stage, for the actual nonstandard
natural numbers of the model. No graph for the sequence of thresholds is used. -/
theorem uniform (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (F : Unbounded M.toHeadData C) (w : Readable C d)
    (total : ∀ n, ∃ y, Fusion.Graph d n y) :
    ∃ e, ∀ f, e ≤ f → d f = d e := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨A,h,law,mix,_⟩ := names.arithmetic
  obtain ⟨proj⟩ := EdgeCode.projections names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H M.hc M.vl
  let R : Resources H A := ⟨ls,proj,M.no⟩
  have each (n) : ∃ z, F.Stable d n z := by
    obtain ⟨r,e,t⟩ := total n
    obtain ⟨a,ma,l⟩ := (chart H).lim _ (max_lt (gamma_lt H) (F.index e).property)
    obtain ⟨g,b⟩ := max_lt_iff.mp l
    refine ⟨⟨a,g,ma⟩,r,fun f y => t f (le_of_not_gt fun q => ?_)⟩
    exact (show F.index e < F.index f from b.trans y).not_ge (F.mono q.le)
  have mono (n) : Monotone (F.Stable d n) := by
    rintro x y l ⟨r,t⟩
    exact ⟨r,fun e m => t _ (lt_of_le_of_lt l m)⟩
  obtain ⟨z,b⟩ := R.bound _ (F.stable_def w) each mono
  obtain ⟨e,me⟩ := F.high ⟨z.val,z.property.2⟩
  refine ⟨e,fun f l => ?_⟩
  funext n
  obtain ⟨r,t⟩ := b n
  exact (t f (me.trans_le (F.mono l))).trans (t e me).symm

end Unbounded

/-- The basic issuance run, including every old ordinal as a possible slot. -/
def ordinalEvents (H : HeadData V) : Events V (O H) where
  code := mark
  bound := H.height
  cover := bounded H
  order := le_mark (x := Prod.fst) (y := Prod.snd)
    ((show Term {mark} (mark (H := H)) from .inl rfl).fst mark) (Term.snd _ _)

def ordinalRun (H : HeadData V) : Unbounded H (ordinalEvents H) where
  index := id
  small := eq_mark (x := Prod.fst) (y := Prod.snd)
    ((show Term {mark} (mark (H := H)) from .inl rfl).fst mark) (Term.snd _ _)
  mono := monotone_id
  high a := ⟨next H a,lt_next H a⟩

/-- A terminal request is already one of the registered old graphs. Both
fusion and the uniform bound on every inherited slot avoid real closure. -/
theorem fuse_issue [Nonempty E] (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (F : Unbounded M.toHeadData C) (p : Ranking M.toHeadData)
    {A : Raw (Tests V)} (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (w : Readable C d) {L K S : Type} [LinearOrder K] (a : L)
    {T : Table (Old V) L K S} {stage : E → Table (Old V) L K S}
    (lim : Limit stage T d) (s : Slots M.toHeadData) (b : O M.toHeadData)
    (adm : ∀ e, ∃ f, e ≤ f ∧ Admissible M.toHeadData (d f)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)),
      (∀ g t, g ≤ t → Improves p.rank (d t) (d g)) →
      (∀ g, (stage g).candidate D a (d g)) →
      ∃ e g α, T.candidate D a (d e) ∧ (∀ t, Improves p.rank (d e) (d t)) ∧
        Represents M.toHeadData g (d e) ∧ Issued M.toHeadData α g ∧ b < α ∧
        ∀ n j t, s.atSlot (d e n) j t → t < α := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D later earlier
  have hist := w.history names p h later
  obtain ⟨k,t⟩ := F.uniform M names w (fun n => (hist.total n).exists)
  obtain ⟨e,l,g,rep⟩ := adm k
  have read (n) : Fusion.Graph d n (d e n) :=
    ⟨k,fun f m => congrFun ((t f m).trans (t e l).symm) n⟩
  obtain ⟨α,q⟩ := issueAbove M names s rep b
  exact ⟨e,g,α,hist.candidate lim earlier read (earlier e).1,hist.improves read,rep,q⟩

#print axioms Unbounded.stable_def
#print axioms Unbounded.uniform
#print axioms ordinalEvents
#print axioms ordinalRun
#print axioms fuse_issue
end R5WLogic
