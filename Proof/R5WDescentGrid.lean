import R5WDescentTerminal
import R5WClockGrid

/-! Stamps for the sparse list of actual cuts across the five clock rows. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open BoundedDef HullTriangle HeadClock R5WClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] {n : ℕ} {P : Finset U} {N : Num V} {D : PacketTower.Data H (n+2) N}

/-- The active predicate is the image of the actual cut list, not the interval
of all intervening clock cells. -/
theorem gridEvents (S : R5WClock.Schedule D P 5) (atCut : E → Clock H n)
    (inc : StrictMono atCut)
    (active : Def V {id} (fun u => ∃ e, S.start (place (atCut e)) = u)) :
    ∃ C : Events V E, Stamped C ∧ C.code = fun e => S.start (place (atCut e)) := by
  let code := fun e => S.start (place (atCut e))
  have lt (g t) : Mem V (code g) (code t) ↔ g < t :=
    S.start_iff.trans (place_strict.lt_iff_lt.trans inc.lt_iff_lt)
  have low (e) : Mem V (code e) D.c := (D.stage _ (S.inside _)).2
  let I := {u : U // Mem V u D.c}
  let unit := fun z : I => z.val
  have test : Def V {unit} (fun z => ∃ e, code e = z.val) := by
    apply active.comp unit
    rintro _ (h : _ = id)
    rw [h]; exact .inl rfl
  obtain ⟨b,sub,eq⟩ := test.separate H D.c (fun z => z.property)
  refine ⟨⟨code,b,?_,?_⟩,lt,rfl⟩
  · intro u
    exact ⟨fun t => (eq ⟨u,sub _ t⟩).mp t,by
      rintro ⟨e,rfl⟩
      exact (eq ⟨_,low e⟩).mpr ⟨e,rfl⟩⟩
  · have t : Term {code} code := .inl rfl
    exact (Def.mem (Term.snd {code} code) (t.fst code)).neg.congr fun z =>
      (not_congr (lt z.2 z.1)).trans not_lt

noncomputable def stamp (S : R5WClock.Schedule D P 5) (r : Fin 5) (k : Cut H n) (s : Slot H) :=
  S.start (place (toLex (r,toLex (k,s))))

theorem stamp_lt (S : R5WClock.Schedule D P 5) (r : Fin 5) (k : Cut H n) {s t : Slot H}
    (lt : s < t) : Mem V (stamp S r k s) (stamp S r k t) :=
  S.start_lt (place_strict (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Prod.Lex.lt_iff.mpr (.inr ⟨rfl,lt⟩)⟩)))

/-- All five rows can use the identical issuance and read each required earlier
slot. This statement quantifies over the packet after choosing the name. -/
theorem gridIssue (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData)
    (s : Slots M.toHeadData) {d : Num V → Old V} {g : Old V}
    (rep : Represents M.toHeadData g d) (b : O M.toHeadData) :
    ∃ a, Issued M.toHeadData a g ∧ b < a ∧
      ∀ {N : Num V} {D : PacketTower.Data M.toHeadData (n+2) N} {P : Finset U}
        (S : R5WClock.Schedule D P 5) (r : Fin 5) (k : Cut M.toHeadData n),
        let t := stamp S r k
        Mem V (t (prepare _)) (t (issue a)) ∧ Mem V (t (issue a)) (t (merge _)) ∧
        ∀ i j u, s.atSlot (d i) j u → Mem V (t (issue u)) (t (issue a)) := by
  obtain ⟨a,h,e,l⟩ := issueAbove M names s rep b
  exact ⟨a,h,e,fun S r k => ⟨stamp_lt S r k (prepare_lt _),stamp_lt S r k (issue_lt _),
    fun i j u m => stamp_lt S r k (issue_strict (l i j u m))⟩⟩

#print axioms gridEvents
#print axioms stamp_lt
#print axioms gridIssue
end R5WDescent
