import R5WChangesWord

/-! Remove equal complete heads, keep both cursors fixed, or compare
against the first unconsumed head. The body is retained in every case. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R5WModelReview OneY.PairPTO.ACA
noncomputable section
variable {U I A B K S : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder I] [Zero I] {W : Nat → I → I → Prop} (R : RawModel W)
  [LinearOrder A] [LinearOrder B] [LinearOrder K]

abbrev Head (H : HeadData V) (A : Type) := WithBot (O H ×ₗ A)

def label (p : Head H A) : Label H := WithBot.map (fun x => (ofLex x).1) p

theorem label_mono : Monotone (label (H := H) (A := A)) := by
  intro p q l
  cases p using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe p =>
    cases q using WithBot.recBotCoe with
    | bot => exact (WithBot.bot_lt_coe p).not_ge l |>.elim
    | coe q => exact WithBot.coe_le_coe.mpr ((Prod.Lex.le_iff.mp (WithBot.coe_le_coe.mp l)).elim
        le_of_lt (fun h => h.1.le))

variable {F G : Fibre H K S}

structure Edit (R : RawModel W) (F G : Fibre H K S) (A B : Type) [LinearOrder A]
    [LinearOrder B] where
  row : Old V → I → Head H A
  new : Old V → I → Head H A
  body : Old V → B
  before : ∀ r s, G.member r → G.member s → (F.key r < F.key s ↔
    Before (row r) (row s) (body r) (body s))
  after : ∀ r s, G.member r → G.member s → (G.key r < G.key s ↔
    Before (new r) (new s) (body r) (body s))
  oldName : ∀ r, G.member r → F.name r = label (row r R.zero)
  name : ∀ r, G.member r → G.name r = label (new r R.zero)
  weak : ∀ r, G.member r → new r R.zero ≤ row r R.zero

variable {R}

/-- The changed records have the same complete reduced word. If a head
stays, only its own adjacent pair of reduced prefixes needs to be read. -/
structure Split (d : Edit R F G A B) (w : I → WithBot A) : Prop where
  slot : ∀ r, G.member r →
    (d.new r = d.row r ∧ ∀ p : O H ×ₗ A, d.row r R.zero = ↑p →
      ∃ q t l, Push q t (ofLex p).2 l ∧ Diff q w ∧ Diff w t) ∨
    (d.new r = d.row r ∘ R.S ∧ ∃ p : O H ×ₗ A, ∃ q l, d.row r R.zero = ↑p ∧ Push q w (ofLex p).2 l)

variable (d : Edit R F G A B)

theorem Edit.change (h : (∀ r, G.member r → d.new r = d.row r) ∨ ∃ w, Split d w)
    (b : Label H) : Change F G b := by
  refine ⟨fun r m e => ?_,?_,fun r s m n l => ?_⟩
  · rw [← e,d.oldName r m,d.name r m]
    exact label_mono (d.weak r m)
  · intro r s m n er es l
    apply (d.after _ _ m n).mpr
    have a := (d.before _ _ m n).mp l
    have e : label (d.row r R.zero) = label (d.row s R.zero) :=
      (d.oldName _ m).symm.trans (er.trans (es.symm.trans (d.oldName _ n)))
    have eq {p q : O H ×ₗ A} (t : d.row r R.zero = ↑p) (u : d.row s R.zero = ↑q) :
        (ofLex p).1 = (ofLex q).1 := by rw [t,u] at e; exact WithBot.coe_eq_coe.mp e
    rcases h with all|⟨w,split⟩
    · rw [all r m,all s n]; exact a
    rcases split.slot r m with ⟨same,c⟩|⟨eat,p,v,i,t,f⟩ <;>
      rcases split.slot s n with ⟨keep,y⟩|⟨gone,q,z,j,u,g⟩
    · rw [same,keep];exact a
    · obtain ⟨p,t⟩ := WithBot.ne_bot_iff_exists.mp (show d.row r R.zero ≠ ⊥ from by
        intro o;rw [o,u] at e;exact (WithBot.coe_ne_bot e.symm))
      obtain ⟨_,_,_,f,h1,h2⟩ := c p t.symm
      have higher : q < p := Prod.Lex.lt_iff.mpr (.inr ⟨(eq t.symm u).symm,g.over f h1 h2⟩)
      exact ((head_le R a).not_gt (by rw [u,← t]; exact WithBot.coe_lt_coe.mpr higher)).elim
    · obtain ⟨q,u⟩ := WithBot.ne_bot_iff_exists.mp (show d.row s R.zero ≠ ⊥ from by
        intro o;rw [t,o] at e;exact (WithBot.coe_ne_bot e))
      obtain ⟨_,_,_,g,h1,h2⟩ := y q u.symm
      have higher : p < q := Prod.Lex.lt_iff.mpr (.inr ⟨eq t u.symm,f.over g h1 h2⟩)
      rw [keep]
      exact head_lt R ((d.weak _ m).trans_lt (by rw [t,← u];exact WithBot.coe_lt_coe.mpr higher))
    rw [eat,gone]
    apply strip R a
    rw [t,u]
    exact congrArg WithBot.some (ofLex.injective (Prod.ext (eq t u) (f.unique g)))
  rw [d.name r m,d.name s n]
  exact label_mono (head_le R ((d.after _ _ m n).mp l))
end
end R5WChanges
