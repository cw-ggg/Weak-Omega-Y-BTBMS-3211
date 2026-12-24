import R5WPricesSlice

/-! The serialization of a double-bare column has exactly six tokens.
Deleting the common prefix leaves all frozen names in the suffix unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
open R5WCode TBMS.Native

def double (r : Nat) : Tape := [(1,0),(2,r+1),(0,0),(2,r+1),(0,0),(0,0)]

theorem cap_step (r j : Nat) : traverse (capWord (j+1) r) = traverse (capWord j r) ++ double r := by
  rw [capWord,R5WColors.stack,List.replicate_succ',R4Validity.enc_snoc,traverse_eq,
    Expr.columns,List.flatMap_append,← traverse_eq]
  have e : R5WKeys.traverse Expr.nil = [] := by rw [traverse_eq];rfl
  simp only [List.flatMap_cons,List.flatMap_nil,tape,R4Validity.entries,R5WColors.pair,List.map_cons,List.map_nil,
    R4Validity.cell,R4Validity.enc_empty,List.cons_append,List.nil_append,e]
  rfl

theorem cap_length (r j : Nat) : (traverse (capWord j r)).length = 6*j := by
  induction j with
  | zero => rw [capWord,R5WColors.stack,List.replicate_zero,R4Validity.enc_node,traverse_eq]; rfl
  | succ j ih => rw [cap_step,List.length_append,ih,show (double r).length = 6 from rfl];omega

variable {U A C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder A] [LinearOrder C]

abbrev SourceOf (V : Nat → U → U → Prop) := Old V × Num V

def viewAt (R : RawModel (Tests V)) (H : HeadData V) (x : SourceOf V) := text R H x.1 x.2

def span (H : HeadData V) (j : Nat) := num H (6*j)

def tail (R : RawModel (Tests V)) (H : HeadData V) (j : Nat) (x : SourceOf V) (i : Num V) :=
  viewAt R H x (add R (span H j) i)

structure Pure (R : RawModel (Tests V)) (H : HeadData V) where
  code : Nat → SourceOf V
  pre : ∀ j i, i < span H j → viewAt R H (code j) i = viewAt R H (code (j+1)) i
  step : ∀ j, viewAt R H (code j) (span H j) < viewAt R H (code (j+1)) (span H j)

/-- Work on the image of the complete physical text order. -/
def restrictText (d : TextOrder R H A) : TextOrder R H (Set.range (uncurry d.weight)) where
  weight x i := ⟨d.weight x i,(x,i),rfl⟩
  cmp := d.cmp
  same _ _ _ _ := Subtype.ext_iff.trans (d.same ..)

theorem onto (d : TextOrder R H A) (x : Set.range (uncurry d.weight)) :
    ∃ r i, (restrictText d).weight r i = x := by
  obtain ⟨_,⟨r,i⟩,rfl⟩ := x
  exact ⟨r,i,rfl⟩

variable (d : TextOrder R H A) (q : Pure R H)

def capText (j : Nat) := d.weight (q.code j).1 (q.code j).2

theorem increasing : StrictMono (capText d q) := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact (d.cmp ..).mpr ⟨_,q.pre j,q.step j⟩

theorem shared {j : Nat} (x : SourceOf V) (h : d.weight x.1 x.2 ∈ Set.Ico (capText d q j) (capText d q (j+1))) :
    ∀ i < span H j, viewAt R H x i = viewAt R H (q.code j) i := by
  obtain ⟨k,g,l⟩ := (d.cmp ..).mp h.2
  have b : span H j ≤ k := le_of_not_gt fun e => h.1.not_gt ((d.cmp ..).mpr
    ⟨k,fun i u => (g i u).trans (q.pre _ _ (u.trans e)).symm,l.trans_eq (q.pre _ _ e).symm⟩)
  exact fun i t => (g i (t.trans_le b)).trans (q.pre _ _ t).symm

theorem drop_lt {j : Nat} {x y : SourceOf V}
    (h : d.weight x.1 x.2 ∈ Set.Ico (capText d q j) (capText d q (j+1)))
    (g : d.weight y.1 y.2 ∈ Set.Ico (capText d q j) (capText d q (j+1)))
    (l : d.weight x.1 x.2 < d.weight y.1 y.2) : Diff (tail R H j x) (tail R H j y) := by
  obtain ⟨k,p,t⟩ := (d.cmp ..).mp l
  have b : span H j ≤ k := le_of_not_gt fun e => t.ne
    ((shared d q x h _ e).trans (shared d q y g _ e).symm)
  obtain ⟨i,e⟩ := R5WBlocks.shift_onto R _ k b
  exact ⟨i,fun u r => p _ ((R5WBlocks.shift_strict R _ r).trans_eq e),by unfold tail;rw [e];exact t⟩

structure Trim (d : TextOrder R H A) (q : Pure R H) (C : Type) [LinearOrder C] where
  alpha : Alphabet A C
  cap_eq : alpha.cap = capText d q
  decode : C → Num V → WithBot (Glyph H)
  inj : Injective decode
  represented : ∀ c, ∃ r i j, decode c = fun k => text R H r i (add R j k)
  spec : ∀ j (x : SourceOf V), decode (alpha.strip j (d.weight x.1 x.2)) = tail R H j x

theorem tapes (R : RawModel (Tests V)) (names : BareRun.Named H) :
    let row := fun z : Nat × SourceOf V => tail R H z.1 z.2
    ∃ (C : Type) (_ : LinearOrder C) (key : Nat × SourceOf V → C),
      (∀ x y, key x < key y ↔ Diff (row x) (row y)) ∧ (∀ x y, key x = key y ↔ row x = row y) := by
  intro f
  apply R5WKeys.realize R names
  intro x y
  have v (x : Nat × SourceOf V) : Calc H {nat} (fun k => add R (span H x.1) k) :=
    sum_test R names (Eval.constant H _) (Eval.number H (a := id) (.inl rfl))
  have h (x : Nat × SourceOf V) := get_test R names (i := fun _ => x.2.2) (Eval.constant H _) (v x)
  have t (x : Nat × SourceOf V) := lt_test R names (v x) (Eval.constant H (len R x.2.2))
  exact ((glyph_test R names (x := fun _ => x.2.1) (y := fun _ => y.2.1)
    (Term.const H (.old x.2.1.property)) (Term.const H (.old y.2.1.property)) (h x) (h y)).pad (t x) (t y)).lt

theorem trim (names : BareRun.Named H) (all : ∀ x, ∃ r i, d.weight r i = x) :
    ∃ (C : Type) (_ : LinearOrder C), Nonempty (Trim d q C) := by
  obtain ⟨C,o,f,lt,eq⟩ := tapes R names
  let S := Set.range f
  have orig (x : A) : ∃ s : SourceOf V, d.weight s.1 s.2 = x := by
    obtain ⟨r,i,e⟩ := all x;exact ⟨(r,i),e⟩
  let read := fun j (x : SourceOf V) => (⟨f (j,x),(j,x),rfl⟩ : S)
  let erase := fun j x => read j (orig x).choose
  have mono (j) : StrictMonoOn (erase j) (Set.Ico (capText d q j) (capText d q (j+1))) := by
    intro x hx y hy l
    apply (lt (j,(orig x).choose) (j,(orig y).choose)).mpr
    exact drop_lt d q (x := (orig x).choose) (y := (orig y).choose)
      (by rw [(orig x).choose_spec];exact hx) (by rw [(orig y).choose_spec];exact hy)
      (by rw [(orig x).choose_spec,(orig y).choose_spec];exact l)
  let decode := fun x : S => tail R H x.property.choose.1 x.property.choose.2
  refine ⟨S,inferInstance,⟨⟨_,increasing d q,erase,mono⟩,rfl,decode,?_,?_,?_⟩⟩
  · intro x y h
    exact Subtype.ext (x.property.choose_spec.symm.trans (((eq _ _).mpr h).trans y.property.choose_spec))
  · intro c; exact ⟨_,_,_,rfl⟩
  intro j x
  let y := (orig (d.weight x.1 x.2)).choose
  have same : viewAt R H y = viewAt R H x := (d.same ..).mp (orig _).choose_spec
  have e : decode (read j y) = tail R H j y := (eq _ (j,y)).mp (read j y).property.choose_spec
  exact e.trans (funext fun i => congrFun same _)
end
end R5WPrices
