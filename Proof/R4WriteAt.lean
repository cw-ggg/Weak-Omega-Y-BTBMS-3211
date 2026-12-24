import R4Write
import R4SearchInterface

/-! Selected-head interface. Adapters to the public search contract. -/
set_option autoImplicit false
namespace WeakE.Cover.Write
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice LetterBridge
open LetterHeight (Row physical letters)

/-- Only a nonempty outer head prefix is requested. -/
def CutHeads : Prop := ∀ {b : Expr} {c d : Column}, Generated (b.snoc d) → c ≠ .nil →
  c.entries <+: d.entries → Relation.ReflTransGen Raw.Step (b.snoc c) (b.snoc d)

private theorem prefix_cmp (b : Expr) (x : Nat) (r t : Row) :
    ExprLt (b.snoc (physical x r)) (b.snoc (physical x (r ++ t))) ∨
      b.snoc (physical x r) = b.snoc (physical x (r ++ t)) := by
  cases t with
  | nil => exact .inr (by rw [List.append_nil])
  | cons h t =>
    left
    apply lt_after_prefix b []
    rw [columnCmp,column_comparators,LetterHeight.entries_physical,LetterHeight.entries_physical,
      List.map_append]
    induction r with
    | nil => rfl
    | cons e r ih =>
      have eq : entryCmp (LetterHeight.entry x e) (LetterHeight.entry x e) = .eq := by
        simp [entryCmp, (cmp_eq_iff _ _).mpr (rfl : (LetterHeight.entry x e).2 = _)]
      rw [List.map_cons, List.map_cons, List.cons_append, lexRun,eq]; exact ih

private theorem select (cut : CutHeads) (Z : Segment) (b : Expr) (s P : Row) (p : Nat)
    (a : Letter) (shape : Shape Z) (eq : Z.val = b.snoc (physical b.columns.length s))
    (r : Readable b.columns.length s) (pre : P ++ [(p,a)] <+: s) :
    Active b p (physical b.columns.length P) a ∧
      Relation.ReflTransGen Raw.Step (source b p (physical b.columns.length P) a) Z.val := by
  let x := b.columns.length
  let Q := P ++ [(p,a)]
  have red := r.read Q pre
  have nc : physical x Q ≠ .nil := by simp [Q,physical_snoc]
  have mem : (p,a) ∈ s := pre.subset (by simp)
  have path : Relation.ReflTransGen Raw.Step (b.snoc (physical x Q)) Z.val := by
    have g := Z.property.1
    rw [eq] at g ⊢
    exact cut g nc (by rw [LetterHeight.entries_physical,LetterHeight.entries_physical]; exact pre.map _)
  have e : source b p (physical x P) a = b.snoc (physical x Q) := by rw [show Q = _ from rfl,physical_snoc]; rfl
  refine ⟨⟨?_,⟨_,r.read P ((List.prefix_append _ _).trans pre)⟩,r.parent _ mem,?_,r.good _ mem⟩,e ▸ path⟩
  · have gen : Generated (b.snoc (physical x Q)) := by
      obtain ⟨n,h⟩ := Z.property.1
      exact ⟨n,path.trans h⟩
    have below : ExprLt (b.snoc (physical x Q)) E ∨ b.snoc (physical x Q) = E := by
      obtain ⟨t,ht⟩ := pre
      have he : Z.val = b.snoc (physical x (Q ++ t)) := by rw [eq,show Q ++ t = s from ht]
      have l := prefix_cmp b x Q t
      rw [← he] at l
      rcases l with l | l
      · left
        rcases Z.property.2 with z | z
        · exact _root_.trans l z
        · rw [← z]; exact l
      · rw [l]; exact Z.property.2
    refine ⟨⟨_,gen,below⟩,e.symm,?_⟩
    intro i c h
    change (b.columns ++ [physical x Q])[i]? = some c at h
    by_cases hi : i < b.columns.length
    · apply shape
      rw [eq,Expr.columns,List.getElem?_append_left hi]
      rwa [List.getElem?_append_left hi] at h
    · have bound := (List.getElem?_eq_some_iff.mp h).choose
      simp only [List.length_append,List.length_singleton] at bound
      have ei : i = b.columns.length := by omega
      subst i
      rw [List.getElem?_concat_length] at h
      obtain rfl := Option.some.inj h
      exact ⟨⟨_,red⟩,fun _ => nc⟩
  · unfold Q at red
    rw [physical_snoc] at red
    generalize height b.columns.length a = H, letters (P ++ [(p,a)]) = w at red
    cases red with
    | add _ _ fst _ => exact fst

/-- The public search contract, using an ordinary outer head cut and local splits. -/
theorem writeAt (cut : CutHeads) (split : ∀ b p, SplitAt b p) : Search.WriteAt := by
  intro Z b x s i hi v shape len eq r ne desc ok
  subst x
  have pre : s.take i ++ [(s[i].1,s[i].2)] <+: s := by
    rw [Prod.mk.eta,← List.take_succ_eq_append_getElem hi]
    exact List.take_prefix _ _
  obtain ⟨h,path⟩ := select cut Z b s _ _ _ shape eq r pre
  have ctrl := (write (split _ _) h ne desc (fun z hz => (ok z hz).2)
    (fun z hz => (ok z hz).1)).2
  rw [physical_put] at ctrl
  exact ctrl.to_reflTransGen.trans path

#print axioms writeAt
end WeakE.Cover.Write
