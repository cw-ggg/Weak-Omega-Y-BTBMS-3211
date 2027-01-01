import R5ZHZYCoverNative
/-! 对解码出的词另加检查。检查不施加于整条历史的所有中间点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZHZYCover
open R5WCode R5KProgram R5WEqualityWindow R5ZFullPairRank
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open TBMS.Native Encodable Denumerable
noncomputable section

structure Screen where
  keep : ℕ → Prop
  pr : PrimrecPred keep
  bit : BitTest (fun i _ => keep i)

namespace Screen
variable (S : Screen)

def accepts (i : ℕ) : Prop := 0 < i ∧ carrier 1 (check 1) i ∧ S.keep (physical 1 i)

theorem recursive : PrimrecPred S.accepts := by
  have h : Primrec (physical 1) := Primrec.encode.comp (Primrec.option_getD.comp
    (pr_read _ (pr_check 1)) (Primrec.const Expr.nil))
  exact (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id).and
    ((pr_carrier _ (pr_check 1)).and (S.pr.comp h))

def pass {N : Type} (W : ℕ → N → N → Prop) (x : N) := W (indexOf S.bit.program) x x

def domain : Raw.Pred := fun {_} _ _ {W} R i =>
  i ≠ R.zero ∧ Descent.inside W full.dom i ∧ S.pass W (value decoder R i)

theorem compile : ∃ T : BitTest (fun i _ => S.accepts i),
    ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
      (R : RawModel W) (i : N), W (indexOf T.program) i i ↔ S.domain R i := by
  have t : Raw.PRPred S.domain := (Raw.PR.id.eq Raw.PR.zero).neg.and
    ((call_pr _ full.domain.bounded Raw.PR.id Raw.PR.id).and
      (call_pr _ S.bit.bounded (value_pr decoder) (value_pr decoder)))
  obtain ⟨T,h⟩ := Finite.uniformTest (r := fun i _ => S.accepts i) (t.pre Raw.PR.id.left) (by
    intro i j
    let M := RawModel.standardModel
    change S.domain M (M.left (M.pair i j)) ↔ _
    rw [M.left_pair,domain,full.inside,value_std,pass,S.bit.std]
    exact and_congr_left' Nat.pos_iff_ne_zero.symm)
  exact ⟨T,fun R i => (h R i i).trans (by rw [R.left_pair])⟩

def dom := some (indexOf S.compile.choose.program)

theorem inside {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
    (R : RawModel W) (i : N) : Descent.inside W S.dom i ↔ S.domain R i := S.compile.choose_spec R i

theorem std (i : ℕ) : Descent.inside standard S.dom i ↔ S.accepts i := S.compile.choose.std i i

def order : Declared.Order where
  dom := S.dom
  rel := full.rel
  domain_dec := (S.recursive.of_eq fun i => (S.std i).symm).computablePred
  edge_dec := by
    have d := S.recursive
    refine ((d.comp Primrec.fst).and ((d.comp Primrec.snd).and
      ((pr_earlier 1 (pr_check 1)).comp Primrec.fst Primrec.snd))).computablePred.of_eq ?_
    intro z; simp only [Descent.restrict,S.std,full.spec.rel]
  wo := by
    let Q := full.order valid
    letI : IsWellOrder _ (Height.relation Q) := Q.wo
    let f : (fun x y : {i // Descent.inside standard S.dom i} => standard full.rel x.val y.val) ↪r
        Height.relation Q := {
      toFun := fun x => ⟨x.val,(full.inside _).mpr ((S.std _).mp x.property).2.1⟩
      inj' := fun _ _ h => by have e := congrArg Subtype.val h; exact Subtype.ext e
      map_rel_iff' := Iff.rfl }
    exact f.isWellOrder

theorem total {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V) :
    IsStrictTotalOrder {i // Descent.inside (Eliminate.relation H) S.dom i}
      (fun x y => Eliminate.relation H full.rel x.val y.val) := by
  letI : Nonempty (Num V) := ⟨(BareNumbers.numbers H).zero⟩
  have m := Bare.Reglue.arithmetic H
  obtain ⟨A,o,z,s,p,_⟩ := m.pa
  obtain ⟨_,u⟩ := m.existsSet
  obtain ⟨l,t,R,_⟩ := RawModel.of_raw A o z s p (m.ti_with u)
  let f (x : {i // Descent.inside (Eliminate.relation H) S.dom i}) :
      {i // Descent.inside (Eliminate.relation H) full.dom i} :=
    ⟨x.val,((S.inside R _).mp x.property).2.1⟩
  have g := guardTest.head H
  exact { irrefl := fun x => g.irrefl (f x)
          trans := fun x y z => g.trans (f x) (f y) (f z)
          trichotomous := fun x y h t => by
            have e := congrArg Subtype.val (g.trichotomous (f x) (f y) h t)
            exact Subtype.ext e }

variable {k b : ℕ}

def embedding (ok : ∀ x : Earlier k b, S.keep (encode (R4Validity.enc x.val.val))) :
    pred (branch k b).val ↪r Height.relation S.order where
  toFun x := ⟨history x,(S.std _).mpr ⟨(history_spec x).1,
    Option.isSome_iff_exists.mpr ⟨_,(history_spec x).2⟩,by rw [output];exact ok x⟩⟩
  inj' := by
    intro x y h
    have a : history x = history y := congrArg Subtype.val h
    have e := (history_spec x).2
    rw [a,(history_spec y).2] at e
    exact Subtype.ext (Subtype.ext (R4Validity.enc_injective (Option.some.inj e.symm)))
  map_rel_iff' := by
    intro x y
    exact (full.spec.rel _ _).trans (compare x y)

/-- 物理条件可以只给出种子和每次真实展开的保持性。 -/
theorem checked {P : BTBMS.Forest → Prop} (start : P (slots k b))
    (step : ∀ {x y : BTBMS.Forest} {n : ℕ}, BTBMS.IsStd x → x ≠ .empty →
      BTBMS.expand x n = some y → P x → P y)
    (sound : ∀ x, BTBMS.IsStd x → P x → S.keep (encode (R4Validity.enc x)))
    (x : Earlier k b) : S.keep (encode (R4Validity.enc x.val.val)) := by
  apply sound _ x.val.property
  have transfer {u v : Expr} (s : TBMSY.BTBMS.NER.Raw.Step u v) :
      (∃ t, BTBMS.IsStd t ∧ P t ∧ R4Validity.enc t = v) →
       ∃ t, BTBMS.IsStd t ∧ P t ∧ R4Validity.enc t = u := by
    rintro ⟨t,g,p,rfl⟩
    obtain ⟨ne,n,e⟩ := s
    rw [R4Validity.fs_eq (BTBMS.Closure.std_inL g)] at e
    obtain ⟨y,a,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨y,.expand _ g a,step g (by rintro rfl;exact ne R4Validity.enc_empty) a p,rfl⟩
  have h := (subtree k b x.val).mp x.property
  have go {u v : Expr} (l : Relation.TransGen TBMSY.BTBMS.NER.Raw.Step u v) :
      (∃ t, BTBMS.IsStd t ∧ P t ∧ R4Validity.enc t = v) →
       ∃ t, BTBMS.IsStd t ∧ P t ∧ R4Validity.enc t = u := by
    induction l with
    | single e => exact transfer e
    | tail _ e ih => exact fun a => ih (transfer e a)
  obtain ⟨_,_,p,e⟩ := go h ⟨_,(spelling k b) ▸ (branch k b).val.property,start,rfl⟩
  exact R4Validity.enc_injective e ▸ p

end Screen
end
end R5ZHZYCover
