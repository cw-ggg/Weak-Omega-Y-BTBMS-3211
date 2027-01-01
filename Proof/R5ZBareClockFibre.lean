import R5ZBareClockOrder
/-! 固定宽度脚本的原始递归域与显式的弱支严格上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareClock
open OneY.PairPTO Ordinal OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap
open R5ZFullPairRank (y)
open R5ZFullPairRank.Copy (digit series)
open scoped Ordinal Classical
noncomputable section

theorem digit_gt (j : ℕ) : 2 < digit false (j+1) := by
  change 2 < (j+1+2)*2^(j+1)/2
  have l : 2 ≤ 2^(j+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  have h := Nat.mul_le_mul_left (j+1+2) l
  omega

theorem fixed_branch (n : ℕ) : ω ^ OmegaY.PTO.rho (y false n) = OmegaY.PTO.rho (y false n) := by
  rw [←OmegaY.Normalization.generated_rank]
  suffices h : R5Z.Letter.NoTwo (y false n).val from (h.epsilon (y false n).property).2
  have series' : (y false n).val.val = series false n := R5ZFullPairRank.Copy.weak false n
  rw [series,List.range_eq_range',List.range'_succ,List.map_cons] at series'
  have bound (i) (l : i ∈ (List.range' (0+1) (n+1)).map (digit false)) : 2 < i := by
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp l
    obtain ⟨i,_,e⟩ := List.mem_range'.mp m
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact digit_gt k
  constructor
  · change 1 < (y false n).val.val.length
    rw [series'];simp
  · rw [series',List.tail_cons];exact fun l => (by decide : ¬2 < 1) (bound _ l)
  rw [series',List.mem_cons];exact fun l => (Nat.lt_irrefl _) (bound _ (l.resolve_left (by decide)))

theorem narrow (m : ℕ) : block m < OmegaY.PTO.rho (y false (2*m+3)) := by
  have l := upper m
  have e := fixed_branch (2*m+3)
  have u := isPrincipal_add_omega0_opow (OmegaY.PTO.rho (y false (2*m+3)))
  rw [e] at u
  exact (limits m).2.trans_lt (u (((isNormal_opow one_lt_omega0).strictMono l).trans_eq e)
    ((one_lt_opow.mpr ⟨one_lt_omega0,(zero_le.trans_lt l).ne'⟩).trans_eq e))

def Fibre (m i : ℕ) := ((Scripts.branch 2).read startAt i).1 = m

theorem fibre_pr (m : ℕ) : PrimrecPred (Fibre m) := by
  have e : PrimrecPred ((Scripts.branch 2).legal startAt) := valid Primrec.fst Primrec.snd
  have v : PrimrecRel (fun _ : ℕ => (Scripts.branch 2).legal startAt) := e.comp Primrec.snd
  exact Primrec.eq.comp (Primrec.fst.comp (KB.Code.primrec_unpack v Primrec.id)) (Primrec.const m)

open Nat.Partrec (Code)
def test (m x _ : ℕ) := Fibre m x

theorem uniform_test : Presentation.Uniform test := by
  have e : PrimrecRel (fun _ : ℕ × ℕ × ℕ => (Scripts.branch 2).legal startAt) :=
    valid (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.eq.comp (Primrec.fst.comp (KB.Code.primrec_unpack e (Primrec.fst.comp Primrec.snd)))
    Primrec.fst

def fibreCode (m : ℕ) : Code := (Presentation.family_exists test uniform_test).choose.curry m

theorem uniform_cmp : Presentation.Uniform (fun _ => compare) := recursive.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

def presentation := Presentation.family (fun _ => compare) uniform_cmp (fun _ => order) 0

theorem programs (m : ℕ) : NoSearch (fibreCode m) ∧ NoSearch presentation.index :=
  ⟨(Presentation.family_exists test uniform_test).choose_spec.1.curry _,
    Presentation.family_noSearch _ uniform_cmp _ _⟩

theorem uniform_programs : Primrec fibreCode := Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

def domainCode (m : ℕ) := some (indexOf (fibreCode m))
def orderCode := indexOf presentation.index

theorem domain_eq (m : ℕ) : Descent.inside standard (domainCode m) = Fibre m := by
  funext x
  apply propext
  rw [domainCode,Descent.inside,standard_index]
  change (∃ k, 1 ∈ Code.evaln k (fibreCode m) (Nat.pair x x)) ↔ _
  rw [← Code.evaln_complete,fibreCode,(Presentation.family_exists test uniform_test).choose_spec.2,
    Part.mem_some_iff,test]
  by_cases h : Fibre m x <;> simp [h]

theorem order_eq : standard orderCode = compare := standard_order presentation

/-- 只接受所给宽度的真实脚本，见上游 BareGap/Width。 -/
def tree (m : ℕ) : Declared.Order where
  dom := domainCode m
  rel := orderCode
  domain_dec := by rw [domain_eq]; exact (fibre_pr m).computablePred
  edge_dec := by
    simp only [Descent.restrict,domain_eq,order_eq]
    exact (((fibre_pr m).comp Primrec.fst).and
      (((fibre_pr m).comp Primrec.snd).and (recursive))).computablePred
  wo := by
    rw [order_eq]
    letI := order
    change IsWellOrder _ (Subrel (compare) _)
    infer_instance

def nodes (m : ℕ) :
    (Scripts.branch 2).Node (startAt m) ≃ {x // Descent.inside standard (domainCode m) x} where
  toFun p := ⟨(Scripts.branch 2).write startAt m p, by
    rw [domain_eq,Fibre,KB.Branching.read_write]⟩
  invFun x := ⟨((Scripts.branch 2).read startAt x.val).2,by
    have h : Fibre m x.val := (congrFun (domain_eq m) x.val).mp x.property
    unfold Fibre at h
    have l := (Scripts.branch 2).legal_read startAt x.val
    unfold KB.Branching.legal at l
    rwa [h] at l⟩
  left_inv p := Subtype.ext (congrArg Prod.snd ((Scripts.branch 2).read_write startAt m p))
  right_inv x := by
    apply Subtype.ext
    apply (Scripts.branch 2).read_injective startAt
    rw [KB.Branching.read_write]
    have h : Fibre m x.val := (congrFun (domain_eq m) x.val).mp x.property
    unfold Fibre at h
    exact Prod.ext h.symm rfl

theorem tree_eq (m : ℕ) : (tree m).otp = block m := by
  symm
  letI := (tree m).wo
  letI := (Scripts.branch 2).order (x := startAt m) (acc m)
  unfold block Declared.Order.otp
  apply type_eq.mpr
  refine ⟨⟨nodes m,?_⟩⟩
  intro p q
  change standard (orderCode) ((Scripts.branch 2).write startAt m p)
    ((Scripts.branch 2).write startAt m q) ↔ _
  rw [order_eq]
  exact (Scripts.branch 2).lt_write startAt m p q

end
end R5ZBareClock
