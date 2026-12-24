import R5WReselectReviewBody
import R5WReselectSend

/-! 独立交叉验算。原始种子生成域、普通展开和按语法比较的全部标准前项。 -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
namespace R5WEqualityAudit
open OmegaY.Expansion OmegaY.Expansion.Dynamics
open R5WReselect R5WReselectReview
noncomputable section

abbrev GeneratedUnion := {s : Dynamics.Expr // ∃ n : ℕ, Dynamics.Path (Dynamics.seed n) s}
abbrev lex (s t : GeneratedUnion) := List.Lex (· < ·) s.val.val t.val.val

theorem native_domain : OmegaY.PTO.omegaType =
    @Ordinal.type GeneratedUnion lex omegaY_generated_isWellOrder := rfl

theorem seed_values (n : ℕ) : (Dynamics.seed n).val = [1, n + 2] := rfl

theorem step_run (s t : Dynamics.Expr) : Dynamics.Step s t ↔
    t.val ≠ [] ∧ ∃ k, OmegaY.Expansion.expand t.val k = .ok s.val :=
  Dynamics.step_iff_run s t

def forest : BTBMS.Forest := .node [[],[(0,.node [[(1,.empty),(1,.empty)],[(2,.empty)]])]]

theorem forest_eq : point.val = forest := by
  apply R4Validity.enc_injective
  rw [point_code]
  simp only [forest, R4Validity.enc_node, List.map_cons, List.map_nil, R4Validity.col,
    R4Validity.cell, R4Validity.enc_empty]
  rfl

open R4Validity TBMSY.BTBMS.NER in
theorem expansion : ((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
    (fun x => BTBMS.expand x 1) = some forest := by
  have replay : ((Raw.fs (enc (BTBMS.seed 3)) 2).bind (fun x => Raw.fs x 1)).bind
      (fun x => Raw.fs x 1) = some (enc forest) := by
    rw [enc_seed]
    simp only [forest, enc_node, List.map_cons, List.map_nil, col, cell, enc_empty]
    decide +kernel
  obtain ⟨y, h, hy⟩ := Option.bind_eq_some_iff.mp replay
  obtain ⟨x, hx, hxy⟩ := Option.bind_eq_some_iff.mp h
  rw [fs_eq (BTBMS.Closure.std_inL (.seed 3))] at hx
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [fs_eq (BTBMS.Closure.std_inL (.expand 2 (.seed 3) ha))] at hxy
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hxy
  rw [fs_eq (BTBMS.Closure.std_inL (.expand 1 (.expand 2 (.seed 3) ha) hb))] at hy
  obtain ⟨c,hc,e⟩ := Option.map_eq_some_iff.mp hy
  rw [ha, Option.bind_some, hb, Option.bind_some, hc, enc_injective e]

/-- 逐次拆开普通展开，由原始生成规则重建标准性。 -/
theorem generated : BTBMS.IsStd forest := by
  obtain ⟨b, h, hb⟩ := Option.bind_eq_some_iff.mp expansion
  obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp h
  exact .expand 1 (.expand 1 (.expand 2 (.seed 3) ha) hab) hb

def address : BTBMS.Std := ⟨forest, generated⟩

theorem point_eq : point = address := Subtype.ext forest_eq

/-- 直接用两部件给出原始域上的序型与同构。 -/
theorem direct :
    ∃ w : IsWellOrder {x : BTBMS.Std // BTBMS.Std.lt x address}
        (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x address)),
      @Ordinal.type GeneratedUnion lex omegaY_generated_isWellOrder = @Ordinal.type _ _ w ∧
      Nonempty (lex ≃r Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x address)) := by
  rw [← point_eq]
  exact send_endpoint Paid.sendProof

/-- 绕开 send_endpoint 和 actual_body，从两个参数重新装配。 -/
theorem independent :
    ∃ w : IsWellOrder {x : BTBMS.Std // x.val < forest}
        (fun a b => a.val.val < b.val.val),
      @Ordinal.type GeneratedUnion lex omegaY_generated_isWellOrder = @Ordinal.type _ _ w ∧
      Nonempty (lex ≃r (fun a b : {x : BTBMS.Std // x.val < forest} => a.val.val < b.val.val)) := by
  rw [← forest_eq]
  apply checked_endpoint Paid.sendProof
  intro n D Q U V M _ R X d
  letI := OmegaY.PTO.Gap.Thin.Canonical.numOrder M.toHeadData
  exact Paid.body X d

open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5WCode R5WHistory
open _root_.OmegaY.PTO.Gap.Thin.Canonical

/-- 以同一模型、同一算术、同一请求和同一价格填入 Last 的原始构造子。 -/
theorem same_execution {n : ℕ} (B D : Decoder n) (Q : Extra n) (eq : D.compare = B.compare)
    {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V) :
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V))
      (X : Request M R D (R5WCrossJoin.query D ((R5WReselectSend.check B).and Q)) R.toRaw)
      (d : X.PriceData), Paid.Last X d := by
  letI := numOrder M.toHeadData
  intro _ R X d
  exact Paid.Last.mk (Paid.sendProof B D Q eq V M R X d) (Paid.body X d)

/-- 同一载体上保留原语言的关系，并逐项固定新增测试的解释。 -/
theorem named_model {U : Type} {V : ℕ → U → U → Prop} {k : ℕ} (M : Thin.Model true k V) :
    ∃ N : Thin.Model true k (TestExtension.extend M.toHeadData), BareRun.Named N.toHeadData ∧
      (∀ r, r = 0 ∨ r % 2 = 1 → V r = TestExtension.extend M.toHeadData r) ∧
      Tests (TestExtension.extend M.toHeadData) = Eliminate.relation M.toHeadData := by
  obtain ⟨N,h⟩ := Eliminate.expanded M
  exact ⟨N,h,TestExtension.agrees _,Eliminate.tests_eq _⟩

def checks (n : ℕ) := (R5WReselectSend.check (base n)).and (R5WSiblings.unitCheck n)

/-- 在模型之前选程序。由任意原降列在一次命名扩张内提取一份请求，直接排除。 -/
theorem all_models (n : ℕ) : (extend (checks n)).SafeWords (n+1) := by
  obtain ⟨cert,lin,ver,eq⟩ := extended (checks n)
  intro U V M W
  rintro ⟨B,real,path⟩
  obtain ⟨N,names,_,_⟩ := named_model M
  letI := numOrder N.toHeadData
  obtain ⟨_,_,R,d,t,_,_,_,_,h,mix,col⟩ :=
    R5WModelReview.from_real cert lin ver M N names real path
  obtain ⟨X,_,_,_⟩ := request names cert ver col.book col.words col.marks col.earlier h mix
  let price := (R5WReselect.Order.prices X).some
  exact Paid.resolve X price (same_execution (base n) (extend (checks n))
    (R5WSiblings.unitCheck n) eq _ N R X price)

open WeakE R4Validity

/-- 用普通语法次序和 read_range 单独检验全体前项的满射性。 -/
def full_cut : R5Local.belowF ≃r Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x point) := by
  let f : R5Local.belowF ↪r Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x point) := {
    toFun := fun x => ⟨read x.val, (read_lt_iff _ _).mpr x.property⟩
    inj' := fun _ _ h => Subtype.ext (initial.injective (congrArg Subtype.val h))
    map_rel_iff' := read_lt_iff _ _ }
  apply RelIso.ofSurjective f
  intro y
  have lt : y.val.val < (read stack).val := y.property
  obtain ⟨x,h⟩ := (read_range y.val).mpr (lt.le.trans (read_le stack))
  have l : prior x stack := (read_lt_iff _ _).mp (by rw [h]; exact y.property)
  exact ⟨⟨x,l⟩,Subtype.ext h⟩

/-- 不调用审查端点、局部条件等价或其 translate，从每层同模型证明重建同构及逐点秩。 -/
theorem ranks :
    ∃ (w : IsWellOrder {x : BTBMS.Std // BTBMS.Std.lt x address}
        (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x address)))
      (e : lex ≃r Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x address)),
      @Ordinal.type GeneratedUnion lex omegaY_generated_isWellOrder = @Ordinal.type _ _ w ∧
      ∀ s, @Ordinal.typein _ _ w (e s) = @Ordinal.typein _ lex omegaY_generated_isWellOrder s := by
  rw [← point_eq]
  obtain ⟨i⟩ := R5WCode.iso_cofinal (fun n => ⟨n,n+1,le_rfl,extend (checks n),all_models n⟩)
  let e : lex ≃r Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x point) := i.symm.trans full_cut
  letI : IsWellOrder GeneratedUnion lex := omegaY_generated_isWellOrder
  letI := e.symm.toRelEmbedding.isWellOrder
  exact ⟨inferInstance,e,Ordinal.type_eq.mpr ⟨e⟩,fun s => Ordinal.typein_apply e.toInitialSeg s⟩

/-- 地址和严格初段同时量化，结论中不出现中间段、局部模型或秩的包装定义。 -/
theorem original : ∃ p : BTBMS.Std,
    ((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
      (fun x => BTBMS.expand x 1) = some p.val ∧
    ∃ w : IsWellOrder {x : BTBMS.Std // BTBMS.Std.lt x p}
        (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x p)),
      @Ordinal.type Dynamics.GeneratedExpr (fun a b => Dynamics.Lex a.val b.val)
          omegaY_generated_isWellOrder = @Ordinal.type _ _ w ∧
      Nonempty ((fun a b : Dynamics.GeneratedExpr => Dynamics.Lex a.val b.val) ≃r
        Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x p)) := by
  obtain ⟨w,e,h,_⟩ := ranks
  exact ⟨address,expansion,w,h,⟨e⟩⟩

#check @R5WReselectReview.send_endpoint
#check @R5WReselect.Paid.sendProof
#check @R5WReselectReview.checked_endpoint
#check @R5WReselect.Paid.body
#check @R5WEqualityAudit.named_model
#check @R5WEqualityAudit.same_execution
#check @R5WEqualityAudit.all_models
#check @R5WEqualityAudit.direct
#check @R5WEqualityAudit.independent
#check @R5WEqualityAudit.ranks
#check @R5WEqualityAudit.original
#print axioms R5WReselectReview.send_endpoint
#print axioms R5WReselect.Paid.sendProof
#print axioms R5WReselectReview.checked_endpoint
#print axioms R5WReselect.Paid.body
#print axioms R5WEqualityAudit.expansion
#print axioms R5WEqualityAudit.named_model
#print axioms R5WEqualityAudit.same_execution
#print axioms R5WEqualityAudit.all_models
#print axioms R5WEqualityAudit.direct
#print axioms R5WEqualityAudit.independent
#print axioms R5WEqualityAudit.ranks
#print axioms R5WEqualityAudit.original
end
end R5WEqualityAudit
