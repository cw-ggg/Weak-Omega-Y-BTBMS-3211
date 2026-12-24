import R5WCodeCofinal
import R5WDescent

/-! 交叉核验词顶点、有限线性检查和同图逐项读取。 -/
set_option autoImplicit false
namespace R5WCodeReview
open R5WCode R5KProgram.Finite OneY.PairPTO.ACA OmegaY.PTO OmegaY.PTO.Gap
open Thin Reduct BoundedDef TBMS.Native TBMSY.BTBMS.NER WeakE
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open scoped R5WCode
variable {n k : ℕ} {D : Decoder n}

theorem standard_edge (D : Decoder n) (x y : ℕ) : D.lower standard x y ↔
    Relation.TransGen Raw.Step (Denumerable.ofNat Expr x) (Fn n) ∧
    Relation.TransGen Raw.Step (Denumerable.ofNat Expr y) (Fn n) ∧
    ExprLt (Denumerable.ofNat Expr x) (Denumerable.ofNat Expr y) := by
  rw [Decoder.lower, D.vertex_std, D.vertex_std, D.compare.std]; rfl

/-- 只缩小审计域。比较、验史与输出程序都不变。 -/
theorem refine_safe (g : Checked D.tests) (h : D.SafeWords k) : (D.refineAudit g).SafeWords k := by
  intro U V M W
  have keep (x : Num V) (v : (D.refineAudit g).vertex W x) : D.vertex W x :=
    ⟨((g.head_inside M.toHeadData x).mp v.1).1, v.2⟩
  rintro ⟨A,real,path⟩
  refine h V M ⟨A,real,fun i => ?_⟩
  obtain ⟨x,a,u,j,y,t,b,d,e,l⟩ := path i
  exact ⟨x,a,u,j,y,t,b,keep y d,keep x e,l⟩

theorem linear_iff (n k : ℕ) : (∃ D : Decoder n, D.SafeWords k) ↔
    ∃ D : Decoder n, D.Linear ∧ D.SafeWords k := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨g⟩ := protect D.tests (word_linear _)
    exact ⟨_,D.refineLinear g,refine_safe g h⟩
  · rintro ⟨D,_,h⟩; exact ⟨D,h⟩

/-- 保留原实数图与逐项非零验史见证，避免把目标扩大到整个审计域。 -/
theorem read_same (lin : D.Linear) {U : Type} {V : ℕ → U → U → Prop}
    (M : Thin.Model true k V) (N : Thin.Model true k (TestExtension.extend M.toHeadData))
    (names : BareRun.Named N.toHeadData) {B : Num V → Prop} (real : Reals V B)
    (desc : Descent.Path (Eliminate.relation M.toHeadData) (D.lower (Eliminate.relation M.toHeadData)) B) :
    letI := numOrder N.toHeadData
    let W := Tests (TestExtension.extend M.toHeadData)
    ∃ f : Num (TestExtension.extend M.toHeadData) → Num (TestExtension.extend M.toHeadData),
      Calc N.toHeadData {nat} f ∧ (∀ i y, Descent.At W B i y ↔ f i = y) ∧
      (∀ i, D.vertex W (f i)) ∧ ∀ i j, i < j → D.lower W (f j) (f i) := by
  letI := numOrder N.toHeadData
  have line := lin M.toHeadData
  rw [← Eliminate.tests_eq] at line desc
  obtain ⟨f,c,r,_,lt⟩ := R5WDescent.path_raw names D.tests.dom D.tests.rel real (D.raw desc) line
  have v (i) : D.vertex (Tests (TestExtension.extend M.toHeadData)) (f i) := by
    obtain ⟨x,a,_,_,_,_,_,_,hx,_⟩ := desc i
    exact (r i x).mp a ▸ hx
  exact ⟨f,c,r,v,fun i j l => ⟨v j,v i,lt i j l⟩⟩

/-- 对带线性检查的程序，精确缺口可以表述为排除同图、全下标对下降。 -/
theorem safe_iff (lin : D.Linear) : D.SafeWords k ↔
    ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true k V)
      (N : Thin.Model true k (TestExtension.extend M.toHeadData)), BareRun.Named N.toHeadData →
      letI := numOrder N.toHeadData
      let W := Tests (TestExtension.extend M.toHeadData)
      ¬ ∃ (B : Num V → Prop) (f : Num (TestExtension.extend M.toHeadData) → Num (TestExtension.extend M.toHeadData)),
        Reals V B ∧ Calc N.toHeadData {nat} f ∧ (∀ i y, Descent.At W B i y ↔ f i = y) ∧
        (∀ i, D.vertex W (f i)) ∧ ∀ i j, i < j → D.lower W (f j) (f i) := by
  constructor
  · intro h U V M N names
    letI := numOrder N.toHeadData
    intro W
    rintro ⟨B,f,real,_,r,_,lt⟩
    obtain ⟨A,law,_⟩ := names.arithmetic
    have no := h V M
    dsimp only at no
    rw [← Eliminate.tests_eq] at no
    exact no ⟨B,real,fun i => ⟨f i,(r i _).mpr rfl,fun y => (r i y).mp,A.S i,f (A.S i),
      (A.succ_graph _ _).mpr rfl,(r _ _).mpr rfl,lt i _ (law.step i)⟩⟩
  · intro h U V M W
    rintro ⟨B,real,path⟩
    obtain ⟨N,names⟩ := Eliminate.expanded M
    obtain ⟨f,c,r,v,l⟩ := read_same lin M N names real path
    exact h V M N names ⟨B,f,real,c,r,v,l⟩

#check R5WDescent.noSeed
#check R5WCode.iso
#check R5WCode.iso_words
#check R5WCode.iso_cofinal
end R5WCodeReview
