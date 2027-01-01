import R5ZCantorLiftLocal

/-! 两侧实头的原生树。孩子和外尾都为空时，根名就是整个字母。 -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun
namespace StableTransfer
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)

theorem treeY {x : Word} (r : yFace.real x) :
    yRun.site.tree x = .node x (.tail yRun.site.empty) (.tail yRun.site.empty) := by
  have g := R5ZTreeY.Graph.node r (.tail R5ZTreeY.zero) (.tail R5ZTreeY.zero)
  rw [show R5ZTreeY.raw [] [] = [] from rfl,List.append_nil] at g
  exact g.exec

theorem treeB {x : Forest} (r : bFace.real x) :
    bRun.site.tree x = .node x (.tail bRun.site.empty) (.tail bRun.site.empty) := by
  have k : R5ZTreeBT.join x ⟨[],.empty⟩ = x := by
    change BTBMS.Tree.node (x.cols ++ []) = x
    rw [List.append_nil,R5ZPaste.node_cols]
  obtain ⟨a,b⟩ := R5ZTreeBT.split_join (R5ZTreeSB.clean r) (w:=⟨[],.empty⟩)
    ⟨.inl rfl,by simp⟩
  rw [k] at a b
  change R5ZTreeBT.tree x = _
  rw [R5ZTreeBT.tree_eq r.1.1,a,b]
  rfl

variable {α : Type} [LinearOrder α] {A : LiftRun α} {F : Face α}
  {N : Names α} {S : α → Prop}

/-- 两棵相同的原生树可用同一足够大的预算回装，故字母也字面相同。 -/
theorem root_iff (src : A.site.Source N S F.real) (supply : ∀ x, F.real x → S x)
    (fixed : ∀ x, F.real x → A.site.tree x = .node x (.tail A.site.empty) (.tail A.site.empty))
    (x : α) (sx : S x) (h : α) :
    A.site.tree x = .node h (.tail A.site.empty) (.tail A.site.empty) ↔ x = h ∧ F.real x := by
  constructor
  · intro e
    have r := src.real x sx h (by rw [e]; exact List.mem_cons_self)
    have eq := e.trans (fixed h r).symm
    have recx := src.recover x sx _ le_rfl
    rw [eq,src.recover h (supply h r) _ le_rfl] at recx
    exact ⟨recx.symm,recx ▸ r⟩
  rintro ⟨rfl,r⟩
  exact fixed x r

theorem rootY (x : Word) (sx : R5ZYFirst.Native x) (h : Word) :
    yRun.site.tree x = .node h (.tail yRun.site.empty) (.tail yRun.site.empty) ↔
      x = h ∧ yFace.real x :=
  root_iff (A:=yRun) (F:=yFace) Site.weak_source (fun _ r => R5ZYFirst.native_iff.mpr r.1)
    (fun _ => treeY) x sx h

theorem rootB (x : Forest) (sx : R5ZSupportBT.Supplied x) (h : Forest) :
    bRun.site.tree x = .node h (.tail bRun.site.empty) (.tail bRun.site.empty) ↔
      x = h ∧ bFace.real x :=
  root_iff (A:=bRun) (F:=bFace) Site.ordinary_source (fun _ r => r.1)
    (fun _ => treeB) x sx h
end StableTransfer
end R5Z.Cantor.Queries.LiftRun
