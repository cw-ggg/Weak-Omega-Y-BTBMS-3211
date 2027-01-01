import R5ZCantorHeadCore
import R5ZRenameYStrict
import R5ZRenameBTFinite

/-! §3.2 有限下标实头的原生单字母表示与良序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZHeadWF
open R5Z R5Z.Cantor R5Z.Cantor.Queries
open BTBMS (Forest)

def yFace : Face (List ℕ) := ⟨weak, Codec.words, R5ZZoneYRun.RealHead, R5ZZoneYRun.rename⟩
def bFace : Face Forest := ⟨ordinary, Codec.forests, R5ZZoneBTRun.RealHead, R5ZZoneBTRun.rename⟩

abbrev YHead := {x // yFace.Fin x}
abbrev BHead := {x // bFace.Fin x}

/-- 有实际叶时，被比较的最小字母 [4] 严格小于本头。 -/
theorem strictY {d : List ℕ} (h : yFace.Fin d) : R5ZYZone.Strict [d] := by
  intro w m z k
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨i,rfl⟩ := h.2 z ((R5ZZoneYRun.support_exact h.1.1).mpr k)
  change LetterRun.entry (Codec.words.tag i) < [_]
  rw [R5ZRenameY.tag_entry,List.replicate_succ]
  exact List.Lex.rel (R5ZRenameY.minimal_lt k h.1.1.1)

theorem strictB {d : Forest} (h : bFace.Fin d) : R5ZBTMaterial.TableTest [d] := by
  apply R5ZRenameBT.single h.1.1.1
  intro x m
  exact h.2 x (by change x ∈ R5ZZoneBTRun.supportLeaves d; rwa [R5ZZoneBTRun.support_exact])

theorem singleY {d : List ℕ} (h : yFace.Fin d) : weak.ValidBlocks R5ZYFirst.Native [d] := by
  refine ⟨List.cons_ne_nil _ _,List.forall_mem_singleton.mpr (R5ZYFirst.native_iff.mpr h.1.1),
    List.pairwise_singleton _ _,?_⟩
  rw [List.flatMap_singleton]
  exact fun _ m => strictY h d List.mem_cons_self _ ((R5ZZoneYRun.support_exact h.1.1).mp m)

theorem singleB {d : Forest} (h : bFace.Fin d) : ordinary.ValidBlocks R5ZSupportBT.Supplied [d] := by
  refine ⟨List.cons_ne_nil _ _,List.forall_mem_singleton.mpr h.1.1,List.pairwise_singleton _ _,?_⟩
  rw [List.flatMap_singleton]
  intro x m
  change x ∈ R5ZZoneBTRun.supportLeaves d at m
  rw [R5ZZoneBTRun.support_exact] at m
  exact strictB h d List.mem_cons_self _ m

theorem recoverY {d : List ℕ} (h : yFace.Fin d) :
    Fixed Y (YRestore.restoreY [d]) ∧ weak.blocks (YRestore.restoreY [d]) = [d] :=
  words.install (singleY h)

theorem recoverB {d : Forest} (h : bFace.Fin d) :
    Fixed B (R5ZSupportBT.joinLetters [d]) ∧ ordinary.blocks (R5ZSupportBT.joinLetters [d]) = [d] :=
  forests.install (singleB h)

section
variable {α : Type} [LinearOrder α] {q : Queries α} {N : Names α}
  {S : α → Prop} {read : List α → α} {x y d e : α}

theorem compareSingle (a : q.Alphabet N S read)
    (h : Fixed N x ∧ q.blocks x = [d]) (k : Fixed N y ∧ q.blocks y = [e]) :
    N.score x < N.score y ↔ d < e := by
  rw [a.lt x y h.1 k.1,h.2,k.2]
  exact List.lex_singleton_iff d e

theorem compareRaw (a : q.Alphabet N S read) (r : Named.RawOrder N)
    (h : Fixed N x ∧ q.blocks x = [d]) (k : Fixed N y ∧ q.blocks y = [e]) :
    x < y ↔ d < e := by
  obtain ⟨p,rfl,_⟩ := N.fixed h.1
  obtain ⟨t,rfl,_⟩ := N.fixed k.1
  rw [← r p t,← N.read,← N.read]
  exact compareSingle a h k
end

theorem orderY {d e : List ℕ} (h : yFace.Fin d) (k : yFace.Fin e) :
    YRestore.restoreY [d] < YRestore.restoreY [e] ↔ d < e :=
  compareRaw words Named.words_order (recoverY h) (recoverY k)

theorem orderB {d e : Forest} (h : bFace.Fin d) (k : bFace.Fin e) :
    R5ZSupportBT.joinLetters [d] < R5ZSupportBT.joinLetters [e] ↔ d < e :=
  compareRaw forests Named.forests_order (recoverB h) (recoverB k)

noncomputable def scoreY (d : YHead) := Y.score (YRestore.restoreY [d.val])
noncomputable def scoreB (d : BHead) := B.score (R5ZSupportBT.joinLetters [d.val])

theorem scoreY_lt {d e : YHead} : scoreY d < scoreY e ↔ d < e :=
  compareSingle words (recoverY d.property) (recoverY e.property)

theorem scoreB_lt {d e : BHead} : scoreB d < scoreB e ↔ d < e :=
  compareSingle forests (recoverB d.property) (recoverB e.property)

theorem wellY : WellFounded ((· < ·) : {x // yFace.Fin x} → {x // yFace.Fin x} → Prop) :=
  (InvImage.wf scoreY Ordinal.lt_wf).mono fun _ _ h => scoreY_lt.mpr h

theorem wellB : WellFounded ((· < ·) : {x // bFace.Fin x} → {x // bFace.Fin x} → Prop) :=
  (InvImage.wf scoreB Ordinal.lt_wf).mono fun _ _ h => scoreB_lt.mpr h

/-- 按原始词序作强归纳，允许结论依赖本头的有限下标证明。 -/
theorem inductY {P : ∀ d, yFace.Fin d → Prop}
    (step : ∀ d h, (∀ e k, e < d → P e k) → P d h) (d) (h : yFace.Fin d) : P d h :=
  wellY.induction (C := fun a => P a.val a.property) ⟨d,h⟩
    (fun a ih => step a.val a.property fun e k => ih ⟨e,k⟩)

theorem inductB {P : ∀ d, bFace.Fin d → Prop}
    (step : ∀ d h, (∀ e k, e < d → P e k) → P d h) (d) (h : bFace.Fin d) : P d h :=
  wellB.induction (C := fun a => P a.val a.property) ⟨d,h⟩
    (fun a ih => step a.val a.property fun e k => ih ⟨e,k⟩)

noncomputable def embedY : YHead ↪o {x // Fixed Y x} :=
  OrderEmbedding.ofStrictMono (fun d => ⟨YRestore.restoreY [d.val],(recoverY d.property).1⟩)
    (fun {d e} h => (orderY d.property e.property).mpr h)

noncomputable def embedB : BHead ↪o {x // Fixed B x} :=
  OrderEmbedding.ofStrictMono (fun d => ⟨R5ZSupportBT.joinLetters [d.val],(recoverB d.property).1⟩)
    (fun {d e} h => (orderB d.property e.property).mpr h)

/- 实头自身的序位。单字母的原生 ε 排名只作上界。 -/
local instance : WellFoundedLT YHead := ⟨wellY⟩
local instance : WellFoundedLT BHead := ⟨wellB⟩

noncomputable def rankY (d : YHead) := Ordinal.typein ((· < ·) : YHead → YHead → Prop) d
noncomputable def rankB (d : BHead) := Ordinal.typein ((· < ·) : BHead → BHead → Prop) d

theorem rankY_lt {d e : YHead} : rankY d < rankY e ↔ d < e := Ordinal.typein_lt_typein ((· < ·) : YHead → YHead → Prop)
theorem rankB_lt {d e : BHead} : rankB d < rankB e ↔ d < e := Ordinal.typein_lt_typein ((· < ·) : BHead → BHead → Prop)

theorem rankY_below {d : YHead} {i : Ordinal.{0}} (h : i < rankY d) :
    ∃! e : YHead, e < d ∧ rankY e = i := by
  obtain ⟨e,rfl⟩ := (Ordinal.typein ((· < ·) : YHead → YHead → Prop)).mem_range_of_rel h
  exact ⟨e,⟨rankY_lt.mp h,rfl⟩,fun _ a => (Ordinal.typein_inj ((· < ·) : YHead → YHead → Prop)).mp a.2⟩

theorem rankB_below {d : BHead} {i : Ordinal.{0}} (h : i < rankB d) :
    ∃! e : BHead, e < d ∧ rankB e = i := by
  obtain ⟨e,rfl⟩ := (Ordinal.typein ((· < ·) : BHead → BHead → Prop)).mem_range_of_rel h
  exact ⟨e,⟨rankB_lt.mp h,rfl⟩,fun _ a => (Ordinal.typein_inj ((· < ·) : BHead → BHead → Prop)).mp a.2⟩

theorem rankY_le_score (d : YHead) : rankY d ≤ scoreY d := by
  induction d using wellY.induction with
  | h d ih =>
    apply le_of_forall_lt
    intro i b
    obtain ⟨e,⟨l,rfl⟩,_⟩ := rankY_below b
    exact (ih e l).trans_lt (scoreY_lt.mpr l)

theorem rankB_le_score (d : BHead) : rankB d ≤ scoreB d := by
  induction d using wellB.induction with
  | h d ih =>
    apply le_of_forall_lt
    intro i b
    obtain ⟨e,⟨l,rfl⟩,_⟩ := rankB_below b
    exact (ih e l).trans_lt (scoreB_lt.mpr l)

end R5ZHeadWF
