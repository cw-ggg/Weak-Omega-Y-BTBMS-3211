import R5ZCantorSeventh
import R5ZSiteMin
import R5ZQueryCutNative
/-! The initial segment of letters with only the least real head is cut at [4,7]. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries.Seven
open R5ZSiteMin (SY SB)
open Weak (Word)
open R5ZZoneYRun (treeHead)
open Site (ySite)

theorem ycut : SupplyCut R5ZYFirst.Native SY := ⟨fun _ v => v.1,R5ZSiteMin.downY⟩
theorem bcut : SupplyCut R5ZSupportBT.Supplied SB := ⟨fun _ v => v.1,R5ZSiteMin.downB⟩

theorem first_iff {d : Word} (v : R5ZYFirst.Native d) : SY d ↔ treeHead d = [4] := by
  constructor
  · intro h
    have i := h.2 (treeHead d)
    change treeHead d ∈ Named.heads (R5ZTreeY.tree d) → _ at i
    rw [R5ZTreeSY.single_node v] at i
    exact i List.mem_cons_self
  intro h
  refine ⟨v,fun t i => ?_⟩
  obtain ⟨k,l⟩ := (R5ZTreeY.tree_data (R5ZYFirst.native_iff.mp v)).2.2 t i
  rw [h] at l
  apply le_antisymm l
  obtain ⟨w,rfl,_⟩ := k.2
  cases w with
  | nil => exact le_rfl
  | cons => exact le_of_lt (List.Lex.cons List.Lex.nil)

theorem cut_letter {d : Word} (v : R5ZYFirst.Native d) : SY d ↔ d < [4,7] := by
  rw [first_iff v]
  obtain ⟨⟨t,rfl,_⟩,_⟩ := R5ZYFirst.native_iff.mp v
  cases t with
  | nil => exact ⟨fun _ => List.Lex.cons List.Lex.nil,fun _ => rfl⟩
  | cons x xs =>
    by_cases h : x < 7
    · have l : ¬ (2*4-2 < x) := by omega
      exact ⟨fun _ => List.Lex.cons (List.Lex.rel h),fun _ => by simp [treeHead,List.takeWhile,l]⟩
    have l : 2*4-2 < x := by omega
    constructor
    · intro i
      simp [treeHead,List.takeWhile,l] at i
    intro k
    obtain h|h := (not_lt.mp h).eq_or_lt
    · subst x
      cases k with
      | rel e => omega
      | cons e => cases e with
        | rel e => omega
        | cons e => cases e
    exact (lt_asymm k (List.Lex.cons (List.Lex.rel h))).elim

theorem cut_leaf {x : Word} (h : Fixed Y x) :
    (∀ d ∈ weak.blocks x, SY d) ↔ Y.score x < bound := by
  rw [bound,words.lt _ _ h edge_fixed,edge_blocks]
  have v := words.valid h
  generalize weak.blocks x = ds at v ⊢
  obtain ⟨n,u,o,_⟩ := v
  cases ds with
  | nil => contradiction
  | cons e es =>
    constructor
    · intro m
      exact List.Lex.rel ((cut_letter (u _ List.mem_cons_self)).mp (m _ List.mem_cons_self))
    intro l
    have k : e < [4,7] := by
      change List.Lex (· < ·) _ _ at l
      cases l with
      | rel e => exact e
      | cons e => cases e
    intro t i
    apply (cut_letter (u _ i)).mpr
    rcases List.mem_cons.mp i with rfl|m
    · exact k
    exact lt_of_le_of_lt ((List.pairwise_cons.mp o).1 _ m) k

theorem cut_raw (x : Y.point) : Restricted weak Codec.words SY (Y.raw x) ↔ Y.rank x < bound := by
  obtain ⟨h,k⟩ := Codec.words_ok.read x
  rw [← k]
  constructor
  · intro p
    by_contra! l
    obtain ⟨y,t,i⟩ := h.find edge_fixed l
    exact ((cut_leaf (supported h _ (first_mem t)).1).mp (p y (first_mem t))).not_ge i
  intro p y t
  obtain ⟨e,v⟩ := supported h _ t
  exact (cut_leaf e).mpr (v.trans_lt p)
end R5Z.Cantor.Queries.Seven
