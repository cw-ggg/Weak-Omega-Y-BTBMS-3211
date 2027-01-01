import R5ZChainLeafInsert
import R4LowerDirect

/-! 普通上界 C 的全部真支及其供体。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Cap
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R5PointAnchor (code child Live)
open R5TriProbe (R)
open LetterHeight (height atom)
open WeakE.Cover (Reads)
open Ordinal
noncomputable section
variable {k i g : ℕ} {c : Column} {b : Expr}

def label (g : ℕ) := atom 0 (g : LetterHeight.Label)
def price (i g : ℕ) := height i (label g)
def pair (i g : ℕ) := (Column.nil.snoc i (price i g)).snoc i (price i g)

def prefixB (k : ℕ) := code (child C k)

theorem cap : code C = Height.root.snoc ((pair 1 0).snoc 1 .nil) := by
  rw [code,cap_eq]
  simp only [capRaw,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.map_cons,List.map_nil];rfl

theorem active : Live (code C) := ⟨_,_,_,_,cap⟩

theorem shifted (j : ℕ) : raiseColumn 1 j (pair 1 0) = pair (j+1) j := by
  change raiseColumn 1 j ((Column.nil.snoc 1 (Height.key 2)).snoc 1 (Height.key 2)) =
    (Column.nil.snoc (j+1) (.snoc .nil ((R5PointAnchor.bare (j+1+1)).snoc (j+1) .nil))).snoc
      (j+1) (.snoc .nil ((R5PointAnchor.bare (j+1+1)).snoc (j+1) .nil))
  simp [raiseColumn,Height.key,R5PointAnchor.bare,raise,bump,Nat.add_comm];omega

theorem units (j n : ℕ) : R5PointAnchor.blocks [] (pair 1 0) 1 j n =
    (List.range' j n).map (fun k => pair (k+1) k) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [R5PointAnchor.blocks,ih,List.range'_succ,List.map_cons,Nat.mul_one,shifted];rfl

theorem cols (k : ℕ) : (prefixB k).columns = .nil :: (List.range k).map (fun j => pair (j+1) j) := by
  have t := R5PointAnchor.cut_root (x:=Height.root) (cs:=[]) rfl (pair 1 0) k
  rw [← cap] at t
  rw [prefixB,R5PointAnchor.next_code t,TBMSY.Band.list_columns,List.range_eq_range']
  change Column.nil :: R5PointAnchor.blocks [] (pair 1 0) 1 0 k = _
  rw [units]

theorem size (k : ℕ) : (prefixB k).columns.length = k+1 := by simp [cols]

theorem grow (k : ℕ) : prefixB (k+1) = (prefixB k).snoc (pair (k+1) k) := by
  apply Scope.cols_inj;rw [Expr.columns,cols,cols,List.range_succ,List.map_append];rfl

theorem legal (l : g < i) : LetterHeight.Legal i (label g) := .inr (WithTop.coe_lt_coe.mpr l)

theorem read (l : g < k+1) : Reads (k+1) (pair (k+1) g) [label g,label g] := by
  have m := (LetterBridge.valid_iff.mpr (legal l))
  have t := Reads.add Reads.nil (Nat.lt_succ_self k) (fun _ => rfl) m
  have u := Reads.add t (Nat.lt_succ_self k) (fun _ => rfl) m
  rw [LetterBridge.height_eq] at u;exact u

theorem donors (k : ℕ) : R4Lower.Earlier (prefixB k) := by
  intro i c f
  rw [cols] at f
  cases i with
  | zero => obtain rfl := Option.some.inj f;exact ⟨⟨_,Reads.nil⟩,fun y => (lt_irrefl _ y).elim⟩
  | succ i =>
    rw [List.getElem?_cons_succ,List.getElem?_map] at f
    obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp f
    obtain ⟨u,e⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.getElem_range] at e;subst j
    exact ⟨⟨_,read (Nat.lt_succ_self _)⟩,by simp [pair]⟩

theorem solid (k : ℕ) : ∃ cs, (prefixB k).columns = .nil :: cs ∧ Column.nil ∉ cs := by
  rw [cols];exact ⟨_,rfl,by simp [pair]⟩

theorem down {x : Cut} (z : code x = (prefixB k).snoc (c.snoc (k+1) (price (k+1) i)))
    (h : ∃ w, Reads (k+1) c w) (l : i < k+1) (m : g < i) (n : ℕ) :
    ∃ t : Cut, code t = (prefixB k).snoc
      (TBMS.Floor.refine c (k+1) (List.replicate (n+1) (price (k+1) g))) ∧ R t < R x := by
  obtain ⟨w,u⟩ := h
  have a : R4Lower.Base ⟨prefixB k,c,k+1⟩ (k+1) :=
    ⟨R4Lower.donors (donors k) (size k) (Nat.lt_succ_self _) u (fun _ => rfl),
      donors k,⟨_,u⟩,le_rfl,Nat.succ_pos _⟩
  have q := R5PointAnchor.gen x;rw [z] at q
  exact Height.written z (R4Lower.direct_split a q (legal l) (legal (m.trans l))
    (LetterHeight.atom_lt.mpr (.inr ⟨rfl,WithTop.coe_lt_coe.mpr m⟩)) (Nat.succ_pos n))

theorem zero_at (l : 0 < g) (m : g < k) : ∃ t : Cut,
    code t = Height.zero (prefixB k) (pair (k+1) g) (k+1) ∧ R t < R (child C (k+1)) := by
  have f : code (child C (k+1)) = (prefixB k).snoc (pair (k+1) k) := grow k
  have q := R5PointAnchor.gen (child C (k+1));rw [f] at q
  let h := Column.nil.snoc (k+1) (price (k+1) k)
  have o : R4Prefix.Path ((prefixB k).snoc h) (code (child C (k+1))) := by
    rw [f];exact R4Prefix.heads q (by simp [h]) (List.prefix_append h.entries _)
  obtain ⟨u,r,s⟩ := R5PointAnchor.of_path o
  obtain ⟨v,e,b⟩ := down (i:=k) (c:=.nil) r ⟨_,.nil⟩ (Nat.lt_succ_self _) m 2
  change code v = (prefixB k).snoc ((pair (k+1) g).snoc (k+1) (price (k+1) g)) at e
  obtain ⟨t,y,z⟩ := down e ⟨_,read (by omega)⟩ (by omega) l 0
  refine ⟨t,?_,z.trans (b.trans_le s)⟩
  rw [y,Height.zero,size];rfl

theorem initialized {y : Cut} (l : 0 < g) (m : g < k) (h : R y < R (child C k)) (n : ℕ) :
    ∃ t : Cut, code t = Height.copies (prefixB k) (pair (k+1) g) (k+1) y n ∧
      R t < R (child C (k+1)) := by
  obtain ⟨u,f,t⟩ := zero_at l m
  obtain ⟨cs,e,d⟩ := solid k
  have p : R (child C k) ≤ R (child u 0) := by
    have z : R4Prefix.Path (code (child C k)) (code (child u 0)) := by
      apply R4Prefix.columns (R5PointAnchor.gen _)
      rw [Height.code_at e f,Expr.columns];exact List.prefix_append _ _
    obtain ⟨x,a,b⟩ := R5PointAnchor.of_path z
    rwa [R5PointAnchor.code_inj a] at b
  obtain ⟨x,a,b⟩ := Height.reset e d f (h.trans_le p) n
  exact ⟨x,a,b.trans t⟩

theorem room {α : Ordinal.{0}} (l : α < R C) : ∃ k, α < R (child C k) := by
  rw [R5PointAnchor.rank_limit active,Ordinal.lt_iSup_iff] at l;exact l
end
end R5ZChain.HZY.Cap
