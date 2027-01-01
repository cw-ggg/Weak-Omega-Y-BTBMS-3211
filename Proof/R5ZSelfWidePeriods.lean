import R5ZSelfReverse
/-! 右端点的真实周期。首缝保留双槽和一枚裸头，其后 n 列平移整个旧行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZSelfWide
open R5ZSelfReverse R5ZHZYCut
open R5ZSelfRank (array)
open R5ZSelfPeak (heads)
open R5PointAnchor (code child bare)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5TriProbe (R)
open R4Validity (enc)
open Ordinal
noncomputable section

def body (n : ℕ) := (List.range n).map (fun i => physical (i+1) (heads i))

theorem base (n : ℕ) : (enc (array n)).columns = .nil :: body n := by
  simp only [array,R4Validity.enc_node,TBMSY.Band.list_columns,List.map_cons,List.map_map,
    body,Function.comp_def,R5ZSelfPeak.phys];rfl

theorem codeGate (n : ℕ) : code (gate n) = gateCode n 0 :=
  (R5PointAnchor.of_path (x:=child (R5ZSelfWindow.line n) 2) (access n)).choose_spec.1

theorem active (n : ℕ) : R5PointAnchor.Live (code (gate n)) := ⟨_,_,_,_,codeGate n⟩

def period (n i : ℕ) : List Column :=
  let v := n+i*(n+1)
  physical (v+1) (tailRow v) :: (body n).map (raiseColumn 1 ((i+1)*(n+1)))

theorem cycle (n i : ℕ) : block 0 (n+1) (tailRow n) [] (body n) i = period n i := by
  have eq : (i+1)*(n+1) = n+i*(n+1)+1 := by rw [Nat.succ_mul];omega
  simp only [R5ZHZYCut.block,Nat.zero_add,List.append_nil,period,tailRow,List.map_cons,List.map_nil,
    shift,bump,Nat.not_lt_zero,if_false,move_S,move_e]
  rw [eq]

theorem powers (n m : ℕ) : (code (child (gate n) m)).columns = (enc (array n)).columns ++
    (List.range m).flatMap (period n) := by
  have h := fs_blocks (c:=0) (L:=n+1) (s:=[]) (q:=tailRow n) [] (body n) (base n) rfl (by simp [body])
    (by simp [Good]) (by rw [Nat.zero_add];exact (R5ZHZYMountain.line_read 0 1 n).1) m
  rw [Nat.zero_add] at h
  change Raw.fs (gateCode n 0) m = _ at h
  rw [←codeGate] at h
  rw [R5PointAnchor.next_code h,TBMSY.Band.list_columns,List.range_eq_range']
  rw [show survivors [] (tailRow n) = [] by simp [survivors]]
  exact congrArg (fun f => (enc (array n)).columns ++ (List.range' 0 m).flatMap f) (funext (cycle n))

theorem inside (n m : ℕ) : Ext n (child (gate n) (m+1)) := by
  have h : (code (slim n)).columns <+: (code (child (gate n) (m+1))).columns := by
    rw [powers,slim_code,Expr.columns,List.range_eq_range',List.range'_succ,List.flatMap_cons]
    refine ⟨(body n).map (raiseColumn 1 ((0+1)*(n+1))) ++ (List.range' 1 m).flatMap (period n),?_⟩
    rw [List.append_assoc,List.singleton_append,period]
    simp only [Nat.zero_mul,Nat.add_zero,List.cons_append];rfl
  obtain ⟨x,e,l⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen _) h)
  rw [R5PointAnchor.code_inj e] at l
  exact interval.mpr ⟨l,R5PointAnchor.smaller (active _).ne _⟩

theorem good (u : ℕ) (a b : ℕ × Letter) :
    physical u [a,b] ≠ .nil ∧ physical u [a,b] ≠ bare 1 := by
  constructor <;> intro e <;> have h := congrArg Column.entries e <;>
    rw [entries_physical] at h <;> have := congrArg List.length h <;> simp [bare,Column.entries] at this

theorem dense (n m : ℕ) : R5Global.Layers.Eps.DeepB (child (gate n) m) := by
  rw [R5Global.Layers.Eps.DeepB,R5Global.Ordinary.Clean,powers,base,List.cons_append,List.tail_cons]
  have ok (c : Column) (h : c ∈ body n ++ (List.range m).flatMap (period n)) :
      c ≠ .nil ∧ c ≠ bare 1 := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h;exact good ..
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with rfl|h
    · exact good ..
    obtain ⟨c,l,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
    rw [raise_physical 0];exact good ..
  exact ⟨⟨⟨_,rfl⟩,fun l => (ok _ l).1 rfl⟩,ok⟩

def post (n m : ℕ) := child (gate n) (m+2)

theorem post_inc (n : ℕ) : StrictMono (fun m => R (post n m)) :=
  fun _ _ h => R5PointAnchor.increasing (active _) (by omega)

theorem post_lower (n m : ℕ) : R (slim n) < R (post n m) :=
  (interval.mp (inside n m)).1.trans_lt (R5PointAnchor.increasing (active _) (Nat.lt_succ_self _))

theorem post_upper (n m : ℕ) : R (post n m) < R (gate n) := R5PointAnchor.smaller (active _).ne _

theorem cofinal (n : ℕ) : (⨆ m, R (post n m)) = R (gate n) := by
  refine le_antisymm (Ordinal.iSup_le fun m => (post_upper n m).le) ?_
  rw [R5PointAnchor.rank_limit (active n)]
  exact Ordinal.iSup_le fun m => (R5PointAnchor.increasing (active n) (show m < m+2 by omega)).le.trans
    (Ordinal.le_iSup (fun i => R (post n i)) m)

theorem first (n : ℕ) : R (R5ZSelfWindow.line 0) < R (slim (n+1)) :=
  (R5ZSelfWindow.increasing.monotone (Nat.zero_le _)).trans_lt (lower n)

theorem post_fixed (n m : ℕ) : ω ^ R (post (n+1) m) = R (post (n+1) m) :=
  ((R5ZFan.strong _).mp (dense _ _)).resolve_left
    (((R5ZSelfWindow.one _).trans (first n)).trans (post_lower _ _)).ne'
end
end R5ZSelfWide
