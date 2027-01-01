import R5ZChainLeafResult

/-! 只查标记及其左侧的实际供体。右侧允许已有动态附高。
    采用 R4LowerData、R4LowerClip 的恢复和截断证明，限制所需的静态前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Zero
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open R4Lower
open R4Prefix (Ctx generated)
variable {u k z j : ℕ} {f : Frame} {s : Column} {src : Expr}

def Guard (b : Expr) (k : ℕ) := ∀ i c, i ≤ k → b.columns[i]? = some c →
  (∃ w, WeakE.Cover.Reads i c w) ∧ (0 < i → c ≠ .nil)

theorem from_guard (w : f.b.columns.length = u) (a : Guard f.b k) (hs : Shell u s) (hz : 0 < z) (hu : z < u) (j : Nat) (v : z ≤ k) :
    ∃ y, Raw.fs (f.put (ctrl u j s z)) 1 = some (f.put y) ∧ BoundedOut u j s z y := by
  have d : z < f.b.columns.length := hu.trans_eq w.symm
  let c := f.b.columns[z]
  have idx : f.b.columns[z]? = some c := List.getElem?_eq_getElem d
  obtain ⟨⟨_,rd⟩,ne⟩ := a z c v idx
  have hc := reads_first rd (ne hz)
  obtain ⟨l,es,e,ok,bd⟩ := first_read rd (ne hz)
  let h := ctrl u j s z
  have ix : (f.put h).columns[z]? = some c := by
    rw [Frame.put,Expr.columns,List.getElem?_append_left (by rw [w]; exact hu),idx]
  refine ⟨_,fs_loop w hs hu.le ix (retain_all hs hc _ _) (outer_after w hu h)
    (.inl (by simp)) 1,?_⟩
  unfold BoundedOut
  rw [TBMSY.Band.list_columns,loop]
  simp only [prepend,mark,reduceCtorEq,if_false,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    ← raised_entries,fixedCol,e,List.map_cons]
  exact ⟨_,_,_,_,rfl,entries _,high_below bd hu.le _,fun _ => low_height ok hu.le j⟩

theorem guard_clip (g : Generated src) (w : f.b.columns.length = u) (a : Guard f.b k) (hs : Shell u s)
    (v : z ≤ k) (hz : 0 < z) (hu : z < u) (hx : f.Reach src (ctrl u j s z)) :
    ∃ h, f.Reach src ((pile u j).snoc (s.snoc z h)) ∧
      (s = bare (u+1) → LowStart u (addr u j) h) := by
  obtain ⟨y,fs,c,cs,h,es,eq,ec,bd,ls⟩ := from_guard w a hs hz hu j v
  have hy := hx.next fs
  have cut := R4Prefix.height (y:=(pile u j).snoc c) (x:=y) (b:=f.b) (c:=f.P) (p:=f.p)
    (R4Prefix.generated g hy) ⟨cs,by rw [Expr.columns,eq]; simp⟩
  have ect : c.entries = (s.snoc z h).entries ++ es := by simp [Column.entries,ec]
  have path := R4Prefix.inner_below (c:=s.snoc z h) (R4Prefix.generated (R4Prefix.generated g hy) cut) (by simp) ect
    (by rw [w]; exact bd)
  exact ⟨_,path.trans (cut.trans hy),ls⟩

theorem guard_down (g : Generated src) (w : f.b.columns.length = u) (a : Guard f.b k) (hs : Shell u s)
    (hx : f.Reach src (ctrl u j s z)) (hu : z < u) (hv : z ≤ k) :
    f.Reach src (ctrl u j s 0) := by
  induction z with
  | zero => exact hx
  | succ z ih =>
    obtain ⟨h,hx',_⟩ := guard_clip g w a hs hv (Nat.succ_pos z) hu hx
    let C := (Ctx.root.push f.b f.P f.p).push (pile u j) s (z+1)
    exact ih ((C.columns (x:=h) (y:=.nil) (R4Prefix.generated g hx') List.nil_prefix).trans hx')
      (by omega) (by omega)

end R5ZChain.HZY.Zero
