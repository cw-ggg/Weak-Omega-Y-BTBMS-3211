import R4LowerData
import R4PrefixInner

/-! Explicit clipping of a restored inner entry, without global totality. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R4Lower
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open R4Prefix (Ctx Path generated)
open R4Prefix.Ctx (Below)

variable {u v j r z : Nat} {f : Frame} {c s : Column} {src h x : Expr}

def slot (u j z : Nat) (h : Expr) := (pile u j).snoc ((bare (u+1)).snoc z h)

/-- The two `addr` heads are inside the restored slot. The first bare token
swallows the single bare donor token. The remaining donor slot is replaced
with its empty height, so the only added parent is `z`. -/
theorem double (len : f.b.columns.length = u) (j z : Nat) :
    Raw.fs (f.put (slot u j z (.snoc .nil (two (addr u j) (addr u j))))) 1 =
      some (f.put (slot u j z (.snoc .nil (two (addr u j) z)))) := by
  let a := addr u j
  let t := Expr.snoc .nil (two a a)
  let y := slot u j z t
  let m : Focus := ⟨a,a+1,bare a,1,false⟩
  have e : u+1+(pile u j).columns.length+1 = a := by rw [pile_length]; rfl
  have loc : locate (u+1) y = some m := by simp [y,slot,locate,a,addr,t,two,bare,Expr.columns,m,above]
  have lt : u+1 < a := by unfold a addr; omega
  have idx : y.columns[a-(u+1)-1]? = some ((bare (u+1)).snoc z t) := by
    rw [show a-(u+1)-1 = (pile u j).columns.length by omega]
    exact List.getElem?_concat_length
  have aft : Expr.ofColumns (y.columns.drop (a-(u+1))) = .nil := by
    rw [List.drop_eq_nil_of_le (by simp [y,slot,Expr.columns,a,addr]; omega)]; rfl
  have ret : retain a (a+1-a) ((bare (u+1)).snoc z t).entries (bare a).entries = [(z,t)] := by
    change retain _ _ [(u+1,.nil),(z,t)] [(a,.nil)] = _
    rw [retain,raise,(cmp_eq_iff _ _).mpr rfl]; rw [retain]
  have ry : run (u+1) y 1 = some (slot u j z (.snoc .nil (two a z))) := by
    have l : locate a t = some ⟨a,a+1,bare a,0,false⟩ := by simp [t,two,bare,locate,Expr.columns]
    rw [show y = slot u j z t from rfl,slot,run,e,l]
    simp only [Bool.false_eq_true,false_and,false_or,lt_self_iff_false,if_false]
    change splice (u+1) y m 1 = _
    unfold splice
    rw [if_neg (by simp [m,y,slot,Expr.columns,a,addr]; omega)]
    simp only [m,idx,Option.getD_some,aft,ret,reduceCtorEq,and_false,if_false,loop,prepend,
      Nat.zero_mul, Nat.zero_add, Nat.one_mul,if_true,← raised_entries,fixedCol]
    change some (replace 0 0 [two a z] 1 (slot u j z t)) = _
    simp [slot,t,replace,fixed0,fixedCol,bump,Expr.columns,Expr.ofColumns]
  change Raw.fs (f.put y) 1 = _
  rw [Raw.fs,Frame.put,run,Nat.zero_add,len,loc]
  simp only [m,Bool.false_eq_true,false_and,false_or,lt,if_true,if_false,ry,Option.map_some]
  rfl

theorem low_slot (len : f.b.columns.length = u)
    (g : Generated (f.put (slot u j z (.snoc .nil c))))
    {es : List Entry} (e : c.entries = (addr u j,.nil) :: es) (bd : Below (u+1) es) :
    Path (f.put (slot u j z (.snoc .nil (bare (addr u j)))))
      (f.put (slot u j z (.snoc .nil c))) := by
  let C := (Ctx.root.push f.b f.P f.p).push (pile u j) (bare (u+1)) z
  have live : ∀ i < u+1, C.Live .nil i := by
    intro i hi _ _ _
    exact .inl ⟨by simp [len]; omega,by simp [len,hi],trivial⟩
  exact C.heads_below .nil (u+1) live (c:=bare (addr u j)) (d:=c) (by simp [bare]) g e bd

theorem clip_slot (len : f.b.columns.length = u) (hu : z ≤ u)
    (g : Generated (f.put (slot u j z h))) (low : LowStart u (addr u j) h) :
    Path (f.put (slot u j z (.snoc .nil (bare (addr u j))))) (f.put (slot u j z h)) := by
  obtain ⟨c,cs,e,rfl|⟨es,ec,bd⟩⟩ := low
  · let a := addr u j
    let C := (Ctx.root.push f.b f.P f.p).push (pile u j) (bare (u+1)) z
    have cut := C.columns (x:=h) (y:=.snoc .nil (two a a)) g ⟨cs,e.symm⟩
    have step : Path (f.put (slot u j z (.snoc .nil (two a z)))) (f.put (slot u j z h)) :=
      .head ⟨by simp [Frame.put],1,double len j z⟩ cut
    exact (low_slot len (z:=z) (c:=two a z) (generated g step) (es:=[(z,.nil)]) rfl
      (by simp [Below]; omega)).trans step
  · let C := (Ctx.root.push f.b f.P f.p).push (pile u j) (bare (u+1)) z
    have cut := C.columns (x:=h) (y:=.snoc .nil c) g ⟨cs,e.symm⟩
    exact (low_slot len (z:=z) (generated g cut) ec bd).trans cut

theorem restored_clip (g : Generated src) (a : Base f u) (hs : Shell u s)
    (hz : 0 < z) (hu : z ≤ u) (hx : f.Reach src (ctrl u j s z)) :
    ∃ h, f.Reach src ((pile u j).snoc (s.snoc z h)) ∧
      (s = bare (u+1) → LowStart u (addr u j) h) := by
  obtain ⟨y,fs,c,cs,h,es,eq,ec,bd,ls⟩ := bounded_lower a hs hz hu j
  have hy := hx.next fs
  have cut := R4Prefix.height (y:=(pile u j).snoc c) (x:=y) (b:=f.b) (c:=f.P) (p:=f.p)
    (generated g hy) ⟨cs,by rw [Expr.columns,eq]; simp⟩
  have ect : c.entries = (s.snoc z h).entries ++ es := by simp [Column.entries,ec]
  have path := R4Prefix.inner_below (c:=s.snoc z h) (generated (generated g hy) cut) (by simp) ect
    (by rw [a.len]; exact bd)
  exact ⟨_,path.trans (cut.trans hy),ls⟩

theorem direct_down (g : Generated src) (a : Base f u) (hs : Shell u s)
    (hx : f.Reach src (ctrl u j s z)) (hu : z ≤ u) (hv : v ≤ z) :
    f.Reach src (ctrl u j s v) := by
  induction z with
  | zero => exact (Nat.eq_zero_of_le_zero hv).symm ▸ hx
  | succ z ih =>
    rcases hv.eq_or_lt with rfl|lt
    · exact hx
    obtain ⟨h,hx',_⟩ := restored_clip g a hs (Nat.succ_pos z) hu hx
    let C := (Ctx.root.push f.b f.P f.p).push (pile u j) s (z+1)
    exact ih ((C.columns (x:=h) (y:=.nil) (generated g hx') List.nil_prefix).trans hx')
      (by omega) (by omega)

theorem direct_sentinel (g : Generated src) (a : Base f u)
    (hx : f.Reach src (ctrl u j (bare (u+1)) z)) (hu : z ≤ u) (hv : v < z) :
    f.Reach src (ctrl u j (two (u+1) (v+1)) v) := by
  have next := direct_down g a (Shell.one _) hx hu (show v+1 ≤ z from hv)
  obtain ⟨h,hx',ls⟩ := restored_clip g a (Shell.one _) (Nat.succ_pos v) (by omega) next
  have path := clip_slot a.len (show v+1 ≤ u by omega) (generated g hx') (ls rfl)
  exact Frame.Reach.next (path.trans hx') (sentinel a.len j v)

#print axioms double
#print axioms direct_down
#print axioms direct_sentinel
end R4Lower
