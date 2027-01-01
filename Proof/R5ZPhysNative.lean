import R5ZPhysOrder

/-! §2.3 与 §6.1。实际付款边上的原生核准许，取消已读实槽后仍严格。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT

variable {E : Forest} {c o : ColAddr} {k p : ℕ}

def raw (E : Forest) (c : ColAddr) : Column := (E.colAt c).getD []

def row (E : Forest) (c : ColAddr) := priceRow (c.num 0) (raw E c)

def follow (E : Forest) (c : ColAddr) :=
  ((E.forestAt c.path).getD Tree.empty).cols.drop (c.col + 1)

def suffix (E : Forest) (c : ColAddr) (k : ℕ) : Forest :=
  .node ((raw E c).drop k :: follow E c)

def query (E : Forest) (c : ColAddr) (k : ℕ) := cutQuery (keys (row E c)) k

abbrev Along (E : Forest) (c : ColAddr) (k : ℕ) (p : ℕ) :=
  Path E (actualKeys E) c (cutQuery (actualKeys E c) k) (cutStart E c k) p

/-- 空前段在内价里另须不越过宿主。非空前段自动满足。 -/
def InLevel (c : ColAddr) (k p : ℕ) := k = 0 →
  ∀ π ci ei, c.path = π ++ [(ci, ei)] → (⟨π, ci⟩ : ColAddr).num 0 ≤ p

theorem success (std : IsStd E) (up : IsUpward E c k p) (seen : p < c.num 0)
    (inside : InLevel c k p) (path : Along E c k p) :
    Success (litCap E c k p) (localSuffix E c) := by
  have h := std_inL std
  obtain ⟨hc,hk,_⟩ := isUpward_iff_parents_D7.mp up
  apply cap_completion h (std_condP std) (cof_of_KS h (KS_std std)) c k p up
  · exact condV_litCap_D7 h.1 hc hk seen
  · exact condI_litCap_D7 h.2.1 hc hk inside
  apply condAK_litCap_D7 h up
  exact active_path_of_actual_G3 hc
    (fun _ he con => cut_barrier h.1 h.2.2.2.1 h.2.2.2.2 he hc con hk) path

theorem query_eq (E : Forest) (c : ColAddr) (k : ℕ) :
    cutQuery (actualKeys E c) k = (query E c k).map (↑) := by
  have h : actualKeys E c = (keys (row E c)).map (↑) := by
    simp [actualKeys,row,keys,priceRow,raw,Function.comp_def]
  rw [h,query,cutQuery,cutQuery,← List.map_take,nu_map WithTop.coe_strictMono]

theorem scan_eq (E : Forest) (o : ColAddr) (W : List Key) :
    cursor (actualKeys E o) (W.map (↑)) = pos (row E o) W := by
  have h : actualKeys E o = (keys (row E o)).map (↑) := by
    simp [actualKeys,row,keys,priceRow,raw,Function.comp_def]
  rw [h,cursor_map WithTop.coe_strictMono];rfl

theorem cap_cursor (h : InL E) (up : IsUpward E c k p) (path : Along E c k p)
    {rd : RootData} (hr : rootData (litCap E c k p) = some rd)
    (defd : KernelDefined (litCap E c k p) rd) :
    rd.cursor = pos (row E rd.col) (query E c k) := by
  obtain ⟨hc,hk,_⟩ := isUpward_iff_parents_D7.mp up
  obtain ⟨r,_,_,_,_,owner,_⟩ := rootData_path (stopData_litCap up) hr
  change c.resolve 0 p = some rd.col at r
  have st := ((ColAddr.resolve_spec 0 _ _ _).mp r).1
  obtain ⟨yes,no⟩ := colAt_litCap_onStack (k := k) (p := p) hc st
  rw [rootCursor_litCap_G4 up hr,← scan_eq,← query_eq]
  cases co : rd.col.container c with
  | none => simp only [actualKeys,no co]
  | some e =>
    have own : rd.owner = true := owner.mpr (by change (rd.col.container c).isSome;rw [co];rfl)
    have he := container_idx_lt_F7 hc co
    obtain ⟨par,pre⟩ := yes e co
    apply cursor_eq_of_take_eq pre
    · have len : (rootCol (litCap E c k p) rd).length ≤ e.idx+1 := by
        have le : (parents (litCap E c k p) rd.col).length ≤ e.idx+1 := by
          rw [par,List.length_take];omega
        simpa [parents,rootCol] using le
      rw [← rootCursor_litCap_G4 up hr]
      by_contra! bad
      exact defd own (List.drop_eq_nil_of_le (len.trans bad))
    · exact cursor_le_of_lt_cutQuery (cutQuery_noninc _ _) he (cut_barrier_read h hc hk path r co)

/-- 任一原生标准输入，在所有可达的上升位置，整张同层后缀严格受界。
    横列可在任意深度，允许同一真实内价的宿主出现在路径上。 -/
theorem native_cut (std : IsStd E) (up : IsUpward E c k p)
    (inside : InLevel c k p) (path : Along E c k p) (r : c.resolve 0 p = some o) :
    suffix E c k < shift p (c.num 0-p) (suffix E o (pos (row E o) (query E c k))) := by
  have seen := (ColAddr.resolve_isSome_iff 0 c p).mp (by rw [r];rfl) |>.2
  obtain ⟨sd,rd,hs,hr,defd,b⟩ := success std up seen inside path
  have C := cap_cursor (std_inL std) up path hr defd
  obtain rfl := Option.some.inj (hs.symm.trans (stopData_litCap up))
  obtain ⟨ro,_,idx,_⟩ := rootData_spec hs hr
  change c.resolve 0 p = some rd.col at ro
  obtain rfl := Option.some.inj (r.symm.trans ro)
  obtain ⟨hc,hk,_⟩ := isUpward_iff_parents_D7.mp up
  have v := condV_litCap_D7 (std_inL std).1 hc hk seen
  rw [filling_identity v hs hr,context_litCap_localSuffix up hs] at b
  have un : localSuffix E c = diamond ((raw E c).take k) (suffix E c k) := by
    obtain ⟨F,col,hF,hc',he,_⟩ := localSuffix_spec_G6 hc
    simp only [he,raw,suffix,follow,hc',hF,Option.getD_some,diamond,List.take_append_drop]
  let n := capPos E c 0 + mu (localSuffix E c)
  change localSuffix E c < diamond ((raw E c).take k)
    (shift p (c.num 0-p) (rootTail (safePrefix E n) rd rd.cursor)) at b
  conv_lhs at b => rw [un]
  have less := (diamond_lt_diamond_iff_G7 _ (X := suffix E c k)
    (X' := shift p (c.num 0-p) (rootTail (safePrefix E n) rd rd.cursor))
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp b
  have t := less.trans_le (shift_le_shift_D3 _ _ (root_tail_le E rd n rd.cursor))
  rw [rootTail,idx,C] at t
  exact t

end R5Z.Phys
