import R5ZSupportBTScan

/-! 活动槽的可见部分与原生地址。 -/
set_option maxHeartbeats 1600000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {n i j k p : ℕ} {E F : Forest} {m : Mark} {c o : ColAddr} {u v : Stack}
  {π : List (ℕ × ℕ)} {bs cs : List Column} {a : Column}

def VisibleAt (E : Forest) (c : ColAddr) (p : ℕ) (v : Visible) :=
  ∃ o, c.resolve 0 p = some o ∧ match v.2 with
  | none => raw E o = v.1
  | some q => o.container c = some ⟨o,v.1.length⟩ ∧ ∃ H t, raw E o = v.1 ++ (q,H) :: t

def Covers (E : Forest) (c : ColAddr) (p : ℕ) (s : Stack) :=
  ∀ i v, s[i]? = some v → VisibleAt E c (p+i) v

theorem Covers.append (h : Covers E c p u) (g : Covers E c (p+u.length) v) :
    Covers E c p (u ++ v) := by
  intro i d a
  by_cases l : i < u.length
  · rw [List.getElem?_append_left l] at a;exact h i d a
  rw [List.getElem?_append_right (not_lt.mp l)] at a
  rw [← Nat.add_sub_of_le (not_lt.mp l),← Nat.add_assoc];exact g _ d a

abbrev level (π : List (ℕ × ℕ)) := (π.map (·.1+1)).sum

theorem prior (f : E.forestAt π = some F) (b : F.cols = bs ++ cs)
    (r : c = ⟨π,bs.length⟩ ∨ ∃ j, π ++ [(bs.length,j)] <+: c.path) :
    Covers E c (level π) (bs.map whole) := by
  intro i v a
  rw [List.getElem?_map] at a
  obtain ⟨d,k,rfl⟩ := Option.map_eq_some_iff.mp a
  have l := (List.getElem?_eq_some_iff.mp k).1
  refine ⟨⟨π,i⟩,(ColAddr.resolve_spec _ _ _ _).mpr ⟨?_,by simp [ColAddr.num,level]⟩,?_⟩
  · rcases r with rfl|⟨j,t,h⟩
    · exact .inr ⟨rfl,l⟩
    exact .inl ⟨π.length,bs.length,j,by rw [← h];simp,by rw [← h];simp,l.le⟩
  change raw E ⟨π,i⟩ = d
  simp [R5Z.Phys.raw,Tree.colAt,f,b,List.getElem?_append_left l,k]

theorem locate (f : E.forestAt π = some F) (a : m ∈ visits n F) :
    ∃ c : ColAddr, π <+: c.path ∧ c.num 0 = level π + m.before.length ∧
      Covers E c (level π) m.before ∧ E.colAt c = some m.current ∧ after E c = m.rest := by
  induction n generalizing m F π with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨bs,d,cs,b,h⟩ := visit_iff.mp a
    let o : ColAddr := ⟨π,bs.length⟩
    have col : E.colAt o = some d := by simp [Tree.colAt,o,f,b]
    rcases h with ⟨es,p,G,t,w,r,h,rfl⟩|⟨_,rfl⟩
    · let ρ := π ++ [(bs.length,es.length)]
      have e : E.forestAt ρ = some G := by
        rw [Tree.forestAt_append,f,Option.bind_some,Tree.forestAt,b]
        simp [r,Tree.forestAt]
      obtain ⟨c,l,y,u,g,q⟩ := ih e h
      have z : level ρ = level π + (bs.length+1) := by simp [level,ρ]
      have base := prior (c:=c) f b (.inr ⟨_,l⟩)
      have act : Covers E c (level π + (bs.map whole).length) [active es p] := by
        intro i v j
        cases i with
        | succ i => simp at j
        | zero =>
          obtain rfl := Option.some.inj j
          rw [Nat.add_zero,List.length_map]
          have num : o.num 0 = level π + bs.length := by simp [o,ColAddr.num,level]
          refine ⟨o,num ▸ EntryAddr.resolve_host (e:=⟨o,es.length⟩) l,?_,G,t,?_⟩
          · exact (ColAddr.container_spec _ _ _).mpr ⟨rfl,l⟩
          rw [R5Z.Phys.raw,col];exact r
      refine ⟨c,(List.prefix_append _ _).trans l,?_,(base.append act).append ?_,g,q⟩
      · simp [Mark.extend,y,z,Nat.add_assoc];omega
      · rw [List.length_append,List.length_map,List.length_singleton,← z];exact u
    · exact ⟨o,List.prefix_refl _,by simp [o,ColAddr.num,level],prior f b (.inl rfl),col,
        by simp [after,follow,o,f,b]⟩

theorem below (h : InL E) (hc : c ∈ E.colAddrs) (hk : k ≤ (parents E c).length)
    (path : Along E c k p) (r : c.resolve 0 p = some o)
    (own : o.container c = some ⟨o,i⟩) : pos (row E o) (query E c k) ≤ i := by
  rw [← scan_eq,← query_eq]
  have hi := container_idx_lt_F7 hc own
  exact cursor_le_of_lt_cutQuery (cutQuery_noninc _ _) hi (cut_barrier_read h hc hk path r own)

theorem visible_read (h : InL E) (hc : c ∈ E.colAddrs) (hk : k ≤ (parents E c).length)
    (path : Along E c k p) {w : Visible} (seen : VisibleAt E c p w) :
    ∃ o, c.resolve 0 p = some o ∧ respond p w (query E c k) = g (row E o) (query E c k) := by
  obtain ⟨o,r,s⟩ := seen
  obtain ⟨a,opt⟩ := w
  have num := ColAddr.resolve_num r
  refine ⟨o,r,?_⟩
  rw [respond,read_g,parents,← R5Z.Phys.raw,List.getElem?_map,row,num]
  cases opt with
  | none =>
    change R5Z.Phys.raw E o = a at s
    rw [s];simp
  | some q =>
    obtain ⟨own,G,t,e⟩ := s
    change R5Z.Phys.raw E o = a ++ (q,G) :: t at e
    have l := below h hc hk path r own
    rw [row,num,e] at l
    rw [e]
    let j := pos (priceRow p (a ++ (q,G) :: t)) (query E c k)
    have len : j ≤ a.length := l
    have eq : pos (priceRow p a) (query E c k) = j := by
      have y : keys (priceRow p a) = (keys (priceRow p (a ++ (q,G) :: t))).take a.length := by
        simp [keys,priceRow]
      rw [pos,y,cursor_take];exact min_eq_right len
    change ((a[pos (priceRow p a) _]?).map Prod.fst).or (some q) = _
    rw [eq]
    change _ = ((a ++ (q,G) :: t)[j]?).map Prod.fst
    rcases len.eq_or_lt with y|y
    · rw [y];simp
    simp [List.getElem?_append_left y,y]

inductive Walk (base : ℕ) (s : Stack) (q : List Key) : ℕ → Prop where
  | done : Walk base s q 0
  | next {i p : ℕ} {v : Visible} : s[i]? = some v → respond (base+i) v q = some p →
      Walk base s q p → Walk base s q (base+i)

theorem Walk.to_root (h : InL E) (hc : c ∈ E.colAddrs) (hk : k ≤ (parents E c).length)
    (vis : Covers E c i u) (path : Along E c k p) (w : Walk i u (query E c k) p) :
    Along E c k 0 := by
  induction w with
  | done => exact path
  | @next j p v e r _ ih =>
    obtain ⟨o,s,t⟩ := visible_read h hc hk path (vis _ _ e)
    apply ih
    exact of_along rfl ((to_along path rfl).tail ((read_edge _ _ _ _ _).mpr ⟨_,s,t.symm.trans r⟩))

theorem root_resolve (h : 0 < c.num 0) : c.resolve 0 0 = some (outer 0) := by
  apply (ColAddr.resolve_spec _ _ _ _).mpr
  refine ⟨?_,outer_num _⟩
  cases e : c.path with
  | nil => exact .inr ⟨e.symm,by simp [ColAddr.num,e] at h;exact h⟩
  | cons b bs => exact .inl ⟨0,b.1,b.2,by rw [e];rfl,by simp,Nat.zero_le _⟩

theorem native_bound {x : Cut} (clean : R5Global.Ordinary.Clean x)
    (vis : Covers x.val.val c i u) (l : 0 < c.num 0)
    {e : ℕ × Forest} (col : x.val.val.colAt c = some a) (last : a.getLast? = some e)
    (w : Walk i u (amount (priceRow (c.num 0) a)) e.1) :
    after x.val.val c < shift 0 (c.num 0) (.node x.val.val.cols.tail) := by
  obtain ⟨b,rfl⟩ := List.getLast?_eq_some_iff.mp last
  let k := b.length+1
  have hc := (Tree.mem_colAddrs_iff _ _).mpr (by rw [col];rfl)
  have len : (parents x.val.val c).length = k := by simp [parents,col,k]
  have start : cutStart x.val.val c k = e.1 := by simp [cutStart,k,parents,col]
  have val : query x.val.val c k = amount (priceRow (c.num 0) (b ++ [e])) := by
    rw [query,cutQuery,row,R5Z.Phys.raw,col,Option.getD_some,List.take_of_length_le (by simp [keys,priceRow,k])];rfl
  rw [← val,← start] at w
  have path := w.to_root (std_inL x.val.property) hc len.ge vis .refl
  have up : IsUpward x.val.val c k 0 := isUpward_iff_parents_D7.mpr
    ⟨hc,len.ge,fun _ g => by rw [List.getElem?_eq_none len.le] at g;contradiction⟩
  have z := native_cut x.val.property up (fun a => by simp [k] at a) path (root_resolve l)
  have o : x.val.val.colAt (outer 0) = some [] := by
    rw [outer,Tree.colAt,Tree.forestAt,Option.bind_some,← List.head?_eq_getElem?];exact head_empty clean
  rw [suffix,suffix,R5Z.Phys.raw,col,R5Z.Phys.raw,o,Option.getD_some,Option.getD_some,
    List.drop_nil,List.drop_eq_nil_of_le (by simp [k]),Nat.sub_zero,ker_shift_node,List.map_cons,board_lt] at z
  change tokens ([] : Column) :: board (follow x.val.val c) <
    tokens ([] : Column) :: board ((follow x.val.val (outer 0)).map (Tree.mapCol (shiftVal 0 (c.num 0)))) at z
  rw [after,ker_shift_node,board_lt,← List.drop_one]
  exact ((List.cons_lt_cons_iff.mp z).resolve_left (lt_irrefl _)).2

theorem visit_prepend (r : E.cols = bs ++ F.cols) (a : m ∈ visits n F) :
    m.extend (bs.map whole) ∈ visits n E := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨ds,d,cs,b,h⟩ := visit_iff.mp a
    refine visit_iff.mpr ⟨bs ++ ds,d,cs,by rw [r,b,List.append_assoc],?_⟩
    rcases h with ⟨es,p,G,t,w,j,k,rfl⟩|⟨l,rfl⟩
    · exact .inl ⟨es,p,G,t,w,j,k,by simp [Mark.extend,List.append_assoc]⟩
    exact .inr ⟨l,by simp [Mark.extend]⟩

theorem from_visit {x : Cut} (clean : R5Global.Ordinary.Clean x)
    (r : x.val.val.cols = bs ++ F.cols) (l : 0 < bs.length) (a : m ∈ visits n F)
    {e : ℕ × Forest} (last : m.current.getLast? = some e)
    (w : Walk bs.length m.before (amount (priceRow (bs.length+m.before.length) m.current)) e.1) :
    m.rest < shift 0 (bs.length+m.before.length) (.node x.val.val.cols.tail) := by
  obtain ⟨c,_,num,v,g,t⟩ := locate (π:=[]) (E:=x.val.val) rfl (visit_prepend r a)
  simp only [Mark.extend,List.length_append,List.length_map,level,List.map_nil,List.sum_nil,
    Nat.zero_add] at num v g t
  have u : Covers x.val.val c bs.length m.before := by
    intro i a b
    have q := v (bs.length+i) a (by
      rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left];exact b)
    simpa using q
  rw [← t,← num];rw [← num] at w
  exact native_bound clean u (by omega) g last w
end R5ZSupportBT
