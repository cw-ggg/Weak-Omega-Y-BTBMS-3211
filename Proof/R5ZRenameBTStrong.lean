import R5ZRenameBTPositive

/-! R5ZBTMaterialStripe、Maximum 的局部版本，只使用正号付款比较。 -/
set_option maxHeartbeats 1900000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTAdmit
open R5ZBTZone (bare)
open R5ZBTMaterial
open R5WReselectReview (Cut)
variable {A d E : Forest} {a o c : ColAddr} {k p i : ℕ} {x y : Cut}

variable {r j n : ℕ} {m : Mark}

theorem stripe_before (s : Stripe E r) (std : InL E) (test : PaidCuts E) (m : c ∈ E.colAddrs)
    (e : c.resolve 0 r = some (outer r)) (l : r ≤ i) (f : c.resolve 0 i = some o) : Earlier E r o := by
  induction N : i using Nat.strongRecOn generalizing i c o with
  | ind i ih =>
    subst i
    rcases l.eq_or_lt with rfl|l
    · obtain rfl := Option.some.inj (f.symm.trans e);exact .inr ⟨0,s.2.1,le_rfl⟩
    have t := (ColAddr.resolve_of_resolve_lt f l).trans e
    have g := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp f).1
    obtain ⟨p,u,b⟩ := s.high std g t
    apply paid_all std test u b
    intro j x h k
    exact ih j ((ColAddr.resolve_lt k).trans_eq (ColAddr.resolve_num f)) g t h k rfl

theorem stripe_paid (s : Stripe E r) (std : InL E) (test : PaidCuts E) (m : c ∈ E.colAddrs)
    (e : c.resolve 0 r = some (outer r)) (k : ℕ) (n : k = (parents E c).length)
    (path : Along E c k 0) : (∃ p, E.colAt c = some (bare p)) ∨ mat E c ≤ mat E (outer r) := by
  obtain ⟨p,f,l⟩ := s.high std m e
  have x := fun i o => stripe_before s std test m e (i:=i) (o:=o)
  rcases paid_all std test f l x with b|⟨_,_,b⟩
  · have t := (List.getElem?_eq_some_iff.mp f).1
    have h : k-1 < (parents E c).length := by omega
    have v : r ≤ cutStart E c k := by
      rw [cutStart,if_neg (by omega),List.getElem?_eq_getElem h,Option.getD_some]
      exact b _ (List.getElem_mem _)
    obtain ⟨_,u,_⟩ := returns_old std x (query_nonempty (by omega) n.le) v (to_along path rfl) s.1
    obtain ⟨rfl,p,ds,y⟩ := bare_query (by omega) n.le u
    have g : ds = [] := by simp [parents,y] at n;exact n
    subst ds;exact .inl ⟨_,y⟩
  exact .inr b

theorem stripe_start (h : Strong x.val.val) (t : DoubleBlock d) : Stripe (adjoin x.val.val d) x.val.val.cols.length := by
  have w := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h).1)
  obtain ⟨cs,g⟩ := t.start
  have l := t.2;rw [g,List.tail_cons] at l
  have id (X : Forest) : Tree.node X.cols = X := by cases X;rfl
  unfold Stripe
  rw [adjoin,← id d,g,ker_shift_node,Tree.cols,List.map_cons,double_shift]
  refine ⟨w,?_,?_⟩
  · simp [Tree.colAt,Tree.forestAt,Tree.cols]
  intro i a u k
  rw [Tree.cols,List.getElem?_append_right u.le] at k
  obtain ⟨j,v⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i-x.val.val.cols.length ≠ 0)
  rw [v,List.getElem?_cons_succ,List.getElem?_map] at k
  obtain ⟨b,f,rfl⟩ := Option.map_eq_some_iff.mp k
  have z := l b (List.mem_of_getElem? f)
  cases b with
  | nil => contradiction
  | cons e t =>
    have q : 1 ≤ e.1 := of_decide_eq_true z
    exact decide_eq_true (show x.val.val.cols.length ≤ shiftVal 1 (x.val.val.cols.length-1) e.1 by
      rw [shiftVal,if_pos q];omega)

theorem strong_bound (p : DoubleBlock d) (h : Strong x.val.val) (v : Local d) (eqx : x.val.val = rootBT) (g : m ∈ visits n d) (b : m.pays = true) :
    (∃ a, m.current = bare a) ∨ m.value ≤ primary d := by
  obtain ⟨a,_,e,vis,t,u⟩ := locate (π:=[]) (E:=d) rfl g
  simp only [level,List.map_nil,List.sum_nil,Nat.zero_add] at e vis
  have mem := (Tree.mem_colAddrs_iff _ _).mpr (by rw [t];rfl)
  have eq : mat (adjoin x.val.val d) (spot x.val.val a) = m.value := by
    rw [mat_spot h mem,e,u];rfl
  have w := positive h
  have start : mat (adjoin x.val.val d) (outer x.val.val.cols.length) = primary d := by
    obtain ⟨cs,q⟩ := p.start
    have z : outer 0 ∈ d.colAddrs := (Tree.mem_colAddrs_iff _ _).mpr (by
      simp [Tree.colAt,Tree.forestAt,q])
    rw [← first_spot,mat_spot h z,outer_num,primary,after,follow,Tree.forestAt,Option.getD_some,List.drop_one]
  by_cases z : a.num 0 = 0
  · rw [zero_addr z,first_spot,start] at eq;exact .inr eq.ge
  have r := spot_resolve x.val.val (root_resolve (c:=a) (Nat.pos_of_ne_zero z))
  rw [first_spot,Nat.add_zero] at r
  let A := x.val.val
  let f := ren A
  obtain ⟨l,last,wk⟩ := any_true.mp b
  have movedLast : (m.map f).current.getLast? = some (f l.1, Tree.map f l.2) := by
    simp [Mark.map,treeMapCol_eq_map,List.getLast?_map,last]
  have mvis : R5ZSupportBT.Covers (adjoin A d) (spot A a) A.cols.length (m.map f).before := by
    intro i x y
    rw [Mark.map,List.getElem?_map] at y
    obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp y
    exact visible_spot _ (by simpa using vis _ _ k)
  have col : (adjoin A d).colAt (spot A a) = some (m.map f).current := by rw [spot_col,t];rfl
  have num : (spot A a).num 0 = A.cols.length+(m.map f).before.length := by
    rw [spot,num_underCol,outer_num,e,Mark.map,List.length_map]
  have len : A.cols.length = 1+off A := by unfold off;change 0 < A.cols.length at w;omega
  have walk : Walk A.cols.length (m.map f).before
      (amount (priceRow (A.cols.length+(m.map f).before.length) (m.map f).current)) (f l.1) := by
    simp only [Mark.map,List.length_map,show A.cols.length + m.before.length = m.before.length + 1 + off A by omega]
    rw [len,amount_move (off A) (by omega : 1 ≤ m.before.length+1)]
    exact (of_returns wk).shifted _
  have path := paid_path (show InL (adjoin A d) by unfold A;rw [eqx];exact v.1) mvis num col movedLast walk
  have st := stripe_start h p
  have ok : InL (adjoin x.val.val d) := by rw [eqx];exact v.1
  rcases stripe_paid st ok (cuts v eqx) ((spot_mem _ _ _).mpr mem) r _ rfl path with ⟨q,j⟩|k
  · left
    have v := Option.some.inj (col.symm.trans j)
    change Tree.mapCol f m.current = bare q at v
    generalize m.current = T at v ⊢
    cases T with
    | nil => contradiction
    | cons e t =>
      obtain ⟨u,F⟩ := e
      rw [treeMapCol_eq_map,List.map_cons] at v
      obtain ⟨a,b⟩ := List.cons.inj v
      have k : F = Tree.empty := by
        have y : Tree.map f F = Tree.empty := (Prod.mk.inj a).2
        cases F with
        | node cs => cases cs with
          | nil => rfl
          | cons => simp [Tree.map,Tree.empty,Tree.mapCols] at y
      have t0 : t = [] := List.map_eq_nil_iff.mp b
      subst t F;exact ⟨_,rfl⟩
  exact .inr ((eq.symm.le.trans k).trans_eq start)

end R5ZRenameBT
