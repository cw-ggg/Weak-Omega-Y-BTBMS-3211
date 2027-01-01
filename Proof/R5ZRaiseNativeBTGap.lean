import R5ZRaiseNativeBTMaterial
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Head Above past past_num zone_lead Law Ticket Rule col_mem StrongAt bare_zero bare_one owner_large inner_strict internal)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

theorem bank_strong (a : Law E) (b : Bank R E F c z s t f) (h : Link s t f) (zero : Live s 1)
    (fix : f 1 = 0) (l : Live s p) (pos : 0 < f p) (r : z.resolve 0 (f p) = some w) : StrongAt F w := by
  obtain ⟨o,w',u,v,g,n,es,x,y,_,m,k,_⟩ := b _ l pos
  obtain rfl := Option.some.inj (y.symm.trans r)
  obtain ⟨q,i⟩ := a.nonempty o (col_mem m.source) (by rw [ColAddr.resolve_num x];exact above h zero fix l)
  refine ⟨_,m.target,?_,k⟩
  rw [Head,parents,m.source] at i;cases es with
  | nil => contradiction
  | cons => simp [dst]

theorem bank_unit (vF : CondV F) (a : Law E) (b : Bank R E F c z s t f) (h : Link s t f) (zero : Live s 1)
    (fix : f 1 = 0) (l : Live s p) (path : GPath F z unitQ (f p) q)
    (pos : 0 < q) (r : z.resolve 0 q = some w) : StrongAt F w := by
  have aux : ∃ i, Live s i ∧ f i = q := by
    clear pos r
    induction path with
    | refl => exact ⟨_,l,rfl⟩
    | tail _ e ih =>
      obtain ⟨i,y,rfl⟩ := ih
      obtain ⟨o,w,u,v,g,n,es,_,k,t,m,_⟩ := b _ y ((Nat.zero_le _).trans_lt (edge_lt vF e))
      obtain ⟨w',r,j⟩ := e
      obtain rfl := Option.some.inj (r.symm.trans k)
      rw [Scan.resp_eq_parents] at j
      rw [(m.slot t _).1] at j
      obtain ⟨q,d,rfl⟩ := Option.map_eq_some_iff.mp j
      exact ⟨_,(m.slot t _).2 _ d,rfl⟩
  obtain ⟨_,t,rfl⟩ := aux;exact bank_strong a b h zero fix t pos r

theorem bare_rule (a : Law E) (b : Bank R E F c z s t f) (h : Link s t f) (zero : Live s 1)
    (fix : f 1 = 0) (l : Live s p) (e : F.colAt z = some (bare (f p))) (lt : f p < z.num 0) (min : ℕ)
    (path : Base F z (z.num 0-1) (f p))
    (back : CondV F → ∀ i w, Base F z (z.num 0-1) i → z.resolve 0 i = some w → f p < i → i < min → Above F w (f p) ∨ StrongAt F w)
    (inside : CondV F → ∀ k w, min ≤ k → IsUpward F z 0 k → Along F z 0 k → z.resolve 0 k = some w → Ticket F z w 0 k) : Rule F z := by
  have slot {i q X} (r : F.entryAt ⟨z,i⟩ = some (q,X)) : q = f p ∧ X = Tree.empty := by
    rw [Tree.entryAt,e,Option.bind_some] at r
    exact Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? r))
  constructor
  · intro i q H r;rw [(slot r).1];exact lt
  · intro i q H r;rw [(slot r).2];simp [Tree.empty,Tree.cols]
  · intro i x y _ d;simp [R5Z.Phys.raw,e,bare] at d
  · intro i q r
    rw [parents,e] at r
    cases i with
    | zero => obtain rfl := Option.some.inj r;exact path
    | succ i => simp [bare] at r
  · intro i q H w j d G r _ k u;rw [(slot r).2];exact owner_large (col_mem e) k u
  intro v w k i pos up t r
  obtain ⟨_,n,u⟩ := isUpward_iff_parents_D7.mp up
  rw [parents,e] at n;change k ≤ 1 at n
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · have j := u (f p) (by rw [parents,e];rfl)
    by_cases d : i < min
    · exact bare_zero v e path t j r (back v i w t r j d)
    exact inside v _ _ (not_lt.mp d) up t r
  have y : query F z 1 = unitQ := by rw [query,R5Z.Phys.row,R5Z.Phys.raw,e];rfl
  have m := to_along t y
  rw [show cutStart F z 1 = f p by rw [cutStart,parents,e];rfl] at m
  exact bare_one e (bank_unit v a b h zero fix l m pos r) _

theorem root_rule (a : Law E) (e : Entry R E F c z s t f) (l : Live s p)
    (x : Head E c p) (h : R5ZBTMaterial.Frame F z (f p) Y)
    (y : (localSuffix F z).cols = paintAll (z.num 0) (f p) Y.cols ++ ds)
    (std : IsStd Y) (m : Y.cols[j]? = some []) : Rule F (past z j) := by
  have r : F.colAt (past z j) = some (bare (f p)) := h.outer m
  have u := (e.link.live l).lt.trans_eq e.new.symm
  have inner (v : CondV F) (k w) (lo : z.num 0 ≤ k) (up : IsUpward F (past z j) 0 k)
      (t : Along F (past z j) 0 k) (s : (past z j).resolve 0 k = some w) : Ticket F (past z j) w 0 k :=
    inner_strict h std v (col_mem (c:=outer j) m) lo (Nat.zero_le _) up t s
  cases j with
  | zero =>
    have g : Head F z (f p) := by rw [Head,parents,show F.colAt z = _ from r];rfl
    have y := e.first l x a.legal
    refine bare_rule a e.bank e.link e.anchor.one e.anchor.fix l r u _ y ?_ inner
    intro v i w path r lt _
    rcases e.back v g path r with h|⟨q,v,_,rfl⟩
    · exact .inl h
    exact .inr (bank_strong a e.bank e.link e.anchor.one e.anchor.fix v ((Nat.zero_le _).trans_lt lt) r)
  | succ j =>
    obtain ⟨t,k⟩ := zone_lead (std_inL std) h.1 y (Nat.succ_pos j) (List.getElem?_eq_some_iff.mp m).1.le
    refine bare_rule a (e.bank.skip 0 (j+1)) (e.link.skip _ _) (e.anchor.one.append _) e.anchor.fix (l.append _) r
      (by rw [past_num];omega) _ t.path ?_ inner
    intro v i w path s lt lo
    exact (lt.not_ge (path_le v (k _ _ path s lo))).elim

theorem internal_all (f : R5ZBTMaterial.Frame E z p Y) (std : IsStd Y) (m : c ∈ Y.colAddrs)
    (ne : R5Z.Phys.raw Y c ≠ []) : Total E (underCol z c) := by
  refine ⟨internal f std m ne,?_⟩
  intro v k w up t r
  have n := (isUpward_iff_parents_D7.mp up).2.1
  rw [f.ps ne,List.length_map] at n
  have lt : 0 < (parents Y c).length := by rw [parents,← R5Z.Phys.raw,List.length_map];exact List.length_pos_of_ne_nil ne
  have eq := up_end up;rw [f.ps ne,List.length_map] at eq
  have pos := lt.trans_eq eq.symm
  have q : (parents E (underCol z c))[k-1]? = some ((parents Y c)[k-1]'(by omega)+z.num 0) := by
    rw [f.ps ne,List.getElem?_map,List.getElem?_eq_getElem (by omega : k-1 < (parents Y c).length)];rfl
  have h : k-1 < (actualKeys E (underCol z c)).length := by
    rw [show (actualKeys E (underCol z c)).length = (parents E (underCol z c)).length by simp [actualKeys,parents],
        f.ps ne,List.length_map];omega
  have j : z.num 0 ≤ cutStart E (underCol z c) k := by
    rw [cutStart,if_neg (by omega),q,Option.getD_some];omega
  obtain ⟨k',e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [e] at h j t;rw [Nat.succ_sub_one] at h
  exact (not_le.mpr ((Nat.zero_le _).trans_lt f.1) ((R5ZRenameBTFull.boundary f m).path
    (boundary_ne_nil h) (cutQuery_noninc _ _) j t)).elim
end R5ZRaiseNativeBT
