import R5ZBTMaterialSender

/-! 在实际接入的底树中按栈位归纳，付款强列的材料不超过首材料。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {r p i n j k : ℕ} {a : Column} {E F d : Forest} {c o : ColAddr} {W : List Key}
    {x y : Cut}

def Stripe (E : Forest) (r : ℕ) := 0 < r ∧ E.colAt (outer r) = some doubleRoot ∧
  ∀ i a, r < i → E.cols[i]? = some a → stays r a = true

theorem outer_path : c.resolve 0 r = some (outer r) ↔
    match c.path with
    | [] => r < c.col
    | (i,_) :: _ => r ≤ i := by
  rw [ColAddr.resolve_spec,and_iff_left (outer_num _)]
  rw [ColAddr.OnStack]
  cases e : c.path with
  | nil => simp
  | cons v t =>
    obtain ⟨i,j⟩ := v
    constructor
    · rintro (⟨k,ci,ei,a,b,s⟩|⟨u,_⟩)
      · cases k with
        | zero => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a);exact s
        | succ => contradiction
      contradiction
    intro l;exact .inl ⟨0,i,j,rfl,rfl,l⟩

theorem Stripe.high (s : Stripe E r) (l : InL E) (m : c ∈ E.colAddrs)
    (e : c.resolve 0 r = some (outer r)) : ∃ p, (parents E c)[0]? = some p ∧ r ≤ p := by
  obtain ⟨a,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [parents,g,Option.getD_some]
  obtain ⟨π,k⟩ := c
  rw [outer_path] at e
  cases π with
  | nil =>
    have y := s.2.2 k a e g
    cases a with
    | nil => contradiction
    | cons a t => exact ⟨_,rfl,of_decide_eq_true y⟩
  | cons v t =>
    obtain ⟨i,j⟩ := v
    change r ≤ i at e
    cases t using List.reverseRecOn with
    | nil =>
      obtain ⟨q,H,b,rfl,u⟩ := condI_col_D7 l.2.1 (e:=⟨outer i,j⟩) (j:=k) g
      exact ⟨_,rfl,e.trans ((outer_num i).symm.le.trans u)⟩
    | append_singleton t w =>
      obtain ⟨a,b⟩ := w
      obtain ⟨q,H,b',rfl,u⟩ := condI_col_D7 l.2.1 (e:=⟨⟨(i,j)::t,a⟩,b⟩) (j:=k) g
      exact ⟨_,rfl,le_trans (by simp [ColAddr.num];omega) u⟩

theorem Stripe.earlier (s : Stripe E r) (std : IsStd E) (m : c ∈ E.colAddrs)
    (e : c.resolve 0 r = some (outer r)) (l : r ≤ i) (f : c.resolve 0 i = some o) : Earlier E r o := by
  induction N : i using Nat.strongRecOn generalizing i c o with
  | ind i ih =>
    subst i
    rcases l.eq_or_lt with rfl|l
    · obtain rfl := Option.some.inj (f.symm.trans e);exact .inr ⟨0,s.2.1,le_rfl⟩
    have t := (ColAddr.resolve_of_resolve_lt f l).trans e
    have g := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp f).1
    obtain ⟨p,u,b⟩ := s.high (std_inL std) g t
    apply earlier_all std u b
    intro j x h k
    exact ih j ((ColAddr.resolve_lt k).trans_eq (ColAddr.resolve_num f)) g t h k rfl

theorem Stripe.paid (s : Stripe E r) (std : IsStd E) (m : c ∈ E.colAddrs)
    (e : c.resolve 0 r = some (outer r)) (k : ℕ) (n : k = (parents E c).length)
    (path : Along E c k 0) : (∃ p, E.colAt c = some (bare p)) ∨ mat E c ≤ mat E (outer r) := by
  obtain ⟨p,f,l⟩ := s.high (std_inL std) m e
  have x := fun i o => s.earlier std m e (i:=i) (o:=o)
  rcases earlier_all std f l x with b|⟨_,_,b⟩
  · have t := (List.getElem?_eq_some_iff.mp f).1
    have h : k-1 < (parents E c).length := by omega
    have v : r ≤ cutStart E c k := by
      rw [cutStart,if_neg (by omega),List.getElem?_eq_getElem h,Option.getD_some]
      exact b _ (List.getElem_mem _)
    obtain ⟨_,u,_⟩ := returns_old (std_inL std) x (query_nonempty (by omega) n.le) v (to_along path rfl) s.1
    obtain ⟨rfl,p,ds,y⟩ := bare_query (by omega) n.le u
    have g : ds = [] := by simp [parents,y] at n;exact n
    subst ds;exact .inl ⟨_,y⟩
  exact .inr b

theorem installed_stripe (h : Admission x y d) (t : DoubleBlock d) : Stripe y.val.val x.val.val.cols.length := by
  have w := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
  obtain ⟨cs,g⟩ := t.start
  have l := t.2;rw [g,List.tail_cons] at l
  have id (X : Forest) : Tree.node X.cols = X := by cases X;rfl
  rw [h.2.2];unfold Stripe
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
end R5ZBTMaterial
