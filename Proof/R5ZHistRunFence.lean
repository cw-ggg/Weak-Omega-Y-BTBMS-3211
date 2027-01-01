import R5ZHistRunFirst
/-! 上取会抬高最后一笔。只要上界首列的内价闭合，就能在首列传回比较，不用在其后补出上界森林。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {w x p q i : ℕ} {A P R T : Stack} {a b c l : Column} {D G H F V J K : Forest}

def Slots (A : Stack) (a : Column) := ∀ e ∈ a, Sealed (A ++ [a]) e.2

theorem last_first (k : Last w l p J q H c R)
    (e : Finish A (lastBit [] l p J) (forest ((l ++ [(p,K)])::T)))
    (h : single (move w 1 l ++ (q,H)::c) ≤ single (move w 1 a)) (u : Slots A a) :
    single (l ++ [(p,K)]) ≤ single a := by
  have k0 : Last w l p J q H c [] := by
    cases k with
    | whole f g h _ => exact .whole f g h rfl
    | found _ y =>
      rcases y with ⟨rfl,rfl,rfl⟩|⟨rfl,hit0⟩
      · exact .found (fun _ => .here _ _ _ _ _) (.inl ⟨rfl,rfl,rfl⟩)
      exact .found (fun _ => .inside _ _ _ _ _ hit0) (.inr ⟨rfl,hit0⟩)
  have le : lastBit [] l p J ≤ single a := by
    rw [← k0.project [],project_le,single,Phys.shift_cols,List.map_singleton]
    -- 先只取旧表首列，严格后文不参加比较。
    exact h
  by_contra! bad
  obtain ⟨Y,X,rfl,j,y⟩ := column_interval le bad
  obtain ⟨K',inner,_,fin⟩ := finish_split e
  obtain ⟨U,t,_⟩ := fin.split
  have eq : K = K' := by simpa [forest] using (List.append_singleton_inj.mp
    (List.cons.inj (Tree.node.inj t)).1).2
  subst K'
  rcases inner with rfl|cl
  · exact y.not_ge j
  have gt : Tree.empty < J := Forest.empty_lt (by
    rintro rfl;obtain rfl := Protect.close_same cl .empty;exact y.not_ge j)
  have same := (Agree.refl A).snoc (public_send A.length p l X gt j)
  rw [List.append_nil] at cl
  exact y.not_ge (cl.le same (u (p,Y) (by simp)) j)

theorem project_first (v : Formed V) (e : Closes A (project w V) G) (u : Slots A a)
    (h : ∀ d, V.cols.head? = some d → single d ≤ single (move w 1 a)) (f : G.cols.head? = some b) :
    single b ≤ single a := by
  obtain ⟨P,l,p,J,q,H,c,R,rfl,k,y⟩ := last_origin v (.inr e) (by rintro rfl;contradiction)
  obtain ⟨K,_,_,fin⟩ := finish_split y
  obtain ⟨T,rfl,_⟩ := fin.split
  cases P with
  | nil =>
    obtain rfl := Option.some.inj f
    exact last_first k y (h _ rfl) u
  | cons d P =>
    obtain rfl := Option.some.inj f
    apply le_of_not_gt
    intro less
    have m := (shift_lt_shift w 1).mpr less
    rw [single,single,Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton] at m
    exact m.not_ge (h _ rfl)

theorem reply_slots (pub : Public (A ++ [b]) A.length) (h : Slots A b)
    (m : mark (priceRow A.length b) = some i) :
    Slots (A ++ [b]) (headColumn A.length (A.length+1) b (due (priceRow A.length b) i)) := by
  intro e t
  obtain ⟨v,u,rfl⟩ := List.mem_map.mp t
  have k := (copied_slots (priceRow A.length b) A.length (i+1) (mark_spec m).1).subset
    (List.mem_map.mpr ⟨v,u,rfl⟩)
  obtain ⟨z,g,f⟩ := List.mem_map.mp k
  obtain ⟨y,d,rfl⟩ := List.mem_map.mp g
  change relKey A.length y.2 = v.2 at f
  change Sealed _ (mount (A.length+1) v.2)
  rw [← f,mount_relative]
  exact (buffered pub [b] _).seal (h _ d)

theorem reply_first (ear : Earlier x b) (Q : List Key) (e : Early x Q) :
    firstBill x (headColumn x (x+1) b Q) = Q := by
  have k : (rest (priceRow x b) Q).takeWhile (fun y => y.1 == x) = [] := by
    generalize g : rest (priceRow x b) Q = R
    cases R with
    | nil => rfl
    | cons v R =>
      have a := old_tail ear Q v (by rw [g];exact List.mem_cons_self)
      rw [List.takeWhile_cons,if_neg (by simpa using a.ne)]
  have t : ∀ u ∈ bill x Q, (u.1 == x) = true := by
    intro u m;obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;exact beq_self_eq_true _
  rw [firstBill,head_relative (by omega) b e,reply,List.takeWhile_append_of_pos t,k,List.append_nil,keys_bill]

theorem moved_reply (ear : Earlier x b) {Q : List Key} (e : Early x Q) :
    priceRow (x+1+1) (move x 1 (headColumn x (x+1) b Q)) = reply (x+1) (priceRow x b) Q := by
  have k := moved_inner 1 (Nat.le_succ x) (headColumn x (x+1) b Q)
  unfold PhysBT.row at k
  have f : fees x 1 Q = Q := early_fixed _ le_rfl e
  have t := moved_rest x 1 (priceRow x b) Q
  rw [f,moved_old _ le_rfl ear] at t
  rw [k,head_relative (by omega) _ e,reply,moved,List.map_append]
  change moved x 1 (bill x Q) ++ moved x 1 (rest (priceRow x b) Q) = _
  rw [← moved_bill,← t,f,shiftVal,if_pos le_rfl];rfl

/-- 原首冠的第一孩子只比较带父相对价。 -/
def Ceiling (x : ℕ) (b : Column) (V : Forest) := ∀ i, mark (priceRow x b) = some i →
  ∀ a, V.cols.head? = some a → tokens (priceRow (x+1+1) a) ≤
    tokens (reply (x+1) (priceRow x b) (due (priceRow x b) i))

theorem projected_cap (pub : Public (A ++ [b]) A.length) (h : Slots A b)
    (ear : Earlier A.length b) (v : Formed V) (e : Closes (A ++ [b]) (project A.length V) G)
    (cap : Ceiling A.length b V) : ActualCap A.length b G := by
  intro i m c f
  have l := project_first v e (reply_slots pub h m) (fun d y => by
    rw [price_le (A.length+1+1),moved_reply ear (due_early _)]
    exact cap i m d y) f
  exact (first_mono (reply_earlier ear (due_early _)) l).trans_eq (reply_first ear _ (due_early _))

end R5Z.HistRun
