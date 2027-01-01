import R5ZPhysCash

/-! 只在本次换父的含等路径上调用旧价格。
    只留下严格晚于目标且能按实付回复达到目标的点。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open R5Z.OY.Physical (Replies Starts tag)
variable {E : Forest} {S : Stack} {c o : ColAddr} {q i m p u z : ℕ} {W : List Key}
  {C Z T : List (Token Key)} {a b : Key}

def Focus (E : Forest) (c : ColAddr) (S : Stack) (W : List Key) (q p u : ℕ) : Prop :=
  FPath E c W q u ∧ p < u ∧ (answers S W).reach u p

noncomputable def focused (E : Forest) (c : ColAddr) (S : Stack) (W : List Key) (q p : ℕ) :=
  OY.Physical.query (prices S) (Focus E c S W q p) W

theorem Focus.live (l : Focus E c S W q p u) : u < S.length := by
  obtain ⟨_,g,_⟩ := l.2.2.cases_head.resolve_left l.2.1.ne'
  exact g.1

theorem step_edge (s : StackAt E c S) (n : Noninc W) (a : (answers S W).step u i) :
    Edge E (actualKeys E) c (W.map (↑)) u i := by
  obtain ⟨v,r,_⟩ := s.slot u a.1
  apply (read_edge _ _ _ _ _).mpr
  refine ⟨v,r,?_⟩
  have t := a.2
  rw [real_rest s (List.prefix_refl _) r n] at t
  rw [g,List.head?_eq_getElem?]
  exact (head_iff _ _).mpr t

theorem paid_edge (s : StackAt E c S) (n : Noninc W) (live : u < S.length)
    (e : prices S u = Z ++ tag m a :: tag i b :: T)
    (amt : OY.Physical.amount (Z ++ [tag m a]) = W) :
    FEdge E c W u m ∧ (answers S W).step u i := by
  obtain ⟨v,r,_⟩ := s.slot u live
  let P := Z.map ofLex ++ [(m,a)]
  let D := (i,b) :: T.map ofLex
  have eq : row E v = P ++ D := by
    apply tokens_inj
    rw [← s.earlier r,← prices,e]
    simp [P,D,tokens,tag,Function.comp_def]
  have h : amount P = W := by
    rw [← same_amount]
    simpa [P,tokens,tag,Function.comp_def] using amt
  refine ⟨⟨v,r,?_⟩,live,b,tokens (T.map ofLex),?_⟩
  · rw [eq,← h,f,if_pos (hit_amount P D),pos_amount]
    have len : P.length - 1 = (Z.map ofLex).length := by simp [P]
    rw [len,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [real_rest s (List.prefix_refl _) r n,eq,← h,rest,pos_amount,List.drop_left];rfl

theorem paid_reach (s : StackAt E c S) (h : InL E) (n : Noninc W) (ne : W ≠ [])
    (t : (answers S W).reach i u) : FPath E c W i u := by
  induction t with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (g_refines h ne (step_edge s n e))

theorem steps_same (a : (answers S W).step u i) (b : (answers S W).step u m) : i = m := by
  obtain ⟨y,Z,e⟩ := a.2
  obtain ⟨w,T,t⟩ := b.2
  exact congrArg (fun a : Token Key => (ofLex a).1) (List.cons.inj (e.symm.trans t)).1

theorem narrow_bound (s : StackAt E c S) (h : InL E) (n : Noninc W) (ne : W ≠ [])
    (l : FPath E c W q m) (tail : (answers S W).reach i p)
    (d : (answers S W).bound m i C) : (focused E c S W q p).bound m i C := by
  obtain ⟨u,t,a,k⟩ := d
  have ip := fle h.1 (paid_reach s h n ne tail)
  have pu := ip.trans_lt (edge_lt h.1 (step_edge s n a))
  have endp := l.trans (paid_reach s h n ne t)
  refine ⟨u,?_,⟨⟨endp,pu,.head a tail⟩,a.2⟩,k⟩
  clear endp
  induction t using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head v y step r ih =>
    have lt := edge_lt h.1 (step_edge s n step)
    have py := pu.trans_le (fle h.1 (paid_reach s h n ne r))
    exact .head ⟨⟨l,py.trans lt,.head step (r.trans (.head a tail))⟩,step.2⟩
      (ih (l.trans (g_refines h ne (step_edge s n step))))

theorem focus_bypass (std : IsStd E) (s : StackAt E c S) (n : Noninc W) (ne : W ≠ [])
    (q p : ℕ) : OY.Physical.Bypass (prices S) (Focus E c S W q p) W := by
  intro u m i Z a b T live e lt amt
  obtain ⟨j,g,t⟩ := live.2.2.cases_head.resolve_left live.2.1.ne'
  obtain ⟨edge,k⟩ := paid_edge s n live.live e amt
  obtain rfl := steps_same g k
  exact narrow_bound s (std_inL std) n ne (live.1.tail edge) t
    (native_bypass std s W live.live e lt amt)

end R5Z.Phys
