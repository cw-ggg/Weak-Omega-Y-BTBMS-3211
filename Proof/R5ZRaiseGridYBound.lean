import R5ZRaiseGridYGap
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5Z.Thin (Prediction prediction)
variable {s t a b c : Expr} {d : ℕ} {v w x u y z : Word} {ys xs ds : Blocks}

theorem seven_return (p : Twin t) (q : (code t).Ins (code s) 3 d) :
    (code s).Return 2 (2+(d+1)) := by
  intro g i l
  have k : (code t) g i 2 ↔ (code t) g i 3 := by
    have a {j : ℕ} (v : (code t) g i j) : g ≤ second := by
      rcases early p.input l v with rfl|rfl;exact gap.le;exact le_rfl
    exact ⟨fun y => (branch p.peak l (a y)).mpr y,fun y => (branch p.peak l (a y)).mp y⟩
  unfold col
  rw [show 2+(d+1)=3+d by omega,q.same (by decide : 2 < 3),k]
  exact (q.slide.late (by exact bound p.peak : 3 < (code t).n) le_rfl (by omega)).symm

theorem first_test (h : Input s) (p : Twin t) (q : (code t).Ins (code s) 3 d)
    (f : Projection a t) (sec : ∀ ⦃j⦄, 2 < j → j < len s → (code s) second 1 j → (code s) second 2 j) :
    (∃ j, (code s).Over 2 (d+1) j) ↔ s.val < a.val := by
  have l := q.width;have m := bound p.peak
  obtain ⟨b,g⟩ := prediction (code_order _) (Nat.succ_pos d) (by omega) (seven_return p q)
  obtain ⟨c,r,k,y⟩ := gap_prediction g q
  have t' := gap_twin p h y k sec
  have i := (y.same t').trans ((k.restrict (by decide)).trans (f.same p).symm)
  have n := f.1;have n' := y.1;rw [code_n,code_n] at l
  rw [g.fails]
  rw [code_n] at m
  have w := g.width;rw [code_n,code_n] at w
  have pre : b.val.take (3+d) = s.val.take (3+d) := congrArg Subtype.val
    (show Dynamics.take b (3+d) = Dynamics.take s (3+d) from code_injective (by
      rw [code_take,code_take];exact (g.pre.restrict (by omega)).cuts (by rw [code_n];omega) (by rw [code_n];omega)))
  have e : c.val.take 3 = t.val.take 3 := t'.input.first.trans p.input.first.symm
  have cmp : b.val < s.val ↔ c.val < t.val := by
    conv => lhs;lhs;rw [←List.take_append_drop (3+d) b.val,pre,ins_digits r]
    conv => lhs;rhs;rw [←List.take_append_drop (3+d) s.val,ins_digits q]
    conv => rhs;lhs;rw [←List.take_append_drop 3 c.val,e]
    conv => rhs;rhs;rw [←List.take_append_drop 3 t.val]
    rw [R5Z.Thin.lex_left,R5Z.Thin.lex_left]
  rw [cmp]
  refine ⟨fun g => ?_,dup_lt (y.dup t') (f.dup p) (i.restrict (by decide)) (k.restrict (by decide)) n'.symm n.symm⟩
  rcases lt_trichotomy s.val a.val with z|z|z
  · exact z
  · have := congrArg List.length z;unfold len at *;omega
  exact (g.asymm (dup_lt (f.dup p) (y.dup t') (i.symm.restrict (by decide)) (k.symm.restrict (by decide)) n.symm n'.symm z)).elim

theorem stage_high (q : Stage w u v ys xs) : Above 6 u := by
  rw [q.eq];exact above_append.mpr ⟨fun _ m => (by decide : 6 < 7).trans (q.high.1 _ m),high_tail q.seven⟩

theorem stage_input (q : Stage w u v ys xs) (e : s.val = R5ZRaisedY.base u) : Input s ∧
    ∀ ⦃j⦄, 2 < j → j < len s → (code s) second 1 j → (code s) second 2 j := by
  obtain ⟨a,h,_⟩ := q.head.2
  obtain ⟨_,p⟩ := trace_stage q h
  have g : Above 4 u := fun _ m => (by decide : 4 < 6).trans (stage_high q _ m)
  have b := input_raw (d:=4::u) e ⟨_,rfl,g⟩
  exact ⟨b,fun ⦃_⦄ k l => Trace.second (pre:=[4]) b p List.mem_cons_self g
    (by intro i _ y z;change i < 3 at z;omega) e k l⟩

theorem to_cut (q : Stage w u v ys xs) (e : s.val = R5ZRaisedY.base u)
    (g : u = z ++ x ++ y) (a : Seven x) :
    ∃ b : Expr, b.val = R5ZRaisedY.base (z ++ x) ∧ Same (code b) (code s) (len b) ∧
    len b ≤ len s ∧ ∃ t : Expr, (code t).Ins (code b) 3 z.length ∧ t.val = R5ZRaisedY.base x := by
  let b := Dynamics.take s (R5ZRaisedY.base (z ++ x)).length
  have f : s.val = R5ZRaisedY.base (z ++ x) ++ y := by simp [e,g,R5ZRaisedY.base]
  have h : b.val = R5ZRaisedY.base (z ++ x) := by
    change s.val.take _ = _;rw [f,List.take_left]
  have k := stage_high q;rw [g,above_append,above_append] at k
  obtain ⟨_,rfl,_⟩ := a
  exact ⟨b,h,by rw [len,h];unfold b;rw [code_take];exact take_same _ _,
    by rw [len,len,h,f,List.length_append];omega,cut_gap h k.1.1⟩

theorem on_block (q : Stage w u v ys xs) (e : s.val = R5ZRaisedY.base u)
    (m : x ∈ xs) (g : u = z ++ x ++ y) :
    ∃ b t a : Expr, b.val = R5ZRaisedY.base (z ++ x) ∧ Same (code b) (code s) (len b) ∧
    len b ≤ len s ∧ (code t).Ins (code b) 3 z.length ∧ t.val = R5ZRaisedY.base x ∧
    Twin t ∧ Projection a t ∧ (∃ d, a.val = fullHead d ∧ Double d ∧ Copies x d) ∧
    ((∃ j, (code b).Over 2 (z.length+1) j) ↔ b.val < a.val) := by
  obtain ⟨b,f,h,l,t,i,r⟩ := to_cut q e g (q.seven _ m)
  obtain ⟨t',r',p⟩ := twin_block q m
  obtain rfl := Subtype.ext (r'.trans r.symm)
  obtain ⟨a,j⟩ := p.project
  have k := stage_high q;rw [g,above_append] at k
  have bi := input_raw (d:=4::(z ++ x)) f ⟨_,rfl,fun _ g => (by decide : 4 < 6).trans (k.1 _ g)⟩
  refine ⟨b,_,a,f,h,l,i,r,p,j,?_,first_test bi p i j ?_⟩
  · obtain ⟨_,rfl,c⟩ := q.seven _ m
    obtain ⟨d,y,z⟩ := j.double p r c
    exact ⟨d,y,z,(raw_pair (q.seven _ m) r p j y z).1⟩
  intro n g k y
  exact (h k).mpr ((stage_input q e).2 g (k.trans_le l) ((h k).mp y))

theorem charged_pair (q : Stage w u v ys xs) (i : Internal (4 :: u)) (m : x ∈ xs) :
    ∃ d, Pair x d ∧ d < 4 :: u := by
  obtain ⟨_,s,e,k⟩ := i
  obtain ⟨l,r,g⟩ := List.append_of_mem m
  have h := q.eq;rw [g,List.flatten_append,List.flatten_cons,←List.append_assoc,←List.append_assoc] at h
  obtain ⟨b,t,a,f,n,sz,j,_,p,z,⟨d,eq,db,c⟩,test⟩ := on_block q e m h
  have ok : Failure.Local (code b) 2 := by
    intro i d x g y
    have w := y.bound_end;rw [code_n] at w
    exact k g (y.change (n.symm.restrict w))
  have safe := ins_local j (code_order _) (fun ⦃_ _ _⦄ l => ok (by omega))
  refine ⟨d,⟨c,db,a,eq,z.locality p safe⟩,?_⟩
  have lt : a.val < b.val := by
    have ne : a.val ≠ b.val := by
      intro r;have := congrArg List.length r
      have s := j.width;rw [code_n,code_n] at s
      have y := z.1;unfold len at *;omega
    exact (le_of_not_gt fun g => by obtain ⟨_,y⟩ := test.mpr g;exact ok le_rfl y).lt_of_ne ne
  have y := lt_of_lt_of_le lt (le_of_not_gt (word_prefix n sz).le)
  rw [eq,e] at y;exact List.lex_cons_iff.mp (List.lex_cons_iff.mp y)

theorem charged_frame (q : Stage w u v ys xs) (i : Internal (4 :: u)) :
    ∃ ds, Frame u v xs ds := by
  obtain ⟨ds,p⟩ := local_pairs q.seven (fun x m => by
    obtain ⟨d,h,_⟩ := charged_pair q i m
    exact ⟨d,(pair_iff (q.seven _ m)).mp h⟩)
  refine ⟨ds,q.frame p ?_⟩
  cases p with
  | nil => trivial
  | @cons x d _ _ a _ =>
    obtain ⟨f,b,h⟩ := charged_pair q i List.mem_cons_self
    obtain rfl := Option.some.inj ((grid_spec a.1 a.2).1.symm.trans (grid_spec b.1 b.2).1)
    exact fun _ => h.le
end R5ZRaiseGridY
