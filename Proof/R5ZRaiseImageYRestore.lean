import R5ZRaiseImageYGraft
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageY
open R5Z R5Z.Letter R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Outer.Y (initial)
variable {u v d : Word} {ds bs xs : Blocks}

theorem bottom : Upper [] := by
  have h : Double [4] := ⟨_,rfl,by simp⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr h
  refine ⟨⟨h,s,e,?_⟩,by simp [Above],trivial⟩
  intro i d j k y
  have w := y.bound_end;rw [OmegaY.Normalization.Scale.code_n,OmegaY.Normalization.Scale.len,e] at w
  change j+d < 3 at w;have := y.start;omega

theorem sought (a : Internal (4 :: u)) : Upper (seek initial u) := by
  have h := (seek_spec gap_start (.inl rfl) u).1
  exact ⟨seek_internal a,fun _ m => (by decide : 6 < 7).trans (h.1 _ m),h.2⟩

theorem all_pairs (a : LettersOK ds) : Sevens (ds.map raiseY) ∧ Pairs (ds.map raiseY) ds := by
  induction ds with
  | nil => exact ⟨by simp [Sevens],.nil⟩
  | cons d ds ih =>
    obtain ⟨h,t⟩ := ih (fun _ m => a _ (.tail _ m))
    obtain ⟨i,s,r⟩ := rise (a d List.mem_cons_self)
    exact ⟨List.forall_mem_cons.mpr ⟨s,h⟩,.cons ((pair_iff s).mpr ⟨r,i⟩) t⟩

theorem split_restore (a : LettersOK bs) (k : Sorted bs) :
    ∃ v ds, R5ZRaisedY.High initial v ∧ Upper v ∧ LettersOK ds ∧ Sorted ds ∧ FirstBound v ds ∧
      raisedRestore bs = R5ZRaisedY.base (v ++ (ds.map raiseY).flatten) ∧
      (v = [] ∨ ∃ u, 4 :: u ∈ bs ∧ v = seek initial u) ∧ ds ⊆ bs := by
  cases bs with
  | nil => exact ⟨[],[],⟨by simp [Above],trivial⟩,bottom,a,k,by simp [FirstBound],rfl,.inl rfl,List.Subset.refl _⟩
  | cons d ds =>
    obtain ⟨u,rfl,_⟩ := (a d List.mem_cons_self).1
    have q := a _ List.mem_cons_self
    have h := (seek_spec gap_start (.inl rfl) u).1
    have j := List.pairwise_cons.mp k
    let v := seek initial u
    rw [raisedRestore,demand,List.tail_cons]
    by_cases e : hat (R5ZRaisedY.base v) = 4 :: u
    · rw [if_pos e]
      refine ⟨v,ds,h,sought q,fun _ m => a _ (.tail _ m),j.2,?_,by rw [R5ZRaisedY.base,R5ZRaisedY.base,List.append_assoc],
        .inr ⟨_,List.mem_cons_self,rfl⟩,fun _ m => .tail _ m⟩
      intro x m
      have le : x ≤ 4 :: u := le_of_not_gt (j.1 x (List.mem_of_mem_head? m))
      rw [hat_base] at e;split at e
      · contradiction
      have z : 4 :: u ≤ 4 :: v := e ▸ (show 4 :: Outer.Y.hat initial v ≤ 4 :: v from
        (Outer.Y.cons_le.mpr (.inr ⟨rfl,(hat_data h (by decide)).2.1⟩)))
      exact le.trans (z.trans (le_of_not_gt (List.prefix_append (4::v) (raiseY x)).le))
    rw [if_neg e]
    refine ⟨v,_,h,sought q,a,k,?_,by rw [R5ZRaisedY.base,R5ZRaisedY.base,List.append_assoc],
      .inr ⟨_,List.mem_cons_self,rfl⟩,List.Subset.refl _⟩
    intro x m;obtain rfl := Option.some.inj (show some (4 :: u) = some x from m)
    exact (initial_bound q).le

theorem restored (a : LettersOK bs) (k : Sorted bs) :
    ∃ u v ds, raisedRestore bs = R5ZRaisedY.base u ∧ Upper u ∧
      Frame u v (ds.map raiseY) ds ∧ topped v ds = bs ∧
      (v = [] ∨ ∃ w, 4 :: w ∈ bs ∧ v = seek initial w) ∧ ds ⊆ bs := by
  obtain ⟨v,ds,h,y,p,q,b,e,f,z⟩ := split_restore a k
  obtain ⟨s,r⟩ := all_pairs p
  have c := cut_add h.1 (cut_flat s)
  have g := restore k a;rw [e,letters c r] at g
  refine ⟨_,v,ds,e,assemble y h.1 p q b,⟨c,h,s,rfl,r,?_⟩,Option.some.inj g,f,z⟩
  cases ds with
  | nil => trivial
  | cons d ds =>
    intro _
    rw [List.map_cons,List.flatten_cons,←List.append_assoc,←List.cons_append]
    exact (b _ rfl).trans (le_of_not_gt (List.prefix_append _ _).le)

open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics R5Z.Letter.SupportY

theorem extract (h : Upper u) {x y z : Word} (g : u = z ++ x ++ y) (a : Seven x) :
    ∃ d, Pair x d ∧ d < 4 :: u := by
  obtain ⟨_,s,e,k⟩ := h.1
  have good := good_of_scan (input_raw e h.1.1) e h.2.1 h.2.2
  let b := Dynamics.take s (R5ZRaisedY.base (z ++ x)).length
  have f : s.val = R5ZRaisedY.base (z ++ x) ++ y := by rw [e,g];rfl
  have eq : b.val = R5ZRaisedY.base (z ++ x) := by change s.val.take _ = _;rw [f,List.take_left]
  have n : Same (code b) (code s) (len b) := by rw [len,eq];unfold b;rw [code_take];exact take_same _ _
  have sz : len b ≤ len s := by rw [len,len,eq,f,List.length_append];omega
  have high := h.2.1;rw [g,above_append,above_append] at high
  obtain ⟨w,rfl,c⟩ := a
  obtain ⟨t,j,y₀⟩ := cut_gap eq high.1.1
  have bt := input_raw (d:=4 :: 7 :: w) y₀ ⟨_,rfl,fun _ m => (by decide : 4 < 6).trans (high.1.2 _ m)⟩
  have bi := input_raw (d:=4 :: (z ++ 7 :: w)) eq ⟨_,rfl,fun _ m =>
    (by decide : 4 < 6).trans (above_append.mpr high.1 _ m)⟩
  have gb : Good b := fun ⦃_⦄ l r a => (n r).mpr (good l (r.trans_le sz) ((n r).mp a))
  have p := twin bt y₀ (by
    intro i l r a
    rw [←code_n] at r
    exact (j.slide.late r l (by decide : 2 < 3)).mp (gb (by omega) (by rw [←code_n,j.width];omega)
      ((j.slide.late r l (by decide : 1 < 3)).mpr a)))
  obtain ⟨a,z₀⟩ := p.project
  obtain ⟨d,ed,db⟩ := z₀.double p y₀ c
  have cp := (raw_pair ⟨_,rfl,c⟩ y₀ p z₀ ed db).1
  have test := first_test bi p j z₀ gb
  have ok : Failure.Local (code b) 2 := by
    intro i d x g y
    have w := y.bound_end;rw [code_n] at w
    exact k g (y.change (n.symm.restrict w))
  have safe := ins_local j (code_order _) (fun ⦃_ _ _⦄ l => ok (by omega))
  refine ⟨d,⟨cp,db,a,ed,z₀.locality p safe⟩,?_⟩
  have l : a.val < b.val := by
    have ne : a.val ≠ b.val := by
      intro r;have := congrArg List.length r
      have s := j.width;rw [code_n,code_n] at s
      have y := z₀.1;unfold len at *;omega
    exact (le_of_not_gt fun g => by obtain ⟨_,y⟩ := test.mpr g;exact ok le_rfl y).lt_of_ne ne
  have y := lt_of_lt_of_le l (le_of_not_gt (word_prefix n sz).le)
  rw [ed,e] at y;exact List.lex_cons_iff.mp (List.lex_cons_iff.mp y)

theorem frame (z : Upper u) : ∃ v xs ds, Frame u v xs ds ∧ Sorted xs := by
  obtain ⟨⟨v,xs⟩,e⟩ : ∃ p, cut7 u = p := ⟨_,rfl⟩
  obtain ⟨hi,se,eq,_⟩ := cut_spec z.2.1 e
  have hv := prefix_high hi (eq ▸ z.2.2 : Scan initial (v ++ xs.flatten))
  have mem (x) (m : x ∈ xs) : ∃ d, Pair x d ∧ d < 4 :: u := by
    obtain ⟨l,r,k⟩ := List.append_of_mem m
    apply extract z (z:=v ++ l.flatten) (y:=r.flatten) _ (se _ m)
    rw [eq,k,List.flatten_append,List.flatten_cons,List.append_assoc,List.append_assoc]
  obtain ⟨ds,p⟩ := local_pairs se (fun x m => by
    obtain ⟨d,h,_⟩ := mem _ m
    exact ⟨d,(pair_iff (se _ m)).mp h⟩)
  refine ⟨_,_,_,⟨e,hv,se,eq,p,?_⟩,?_⟩
  · cases p with
    | nil => trivial
    | @cons x d _ _ a _ =>
      obtain ⟨f,b,h⟩ := mem x List.mem_cons_self
      obtain rfl := Option.some.inj ((grid_spec a.1 a.2).1.symm.trans (grid_spec b.1 b.2).1)
      exact fun _ => h.le
  obtain ⟨_,s,y,l⟩ := z.1
  apply sorted_suffixes se
  intro a x b g
  have h := R5ZRaiseGridY.high_tail se;rw [g,above_append] at h
  exact suffix_lt l (z:=R5ZRaisedY.base (v ++ a)) (w:=7::x) (l:=7::b)
    (by rw [y,eq,g];simp [R5ZRaisedY.base,anchor]) (by simp [R5ZRaisedY.base,anchor]) rfl rfl
    (fun _ m => h.2 _ (by simpa using List.mem_append_left (7 :: b) m))

theorem read_iff (a : LettersOK bs) (k : Sorted bs) :
    (Upper u ∧ raisedLetters (R5ZRaisedY.base u) = some bs) ↔ raisedRestore bs = R5ZRaisedY.base u := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨_,_,_,f,_⟩ := frame z
    rw [Option.some.inj (h.symm.trans f.exec.1),f.exec.2]
  intro e
  obtain ⟨t,_,_,f,y,_⟩ := restored a k
  obtain rfl := List.append_cancel_left (as:=anchor) (f.symm.trans e)
  exact ⟨y,e ▸ restore k a⟩
end R5ZRaiseImageY
