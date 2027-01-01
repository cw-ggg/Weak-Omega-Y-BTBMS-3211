import R5ZRaiseImageYRestore
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseImageY
open R5Z R5Z.Letter R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Outer.Y (State initial hidden advance delta)
open R5Z.Letter.SupportY (owner)
variable {u v d x pre r : Word} {ds bs xs : Blocks} {m n i j : ℕ}

theorem seek_tail (a : Above m u) (k : 7 ≤ m) (pre : Word) (g : Gap ⟨pre.reverse,m⟩)
    (b : Attached ⟨pre.reverse,m⟩) :
    seek ⟨pre.reverse,m⟩ (u ++ v) = u ++ seek ⟨(pre ++ u).reverse,m⟩ v ∧
    Gap ⟨(pre ++ u).reverse,m⟩ ∧ Attached ⟨(pre ++ u).reverse,m⟩ := by
  induction u generalizing pre with
  | nil => simpa using And.intro g b
  | cons i u ih =>
    have l := a _ List.mem_cons_self
    have h : hidden ⟨pre.reverse,m⟩ i := ⟨by change 0 < m;omega,l⟩
    have y : delta ⟨pre.reverse,m⟩ i ≠ 2 := by simp [delta,h]
    have e : advance ⟨pre.reverse,m⟩ i = ⟨(pre ++ [i]).reverse,m⟩ := by simp [advance,h]
    have z := g.next y;have w := b.next i;rw [e] at z w
    rw [List.cons_append,seek_cons,if_neg (by omega),if_neg y,e]
    simpa using ih (fun _ m => a _ (.tail _ m)) _ z w

theorem seek_prefix (g : Gap ⟨pre.reverse,j⟩) (b : Attached ⟨pre.reverse,j⟩)
    (h : ∀ i ∈ u.head?, ¬ hidden ⟨pre.reverse,j⟩ i) (f : 4 ∈ pre) (k : 6 ∉ pre) :
    values (sweep false n pre (seek ⟨pre.reverse,j⟩ u)) <+: values (sweep false n pre u) := by
  induction n generalizing pre j u with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    cases u with
    | nil => exact ⟨_,rfl⟩
    | cons x u =>
      rw [seek_cons];split
      · exact List.nil_prefix
      next l =>
        split
        · next y =>
            have q : (⟨pre.reverse,j⟩ : State).weak ≠ x := by
              intro e
              have a := g _ (by omega : 7 < x) y
              unfold Attached at b;rw [e,a] at b
              unfold delta at y;split at y <;> omega
            have z := gap_up g (by omega) y q
            have d : ¬ hidden ⟨pre.reverse,j⟩ (x+1) := by
              intro w;rw [delta,if_pos w] at z;contradiction
            rw [sweep_cons]
            cases o : owner pre (x+1) with
            | none => exact List.nil_prefix
            | some m =>
              rw [delta,if_neg d] at z
              change x+1 - Outer.Y.owner (x+1) pre.reverse = 3 at z
              rw [owner_eq o] at z
              simp only [if_neg (show ¬x+1 ≤ limit false m by change ¬ x+1 ≤ m+1;omega),values_keep]
              cases n <;> exact List.nil_prefix
        next y =>
          have w := g.next y;have t := b.next x
          rw [sweep_cons,sweep_cons]
          cases o : owner pre x with
          | none => exact List.nil_prefix
          | some m =>
            have d : delta ⟨pre.reverse,j⟩ x = x-m := by
              rw [delta,if_neg (h _ rfl)];exact congrArg (x - ·) (owner_eq o)
            have lo : m < x := of_decide_eq_true (List.find?_eq_some_iff_append.mp o).1
            by_cases a : x ≤ limit false m
            · have bx : x = m+1 := by change x ≤ m+1 at a;omega
              have e : advance ⟨pre.reverse,j⟩ x = ⟨(pre ++ [x]).reverse,m⟩ := by
                rw [advance,if_neg (h _ rfl),d,bx];simp
              rw [e] at w t
              let v := u.takeWhile (· > m)
              let r := u.dropWhile (· > m)
              have z : v ++ r = u := List.takeWhile_append_dropWhile
              have hi : Above m v := above_take _ _
              have st : R5ZZoneYRun.Stop m r := stop_drop _ _
              have m₀ : 7 ≤ m := by omega
              obtain ⟨eq,p,q⟩ := seek_tail (v:=r) hi m₀ _ w t
              let c : State := ⟨((pre ++ [x]) ++ v).reverse,m⟩
              have st' : R5ZZoneYRun.Stop m (seek c r) := by
                cases h₀ : r with
                | nil => simp [R5ZZoneYRun.Stop,seek]
                | cons i a =>
                  rw [h₀] at st
                  have b₀ := st _ rfl
                  rw [seek_cons];split
                  · simp [R5ZZoneYRun.Stop]
                  next l =>
                    split
                    · next z =>
                        have z' : i ≠ m := by
                          intro k;subst i
                          have h₁ := p m (by omega) z
                          unfold Attached at q
                          change m = 0 ∨ Outer.Y.owner (m+1) c.rev = m at q
                          have e₀ : Outer.Y.owner (m+1) c.rev = m := q.resolve_left (by omega)
                          have mm : Outer.Y.owner m c.rev = m := h₁.symm.trans e₀
                          unfold delta at z;rw [mm] at z;split at z <;> omega
                        simp [R5ZZoneYRun.Stop];omega
                    simpa [R5ZZoneYRun.Stop] using b₀
              have rec' := ih (u:=r) p q (fun _ h t => (st _ h).not_gt t.2)
                (List.mem_append_left _ (List.mem_append_left _ f)) (by
                  simp [k,show 6 ≠ x by omega,show 6 ∉ v from fun y => (hi _ y).not_ge (by omega)])
              simp only [if_pos a,layer,e,←z,eq]
              rw [(cut hi st').1,(cut hi st').2,(cut hi st).1,(cut hi st).2]
              obtain ⟨l₀,r₀⟩ := rec'
              exact ⟨l₀,congrArg (List.cons _) (by simpa [c,values] using r₀)⟩
            have e : advance ⟨pre.reverse,j⟩ x = ⟨(pre ++ [x]).reverse,0⟩ := by
              change ¬ x ≤ m+1 at a
              rw [advance,if_neg (h _ rfl),d,if_neg (by omega)];simp
            rw [e] at w t
            simp only [if_neg a,values_keep,e]
            exact ih w t (by simp [Outer.Y.hidden]) (List.mem_append_left _ f) (by simp [k,show 6 ≠ x by omega])

theorem seek_names (a : Internal (4 :: u)) : names (4 :: seek initial u) <+: names (4 :: u) := by
  have f := seek_prefix (pre:=[1,2,4]) (j:=0) (u:=u) (n:=u.length) gap_start (.inl rfl)
    (by simp [Outer.Y.hidden]) (by decide) (by decide)
  have n : (seek initial u).length ≤ u.length := by
    rcases seek_parts initial u with ⟨r,y,_⟩|⟨v,m,r,e,k,_⟩
    · have := congrArg List.length y;rw [List.length_append] at this;omega
    rw [k,e,List.length_append,List.length_append,List.length_singleton,List.length_cons];omega
  obtain ⟨g,h,k,e⟩ := actual (seek_internal a) false
  have t := (List.cons.inj e).2
  change values (sweep false u.length [1,2,4] (seek initial u)) <+: _ at f
  rw [t,k.scan (by rw [←t];exact n : (render g).length ≤ u.length)] at f
  rw [names,h,names,at_four];exact f

theorem cap_values (h : R5ZRaisedY.High initial v) (i : Internal (4 :: v)) :
    names (cap v) = names (4 :: v) := by
  have f := seek_names ((cap_iff h).mpr i)
  rw [(hat_data h (by decide)).2.2] at f
  have k := cap_names h.1 (r:=[]) (by simp [R5ZZoneYRun.Stop]);rw [List.append_nil] at k
  exact le_antisymm (le_of_not_gt k.le) (le_of_not_gt f.le)

theorem sweep_blocks (a : LettersOK ds) (hi : Above 6 u) (l : (ds.map raiseY).flatten.length ≤ n) :
    values (sweep false n (R5ZRaisedY.base u) (ds.map raiseY).flatten) = ds.flatMap names := by
  induction ds generalizing u n with
  | nil => cases n <;> rfl
  | cons d ds ih =>
    have f := a _ List.mem_cons_self
    have h : LettersOK ds := fun _ m => a _ (.tail _ m)
    obtain ⟨k,_,s,t,e,y,p,z⟩ := raw f.1
    obtain ⟨v,w,b⟩ := k
    rw [w] at y
    obtain ⟨g,q,m,r⟩ := local_names z p f e y
    rw [List.map_cons,List.flatten_cons,w,List.cons_append,List.length_cons] at l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have sh : R5ZTreeSY.Shadow 7 0 [1,2,4,7] (R5ZRaisedY.base u ++ [7]) := by
      intro x h m e
      have t : 7 = m := by simpa [owner,List.find?_cons,h] using e
      subst m;simp [owner,List.reverse_append,h]
    have own : owner (R5ZRaisedY.base u) 7 = some 4 := (agree_seven (pre:=[1,2,4]) (v:=[]) hi 7 rfl 7 le_rfl).trans rfl
    have st := stop (all_pairs h).1
    obtain ⟨j,x,eq⟩ := R5ZTreeSY.segment q (by rw [m];exact b) sh st
      (n:=n) (by rw [m];rw [List.length_append] at l;omega)
    have next := ih (u:=u ++ 7::v) h (above_append.mpr ⟨hi,List.forall_mem_cons.mpr
      ⟨by decide,fun _ y => (by decide : 6 < 7).trans (b _ y)⟩⟩) x
    simp only [Nat.add_zero,show (render g).map (fun x => x) = render g from List.map_id _] at eq
    rw [m,r] at eq
    rw [List.map_cons,List.flatten_cons,w,List.cons_append,sweep_cons,own,List.flatMap_cons]
    simp only [limit,Bool.false_eq_true,if_false,show ¬7 ≤ 4+1 by decide,values_keep,eq]
    simpa [R5ZRaisedY.base] using congrArg (List.append (names d)) next

theorem total_names (a : LettersOK ds) (hi : Above 7 u) (i : Internal (4 :: u)) :
    names (4 :: (u ++ (ds.map raiseY).flatten)) = names (4 :: u) ++ ds.flatMap names := by
  obtain ⟨g,h,k,e⟩ := actual i false
  obtain rfl := (List.cons.inj e).2
  have sh : R5ZTreeSY.Shadow 7 0 [1,2,4] [1,2,4] := fun _ _ _ q => q
  obtain ⟨j,x,eq⟩ := R5ZTreeSY.segment k hi sh (stop (all_pairs a).1) le_rfl
  simp only [Nat.add_zero,show (render g).map (fun x => x) = render g from List.map_id _] at eq
  rw [names,names,h,at_four,List.length_append]
  exact eq.trans (congrArg (List.append (values g)) (sweep_blocks a (u:=render g)
    (fun _ m => (by decide : 6 < 7).trans (hi _ m)) x))

theorem restored_names (a : LettersOK bs) (k : Sorted bs) (e : raisedRestore bs = R5ZRaisedY.base u) :
    x ∈ names (4 :: u) ↔ ∃ d ∈ bs, x ∈ names d := by
  obtain ⟨t,v,ds,f,h,q,r,y,s⟩ := restored a k
  obtain rfl := List.append_cancel_left (as:=anchor) (f.symm.trans e)
  have i : Internal (4 :: v) := internal_prefix (t:=(ds.map raiseY).flatten)
    (by rw [List.cons_append,←q.eq];exact h.1) (high_double q.high.1)
  rw [q.eq,total_names (fun _ m => a _ (s m)) q.high.1 i,List.mem_append,List.mem_flatMap]
  constructor
  · rintro (l|⟨d,w,b⟩)
    · rcases y with rfl|⟨w,b,rfl⟩
      · exact (List.not_mem_nil l).elim
      exact ⟨_,b,(seek_names (a _ b)).subset l⟩
    exact ⟨d,s w,b⟩
  rintro ⟨d,m,b⟩
  rw [←r] at m
  rcases R5ZRaisedY.member m with m|⟨_,rfl⟩
  · exact .inr ⟨_,m,b⟩
  rw [cap_values q.high i] at b;exact .inl b

open R5Z.Cantor R5Z.Cantor.Codec

theorem support (a : LettersOK bs) (k : Sorted bs) (e : raisedRestore bs = R5ZRaisedY.base u) :
    supportLeaves (4 :: u) = R5ZRenameY.directory bs := by
  have i := ((read_iff a k).mpr e).1.1
  apply (word_ready.valid (native_names i)).order.eq_of_mem_iff (R5ZRenameY.directory_valid a).order
  intro x
  rw [R5ZRenameY.directory,member_directory,member_directory]
  simp only [restored_names a k e,List.mem_flatMap]
end R5ZRaiseImageY
