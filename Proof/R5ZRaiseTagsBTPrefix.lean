import R5ZRaiseTagsBTInside
set_option maxHeartbeats 2400000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZBTMaterial hiding pair
open R5ZBTFirst (labels Last LC LL labels_cons labels_app labels_ne LC_eq LL_app LL_cons LC_cons
  gword_append prefix_col prefix_slot)
open R5WReselectReview (Cut)
variable {n p r : ℕ} {d F G : Forest} {cs ds bs ts : List Column} {c a : Column}
  {x y : Cut} {s : Stack}

theorem Clipped.notBare (h : Clipped (.node (a::cs)) (.node (c::ds)))
    (g : R5ZBTMaterial.Good c) (v : port c = none) : port a = none := by
  by_cases ne : cs ≠ []
  · obtain ⟨_,_,_,j⟩ := h.column;rw [j ne,v]
  push Not at ne;subst cs
  rcases h.2 with eq|⟨m,_⟩
  · rw [(List.cons.inj (Tree.node.inj eq)).1,v]
  cases k : port a with
  | none => rfl
  | some p =>
    obtain rfl := port_iff.mp k
    obtain ⟨_,l,e,_⟩ := h.column
    obtain ⟨_,_,_,r,_⟩ := prefix_slot (a:=[]) (t:=[]) (p:=p) (F:=.empty) l e.symm
    rw [r,List.nil_append] at g
    have pos : 1 ≤ p := first g
    have zero : 0 = p := WithBot.coe_injective (List.mem_singleton.mp m)
    omega

theorem scan_clip (h : Admission x y d) (a : Context d s ds) (g : Proper (.node ds))
    (k : Clipped (.node cs) (.node ds)) : scan (s.length+1) cs ⊆ scan (s.length+1) ds := by
  induction ds using (measure mass).wf.induction generalizing s cs with
  | h ds ih =>
    rcases k.2 with e|m
    · rw [Tree.node.inj e];exact List.Subset.refl _
    cases ds with
    | nil => exact (List.not_mem_nil ((k.1.map R5Z.BT.parent).subset m.1)).elim
    | cons c ds =>
      have gc := g.outer (a:=c) (.head _)
      cases v : port c with
      | none =>
        cases cs with
        | nil => exact List.nil_subset _
        | cons b cs =>
          rw [unfold_scan,R5ZBTZone.step,k.notBare gc v,unfold_scan _ (c::ds),R5ZBTZone.step,v]
          intro x u
          rcases List.mem_append.mp u with u|u
          · obtain ⟨⟨p,F⟩,i,j⟩ := List.mem_flatMap.mp u
            obtain ⟨G,z,r⟩ := k.inner gc i
            obtain ⟨es,ts,w⟩ := List.append_of_mem z
            have q := ih G.cols (inner_lt z ds) (cs:=F.cols) (a.inner w)
              (by rw [R5ZPaste.node_cols];exact g.inner (a:=c) (.head _) z)
              (by rw [R5ZPaste.node_cols,R5ZPaste.node_cols];exact r)
            rw [List.length_append,List.length_singleton] at q
            exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,z,q j⟩)
          have ne : cs ≠ [] := by rintro rfl;contradiction
          obtain ⟨_,_,_,eq⟩ := k.column
          rw [eq ne] at k
          have q := ih ds (rest_lt _ _) (Context.tail (ds:=[c]) a) (proper_drop (ds:=[c]) g)
            (Clipped.cancel (bs:=[c]) k ne)
          rw [List.length_append,List.length_map,List.length_singleton] at q
          exact List.mem_append_right _ (q u)
      | some p =>
        obtain rfl := port_iff.mp v
        have pos : 0 < p := first gc
        have fresh : (↑(0 : ℕ) : WithBot ℕ) ∉ labels (.node (bare p :: segment p ds)) := by
          by_cases ne : ds ≠ []
          · have t := a 1 _ (visit_iff.mpr ⟨[],_,_,rfl,.inr ⟨ne,rfl⟩⟩)
            simp only [Mark.extend,List.map_nil,List.append_nil] at t
            rw [← (bare_past h t).2];exact no_zero_paint pos (Nat.succ_pos _) _
          push Not at ne;subst ds;exact fun j => pos.ne (WithBot.coe_injective (List.mem_singleton.mp j))
        have cut : (bare p :: segment p ds) ++ ds.dropWhile (stays p) = bare p :: ds := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← cut] at a g k ⊢
        obtain ⟨ts,rfl⟩ := k.whole fresh
        have ne : ts ≠ [] := by rintro rfl;rw [List.append_nil] at m;exact fresh m.1
        have r := k.cancel ne
        have ex : Exit p ts := by
          intro i t
          cases ts with
          | nil => contradiction
          | cons a ts =>
            cases b : ds.dropWhile (stays p) with
            | nil =>
              rw [b] at r
              have z := (r.2.resolve_left (by simp)).1
              exact (List.not_mem_nil ((r.1.map R5Z.BT.parent).subset z)).elim
            | cons c cs =>
              rw [b] at r
              obtain ⟨k,l,e,_⟩ := r.column
              have j : Exit p (c::cs) := by rw [← b];exact exit_drop _ _
              rw [e] at t
              cases c with
              | nil => contradiction
              | cons v cs => cases v;exact j i t
        have hi : ∀ q, bare q ∈ bare p :: segment p ds → p ≤ q := by
          intro q m
          rcases List.mem_cons.mp m with e|e
          · exact (congrArg Prod.fst (List.cons.inj e).1).symm.le
          exact of_decide_eq_true (in_segment e)
        rw [R5ZTreeSB.scan_append hi ex,R5ZTreeSB.scan_append hi (exit_drop _ _)]
        have lt : mass (ds.dropWhile (stays p)) < mass (bare p::ds) := by
          have := rest_lt (bare p) ds;have := segment_mass p ds;omega
        have q := ih _ lt a.tail (proper_drop g) r
        rw [List.length_append,List.length_map,show s.length+(bare p::segment p ds).length+1 =
          s.length+1+(bare p::segment p ds).length by omega] at q
        intro x m
        exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun i => q i))
end R5ZRaiseTagsBT
