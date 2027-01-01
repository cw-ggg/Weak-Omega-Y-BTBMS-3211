import R5ZTreeBTSupply
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

variable {x y : Cut} {stk : Stack} {f : Forward}

theorem move_seg (p b : ℕ) (cs : List Column) :
    segment (raised b p) (moved b cs) = moved b (segment p cs) := by
  have k : stays (raised b p) ∘ movedCol b = stays p := by
    funext a;cases a with
    | nil => rfl
    | cons e t =>
      change decide (raised b p ≤ raised b e.1) = decide (p ≤ e.1)
      simp [(raised_mono b).le_iff_le]
  rw [segment,segment,moved,List.takeWhile_map,k]

theorem lift_loc (h : Admission x y d) (z : Context d stk (pair p::cs)) (ne : cs ≠ []) :
    ∃ o q, Locs y o q (peel (stk.length+1) p (pair p::segment p cs)) := by
  obtain ⟨b,o,t,n,e⟩ := pair_site h z ne
  let q := raised b p
  let ts := (moved b cs).dropWhile (stays q)
  let bs := pair q::segment q (moved b cs)
  have eq : (localSuffix y.val.val o).cols = bs ++ ts := by
    have m := (Tree.mem_colAddrs_iff _ _).mpr (by rw [t];rfl)
    rw [R5ZBTAdmit.suffix_split m,Tree.cols,R5Z.Phys.raw,t,Option.getD_some]
    change pair q :: (after y.val.val o).cols = _
    rw [e];unfold bs ts;rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
  have hi : ∀ a ∈ bs, stays q a = true := List.forall_mem_cons.mpr
    ⟨decide_eq_true le_rfl,fun _ m => in_segment m⟩
  obtain ⟨k,w⟩ := strip (exit_drop _ _) hi eq (fun _ _ u => by rw [← (List.cons.inj u).1];rfl)
  generalize peel (o.num 0) q bs = a at k w
  have a1 : bs = moved b (pair p::segment p cs) := by unfold bs q;rw [move_seg];rfl
  have l : p < stk.length+1 := by
    have g : q < o.num 0 := parent_lt (std_inL y.val.property).1 (k:=0) (by rw [parents,t];rfl)
    unfold q raised shiftVal at g;split at g <;> omega
  rw [n,shift_put (Nat.succ_pos _) b p,a1] at k
  have a2 := moved_inj b k
  rw [← a2,peel_put l w.blocks];exact ⟨_,_,w⟩

theorem origin (z : Context d stk cs) (l : f.length = stk.length+1)
    (m : w ∈ (read true f n cs).2) :
    ∃ v a ds p, Context d v (a::ds) ∧ trigger true a = some p ∧
      w = peel (v.length+1) p (a::segment p ds) := by
  induction cs using (measure mass).wf.induction generalizing f stk n with
  | h cs ih =>
    cases cs with
    | nil => rw [read_nil] at m;contradiction
    | cons c cs =>
      rw [read_cons] at m
      cases e : trigger true c with
      | none =>
        rw [e] at m
        rcases List.mem_append.mp m with u|u
        · obtain ⟨⟨p,F⟩,a,r⟩ := row_in (s:=f) (n:=n) (c:=c) u
          obtain ⟨es,ds,v⟩ := List.append_of_mem a
          exact ih _ (inner_lt a cs) (z.inner v) (by simp [l]) r
        exact ih _ (rest_lt c cs) (Context.tail (ds:=[c]) z) (by simp [l]) u
      | some p =>
        rw [e] at m
        rcases List.mem_cons.mp m with rfl|u
        · exact ⟨_,_,_,_,z,e,by rw [l];rfl⟩
        have eq : (c :: segment p cs) ++ cs.dropWhile (stays p) = c :: cs := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← eq] at z
        have q : mass (cs.dropWhile (stays p)) < mass (c::cs) := by
          have := rest_lt c cs;have := segment_mass p cs;omega
        exact ih _ q z.tail (by simp only [skip,List.length_append,List.length_map,List.length_replicate];omega) u

theorem tiny (u : Supplied d) : Supplied (.node [doubleRoot]) := by
  obtain ⟨cs,h⟩ := u.1.start
  exact prefix_supplied (cs:=cs) u ⟨rfl,by simp [Tree.cols]⟩ h

theorem supplied_packets (u : Supplied d) (m : w ∈ (R5ZZoneBTRun.lifted d).2) :
    Desc w.kids ∧ (∀ e ∈ w.kids, Supplied e) ∧ Native w.val := by
  obtain ⟨a,k⟩ := native_tails u w.val (List.mem_map_of_mem m)
  refine ⟨?_,?_,a,k.symm⟩ <;> clear a k
  all_goals
    obtain ⟨db,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
    obtain ⟨cs,t⟩ := db.start
    have z := whole_context d
    change w ∈ (read true [none,some 0] 1 d.cols.tail).2 at m
    rw [t] at z m
    obtain ⟨v,c,ds,p,g,r,rfl⟩ := origin (Context.tail (ds:=[doubleRoot]) z) rfl m
    rcases trigger_iff.mp r with rfl|⟨_,rfl⟩
    · rw [peel_cons,if_neg (show bare p ≠ pair p by simp [bare,pair,lowRoot])];simp [Desc]
    by_cases ne : ds = []
    · subst ds
      simp [show segment p [] = [] by rfl,peel_cons,peel_nil,Desc,unkid] <;> exact tiny u
    obtain ⟨_,_,b⟩ := lift_loc h g ne
  · exact b.2.2.1
  intro e m
  obtain ⟨_,t,_⟩ := b.2.2.2.1 _ m;exact t.supply h.2.1.1

theorem extracted (u : Supplied d) (m : w ∈ (R5ZZoneBTRun.lifted d).2) :
    Desc w.kids ∧ (∀ e ∈ w.kids, Data e) ∧ Native w.val := by
  obtain ⟨l,s,v⟩ := supplied_packets u m;exact ⟨l,fun _ h => data (s _ h),v⟩

theorem prepared (u : Supplied d) (m : w ∈ (R5ZZoneBTRun.lifted d).2) : Ready w := by
  obtain ⟨l,h,b⟩ := extracted u m;exact ready l b h

def packets (d : Forest) := (R5ZZoneBTRun.lifted d).2.map packet
def budget (w : Layer) := (w.kids.map width).sum+1
def depth (d : Forest) := ((R5ZZoneBTRun.lifted d).2.map budget).sum

theorem depth_spec (u : Supplied d) (m : w ∈ (R5ZZoneBTRun.lifted d).2) :
    Named.height (packet w) ≤ depth d := by
  have l : Named.height (packet w) ≤ budget w := height_packet (es:=w.kids)
    (fun e k => by have z := ((extracted u m).2.1 _ k).block;exact ⟨z,height_tree z⟩) w.val
  obtain ⟨ls,rs,h⟩ := List.append_of_mem m
  rw [depth,h,List.map_append,List.map_cons,List.sum_append,List.sum_cons];omega

theorem admissible_packets (u : Supplied d) : Named.Admissible B (depth d) (packets d) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t m;obtain ⟨w,k,rfl⟩ := List.mem_map.mp m;exact depth_spec u k
  · intro v m;obtain ⟨t,j,l⟩ := List.mem_flatMap.mp m
    obtain ⟨w,k,rfl⟩ := List.mem_map.mp j;exact (prepared u k).native _ l
  intro t m;obtain ⟨w,k,rfl⟩ := List.mem_map.mp m;exact (prepared u k).ordered

theorem back_packets (u : Supplied d) : (packets d).map (back (depth d)) = (R5ZZoneBTRun.lifted d).2 := by
  rw [packets,List.map_map];apply Eq.trans _ (List.map_id _);apply List.map_congr_left
  intro w m;rw [Function.comp_apply,back_eq (depth_spec u m),(prepared u m).back,id_eq]
end R5ZTreeBT
