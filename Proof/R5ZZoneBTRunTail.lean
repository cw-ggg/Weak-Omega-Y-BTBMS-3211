import R5ZZoneBTRunLift

/-! 升层各普通尾投影到原普通区名，允许空尾。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5Z.Cantor (Codec B)
variable {d v : Forest} {s : Forward} {w : Layer} {n : ℕ} {c : Column} {cs : List Column}
    {x y : Cut} {t : Stack}

theorem row_in (m : w ∈ (row true s n c).2) :
    ∃ e ∈ c, w ∈ (read true (s ++ [some n]) (n+1) e.2.cols).2 := by
  induction c with
  | nil => contradiction
  | cons e c ih =>
    rcases List.mem_append.mp (show w ∈ (read true (s ++ [some n]) (n+1) e.2.cols).2 ++
      (row true s n c).2 from m) with u|u
    · exact ⟨e,.head _,u⟩
    obtain ⟨a,g,v⟩ := ih u
    exact ⟨_,.tail _ g,v⟩

theorem tail_origin (h : Admission x y d) (z : Context d t cs) (l : s.length = t.length+1)
    (m : w ∈ (read true s n cs).2) : w.val = .empty ∨ w.val ∈ scan s.length cs := by
  induction cs using (measure mass).wf.induction generalizing s t n with
  | h cs ih =>
    cases cs with
    | nil => rw [read_nil] at m;contradiction
    | cons c cs =>
      rw [read_cons] at m
      cases e : trigger true c with
      | none =>
        have k : port c = none := by
          cases g : port c with
          | none => rfl
          | some p => rw [port_iff.mp g] at e;contradiction
        rw [unfold_scan,R5ZBTZone.step,k]
        rw [e] at m
        rcases List.mem_append.mp m with u|u
        · obtain ⟨⟨p,F⟩,a,r⟩ := row_in (s:=s) (n:=n) (c:=c) u
          obtain ⟨es,ds,v⟩ := List.append_of_mem a
          have f := ih _ (inner_lt a cs) (z.inner v) (by simp [l]) r
          rw [List.length_append,List.length_singleton] at f
          exact f.imp_right fun k => List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,a,k⟩)
        have f := ih _ (rest_lt c cs) (Context.tail (ds:=[c]) z) (by simp [l]) u
        rw [List.length_append,List.length_singleton] at f
        exact f.imp_right fun k => List.mem_append_right _ k
      | some p =>
        rw [e] at m
        rcases List.mem_cons.mp m with rfl|u
        · rw [l];exact (peel_back h z e).2
        have eq : (c :: segment p cs) ++ cs.dropWhile (stays p) = c :: cs := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← eq] at z
        have q : mass (cs.dropWhile (stays p)) < mass (c::cs) := by
          have := rest_lt c cs;have := segment_mass p cs;omega
        have f := ih _ q z.tail (by simp only [skip,List.length_append,List.length_map,List.length_replicate];omega) u
        rw [skip,List.length_append,List.length_replicate] at f
        rw [← eq]
        refine f.imp_right (scan_past ?_ (exit_drop p _))
        rw [List.forall_mem_cons]
        refine ⟨?_,fun _ v => in_segment v⟩
        rcases trigger_iff.mp e with rfl|⟨_,rfl⟩ <;> exact decide_eq_true le_rfl

def tails (d : Forest) := (lifted d).2.map Layer.val

theorem tails_subset (u : Supplied d) (m : v ∈ tails d) : v = .empty ∨ v ∈ values d := by
  obtain ⟨db,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨cs,t⟩ := db.start
  have z : Context d [] (doubleRoot::cs) := by
    intro i w a
    have eq : d = .node (doubleRoot::cs) := by rw [← t];cases d;rfl
    rw [eq];exact fuel_enough (Nat.lt_succ_self _) a
  obtain ⟨w,a,rfl⟩ := List.mem_map.mp m
  change w ∈ (read true [none,some 0] 1 d.cols.tail).2 at a
  rw [t,List.tail_cons] at a
  rw [values_eq,names_eq t]
  exact tail_origin h (Context.tail (ds:=[doubleRoot]) z) rfl a

theorem native_tails (u : Supplied d) : Codec.Native B (tails d) := by
  intro v m
  rcases tails_subset u m with rfl|m
  · obtain ⟨x,e⟩ := zero_exists;exact ⟨x,e⟩
  exact native u _ m
end R5ZZoneBTRun
