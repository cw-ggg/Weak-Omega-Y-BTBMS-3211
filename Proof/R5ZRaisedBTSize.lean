import R5ZRaisedBTInverse
/-! 含附高、普通弱区的紧凑长度。 -/
set_option maxHeartbeats 1900000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZTreeBT hiding shorter
open R5Z.Cantor (Named)
variable {d e h : Forest} {w : Layer} {cs ds : List Column} {r p n : ℕ} {s : Forward}

theorem peel_mass (a : e ∈ (peel r p cs).kids) : mu e ≤ mass cs := by
  induction cs using (measure List.length).wf.induction generalizing r with
  | h cs ih =>
    cases cs with
    | nil => rw [peel_nil] at a;contradiction
    | cons c cs =>
      rw [peel_cons] at a;split at a
      case isFalse => contradiction
      next eq =>
        subst c
        have k := segment_mass (p+1) cs
        rw [cons_mass,show mass [pair p] = 2 from rfl]
        rcases List.mem_cons.mp a with rfl|l
        · rw [unkid,← mass,cons_mass,show mass [doubleRoot] = 2 from rfl,mass,mu_cols,mu_map]
          change 2 + mass _ ≤ _;omega
        have t := ih _ (drop_lt _ _ _) l;omega

theorem child_mass (a : e ∈ (layer d).kids) (v : DoubleBlock d) : mu e < mu d := by
  have b := peel_mass a
  obtain ⟨cs,h⟩ := (block_head v).start
  have t := mu_app (head d).cols (low d)
  rw [R5ZTreeBT.split,mu_cols,h] at t
  have p := rest_lt doubleRoot cs
  unfold mass at *;omega

theorem head_mass (d : Forest) : mu (head d) ≤ mu d := by
  have t := mu_app (head d).cols (low d)
  rw [R5ZTreeBT.split,mu_cols,mu_cols] at t;omega

theorem owner (u : ∀ e ∈ w.kids, Supplied e) (m : h ∈ Named.heads (packet w)) :
    ∃ e ∈ w.kids, h ∈ Named.heads (tree e) := by
  obtain ⟨es,v⟩ := w
  change ∀ e ∈ es, _ at u;change ∃ e ∈ es, _
  induction es with
  | nil => exact (List.not_mem_nil m).elim
  | cons e es ih =>
    obtain ⟨p,a⟩ := List.forall_mem_cons.mp u
    rw [packet_cons p.1] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨e,.head _,by rw [tree_eq p.1];exact .head _⟩
    rcases List.mem_append.mp m with m|m
    · exact ⟨e,.head _,by rw [tree_eq p.1];exact .tail _ (List.mem_append_left _ m)⟩
    obtain ⟨j,g,f⟩ := ih m a;exact ⟨j,.tail _ g,f⟩

theorem tree_mass (u : Supplied d) (m : h ∈ Named.heads (tree d)) :
    mu h ≤ mu d ∧ (h = head d ∨ mu h < mu d) := by
  induction d using (measure mu).wf.induction with
  | h d ih =>
    rw [tree_eq u.1] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨head_mass d,.inl rfl⟩
    change h ∈ Named.heads (packet (layer d)) ++ [] at m;rw [List.append_nil] at m
    have kids (e) (k : e ∈ (layer d).kids) := ((children u).2.2 e k).1
    obtain ⟨e,k,a⟩ := owner kids m
    have l := child_mass k u.1
    have t := (ih _ l (kids e k) a).1.trans_lt l
    exact ⟨t.le,.inr t⟩

theorem read_mass (m : w ∈ (read true s n cs).2) (k : e ∈ w.kids) : mu e ≤ mass cs := by
  induction cs using (measure mass).wf.induction generalizing s n with
  | h cs ih =>
    cases cs with
    | nil => rw [read_nil] at m;contradiction
    | cons c cs =>
      rw [read_cons] at m
      cases g : trigger true c with
      | none =>
        rw [g] at m
        rcases List.mem_append.mp m with u|u
        · obtain ⟨a,l,r⟩ := row_in (s:=s) (n:=n) (c:=c) u
          exact (ih _ (inner_lt l cs) r).trans (inner_lt l cs).le
        exact (ih _ (rest_lt c cs) u).trans (rest_lt c cs).le
      | some p =>
        rw [g] at m
        have l := segment_mass p cs;have t := rest_lt c cs
        rcases List.mem_cons.mp m with rfl|u
        · change e ∈ (peel s.length p (c::segment p cs)).kids at k
          apply (peel_mass k).trans
          rw [cons_mass,cons_mass c cs];omega
        have lt : mass (cs.dropWhile (stays p)) < mass (c::cs) := by omega
        exact (ih _ lt u).trans lt.le

theorem high_mass (u : Supplied d) (m : h ∈ (book d).high) : mu h + 2 ≤ mu d := by
  have g := (Named.covers R5Z.Cantor.Codec.forest_ready (input_packets u)).high h
  obtain ⟨t,k,q⟩ := List.mem_flatMap.mp (g.mp m)
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp k
  have kids := (supplied_packets u l).2.1
  obtain ⟨e,a,b⟩ := owner kids q
  change w ∈ (read true [none,some 0] 1 d.cols.tail).2 at l
  have x := (tree_mass (kids _ a) b).1.trans (read_mass l a)
  obtain ⟨cs,f⟩ := u.1.start
  rw [f,List.tail_cons] at x
  rw [← mu_cols d,f,← mass,cons_mass,show mass [doubleRoot] = 2 from rfl];omega
end R5ZRaisedBT
