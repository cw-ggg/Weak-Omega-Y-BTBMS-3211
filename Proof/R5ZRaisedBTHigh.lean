import R5ZRaisedBTOrigin
set_option maxHeartbeats 1900000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5ZPaste (node_cols)
open R5ZTreeBT
open R5WReselectReview (Cut)
open R5Z.Cantor (Named)
variable {d e h : Forest} {w : Layer} {x y : Cut}

theorem admission_body (g : Admission x y d) (b : DoubleBlock d) :
    R5Z.Phys.body y.val.val (R5ZFan.outer x.val.val.cols.length) = rem x.val.val.cols.length d := by
  let r := x.val.val.cols.length
  have t : 0 < r := R5ZBTAdmit.positive g.1

  obtain ⟨cs,a⟩ := b.start
  have eq : follow y.val.val (R5ZFan.outer r) = (rem r d).cols := by
    change y.val.val.cols.drop (r+1) = _
    rw [g.2.2,adjoin,Tree.cols,← node_cols d,a,ker_shift_node,Tree.cols,List.map_cons,← List.drop_drop,
      List.drop_left,List.drop_succ_cons,List.drop_zero,rem,Tree.cols,List.tail_cons,ker_shift_node];rfl
  have a := high_shift (p:=r-1) (r:=r) (by omega) b
  rw [Nat.sub_add_cancel t] at a
  change R5Z.Phys.body y.val.val (R5ZFan.outer r) = rem r d
  rw [R5Z.Phys.body,eq,outer_num,rem,complete a,node_cols]

theorem kid_lt (u : Supplied d) (m : w ∈ (lifted d).2) (k : e ∈ w.kids) : e < d := by
  have ne : d.cols.tail ≠ [] := by
    change w ∈ (read true [none,some 0] 1 d.cols.tail).2 at m
    intro y;rw [y,read_nil] at m;contradiction
  obtain ⟨db,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨cs,t⟩ := db.start
  have z := whole_context d
  change w ∈ (read true [none,some 0] 1 d.cols.tail).2 at m
  rw [t] at z m
  obtain ⟨v,c,ds,p,a,g,r,rfl⟩ := origin_pos (by decide) (Context.tail (ds:=[doubleRoot]) z) rfl m
  rcases trigger_iff.mp r with rfl|⟨_,rfl⟩
  · rw [peel_cons,if_neg (show bare p ≠ pair p by simp [bare,pair,lowRoot])] at k;contradiction
  by_cases s : ds = []
  · subst ds
    simp [show segment p [] = [] by rfl,peel_cons,peel_nil,unkid] at k
    change e = .node [doubleRoot] at k
    rw [k,tails_lt (tiny u).1 db]
    obtain ⟨b,bs,f⟩ := List.exists_cons_of_ne_nil ne
    rw [f];exact List.Lex.nil
  obtain ⟨o,q,f,b⟩ := lift_at h g s a
  obtain ⟨j,es,l⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem k)
  have site := b.2.2.2.2 _ _ l
  have v := climb y.val.property (installed_stripe h db) f site.col
  rw [site.body,admission_body h db] at v
  have sub : e ≤ j := by
    have t := b.2.2.1
    rw [l] at k t
    rcases List.mem_cons.mp k with rfl|k
    · exact le_rfl
    exact (List.pairwise_cons.mp t).1 _ k
  exact sub.trans_lt ((rem_lt (R5ZBTAdmit.positive h.1) (ColAddr.resolve_lt f).le site.block db).mp v)

theorem head_le (e : Forest) : head e ≤ e := by
  conv_rhs => rw [← node_cols e]
  rw [head,board_le];exact le_of_not_gt ((List.takeWhile_prefix _).map tokens).le

theorem high_lt (u : Supplied d) (m : h ∈ (book d).high) : h < d := by
  have g := (Named.covers R5Z.Cantor.Codec.forest_ready (input_packets u)).high h
  obtain ⟨t,k,q⟩ := List.mem_flatMap.mp (g.mp m)
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp k
  obtain ⟨e,a,b⟩ := (prepared u l).bound h q
  exact (b.trans (head_le e)).trans_lt (kid_lt u l a)

end R5ZRaisedBT
