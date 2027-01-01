import R5ZZoneBTRunVisible

/-! 从接入而来的升层递归安全性。 -/
set_option maxHeartbeats 2200000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (headP nextA generated_ok)
open R4Validity (col)
variable {p n b k : ℕ} {s : Forward} {d : Forest} {c : Column} {cs ds : List Column}
    {A : ℕ → Prop} {x y : Cut} {v : Stack}

theorem promoted_run (h : Admission x y d) (u : Scope b A k (s.length+b) cs)
    (r : PVisible b s A cs) (z : Context d v cs) (j : s.length = v.length+1)
    (ok : Proper (.node cs)) (n : ℕ) : Safe true s n cs := by
  induction cs using (measure mass).wf.induction generalizing s v k A n with
  | h cs ih =>
    cases cs with
    | nil => exact .nil _ _
    | cons c cs =>
      obtain ⟨a,t⟩ := split_scope u
      have l (e) (g : e ∈ c) (w : 1 ≤ e.1) : Live s e.1 :=
        r _ _ rfl _ (member a g).1 (member a g).2.1 w
      have o := ok.outer (a:=c) (.head _)
      cases e : trigger true c with
      | some p =>
        have m : (p,Tree.empty) ∈ c := by
          rcases trigger_iff.mp e with rfl|⟨_,rfl⟩ <;> exact .head _
        have y : 1 ≤ p := by
          rcases o with high|⟨q,g,t⟩
          · exact high _ m
          have f : first c = some p := by rcases trigger_iff.mp e with rfl|⟨_,rfl⟩ <;> rfl
          rw [t] at f;exact g.trans_eq (Option.some.inj f)
        refine .gap e (l _ m y) ?_ ?_
        · rw [j];exact (peel_back h z e).1
        obtain ⟨B,f,g⟩ := promoted_skip u r m
        have eq : (c :: segment p cs) ++ cs.dropWhile (stays p) = c :: cs := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← eq] at z ok
        refine ih _ ?_ f g z.tail ?_ (proper_drop ok) _
        · have := rest_lt c cs;have := segment_mass p cs;change mass _ < mass _;omega
        simp only [skip,List.length_append,List.length_replicate,List.length_map];omega
      | none =>
        have len : (s ++ [some n]).length+b = s.length+b+1 := by simp;omega
        have high : High 1 c := by
          rcases o with high|⟨q,_,rfl⟩
          · exact high
          contradiction
        refine .keep e (fun a m => l a m (high a m)) ?_ ?_
        · rintro ⟨p,F⟩ g
          obtain ⟨es,ts,w⟩ := List.append_of_mem g
          have q := (member a g).2.2.2
          have eq : shift 1 b F = .node (moved b F.cols) := by cases F;rw [ker_shift_node];rfl
          rw [eq] at q
          have proper : Proper F := ok.inner (a:=c) (.head _) g
          refine ih F.cols (inner_lt g cs) (by rw [len];exact q) (r.more n _) (z.inner w) ?_ ?_ _
          · simp [j]
          cases F;exact proper
        refine ih cs (rest_lt c cs) (by rw [len];exact t) (r.more n _)
          (Context.tail (ds:=[c]) z) ?_ (proper_drop (ds:=[c]) ok) _
        simp [j]

theorem promo_safe (u : Supplied d) : Safe true [none,some 0] 1 d.cols.tail := by
  obtain ⟨db,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  have ok := proper_tail db h
  obtain ⟨cs,t⟩ := db.start
  let b := x.val.val.cols.length-1
  have w : x.val.val.cols.length = 1+b := by
    have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
    unfold b;omega
  have e : y.val.val.cols = x.val.val.cols ++ moved b (doubleRoot :: cs) := by
    rw [h.2.2,adjoin,Tree.cols,← t];cases d;rw [ker_shift_node];rfl
  obtain ⟨A,a,r⟩ := scope_split (F:=y.val.val) (generated_ok (R5PointAnchor.gen y))
    (bs:=x.val.val.cols) (c:=doubleRoot) (cs:=moved b cs) e
  rw [Nat.zero_add,w,show 1+b+1 = 2+b by omega] at r
  rw [t,List.tail_cons] at ok ⊢
  have z : Context d [] (doubleRoot::cs) := by
    intro i w a
    have eq : d = .node (doubleRoot::cs) := by rw [← t];cases d;rfl
    rw [eq];exact fuel_enough (Nat.lt_succ_self _) a
  refine promoted_run h r ?_ (Context.tail (ds:=[doubleRoot]) z) rfl ok _
  rintro _ _ _ p (g|⟨l,_⟩) _ pos
  · have eq : p = 1 := by simp [seen,raised,shiftVal,pos] at g;omega
    rw [eq];exact ⟨0,rfl⟩
  change seen b p ≤ 1 at l
  simp [seen,raised,shiftVal,pos] at l;omega
end R5ZZoneBTRun
