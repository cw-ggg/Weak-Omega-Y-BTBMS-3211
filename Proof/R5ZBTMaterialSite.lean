import R5ZBTMaterialScope

/-! 由扫描的递归分支为名字找出实际付回位置。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {b i j p k : ℕ} {s : Stack} {c : Column} {cs ds : List Column} {A : ℕ → Prop}
  {d v : Forest}

def Context (d : Forest) (s : Stack) (cs : List Column) :=
  ∀ n m, m ∈ visits n (.node cs) → m.extend s ∈ visits (mu d+1) d

theorem Context.tail (h : Context d s (ds ++ cs)) : Context d (s ++ ds.map whole) cs := by
  intro n m a
  have u := h n _ (visit_prepend (F:=.node cs) (bs:=ds) rfl a)
  simpa only [Mark.extend,List.append_assoc] using u

theorem Context.inner (h : Context d s (c::cs)) {es ts : Column} {F : Forest}
    (e : c = es ++ (p,F) :: ts) : Context d (s ++ [active es p]) F.cols := by
  intro n m a
  have w : m ∈ visits n F := by cases F;exact a
  have t := h (n+1) _ (visit_iff.mpr ⟨[],c,cs,rfl,.inl ⟨_,_,_,_,_,e,w,rfl⟩⟩)
  simpa only [Mark.extend,List.map_nil,List.nil_append,List.append_assoc] using t

def PaidSite (d v : Forest) := v = rootBT ∨ ∃ (s : Stack) (p : ℕ) (cs : List Column),
  v = value (s.length+1) p cs ∧ (Mark.mk s (bare p) (.node cs)) ∈ visits (mu d+1) d ∧
    (Mark.mk s (bare p) (.node cs)).pays = true

theorem scan_site (u : Scope b A k (s.length+1+b) cs) (r : StartWalk b s A cs)
    (ne : ∀ c ∈ cs, c ≠ []) (h : Context d s cs) (m : v ∈ scan (s.length+1) cs) : PaidSite d v := by
  induction cs using (measure mass).wf.induction generalizing s k A with
  | h cs ih =>
    rw [unfold_scan] at m
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have ready := r c cs rfl
      obtain ⟨a,t⟩ := split_scope u
      rw [R5ZBTZone.step] at m
      cases e : port c with
      | some p =>
        rw [e] at m
        obtain rfl := port_iff.mp e
        rcases List.mem_cons.mp m with rfl|m
        · by_cases z : cs = []
          · subst cs;left;rw [value,rename,List.map_cons,show stripPort p (bare p) = [] by simp [stripPort,bare]];rfl
          refine .inr ⟨s,p,cs,rfl,?_,?_⟩
          · have l := h 1 _ (visit_iff.mpr ⟨[],bare p,cs,rfl,.inr ⟨z,rfl⟩⟩)
            simpa only [Mark.extend,List.map_nil,List.append_nil] using l
          exact (pays_iff _).mpr ⟨(p,.empty),rfl,ready.walk a (e:=(p,.empty)) (.head _)⟩
        obtain ⟨B,f,g⟩ := next_zone u ready
        have eq : (bare p :: segment p cs) ++ cs.dropWhile (stays p) = bare p :: cs := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← eq] at ne h
        refine ih _ ?_ f g (fun c j => ne _ (List.mem_append_right _ j)) h.tail ?_
        · have l := rest_lt (bare p) cs
          have o := segment_mass p cs
          change mass _ < mass _;omega
        rw [List.length_append,List.length_map,List.length_cons,show s.length + ((segment p cs).length+1) + 1 =
          s.length+1+1+(segment p cs).length by omega];exact m
      | none =>
        rw [e] at m
        rcases List.mem_append.mp m with m|m
        · obtain ⟨⟨p,F⟩,l,y⟩ := List.mem_flatMap.mp m
          obtain ⟨es,ts,g⟩ := List.append_of_mem l
          have z := (member a l).2.2.2
          have eq : shift 1 b F = .node (moved b F.cols) := by cases F;rw [ker_shift_node];rfl
          rw [eq] at z
          have eq' : (s ++ [active es p]).length+1+b = s.length+1+b+1 := by simp;omega
          rw [← eq'] at z
          refine ih F.cols (inner_lt l cs) z (by rw [eq'];exact (ready.active_next a g).start _)
            (all_cols z (by omega)) (h.inner g) ?_
          rw [List.length_append,List.length_singleton];exact y
        have eq' : (s ++ [whole c]).length+1+b = s.length+1+b+1 := by simp;omega
        rw [← eq'] at t
        refine ih cs (rest_lt c cs) t (by rw [eq'];exact (ready.whole_next a (ne c (.head _)) e).start _)
          (List.forall_mem_cons.mp ne).2 (Context.tail (ds:=[c]) h) ?_
        rw [List.length_append,List.length_singleton];exact m

theorem paid (u : Supplied d) (m : v ∈ names d) : PaidSite d v := by
  obtain ⟨db,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨cs,t⟩ := db.start
  have n := db.2
  rw [t,List.tail_cons] at n
  let b := x.val.val.cols.length-1
  have w : x.val.val.cols.length = 1+b := by
    have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
    unfold b;omega
  have e : y.val.val.cols = x.val.val.cols ++ moved b (doubleRoot :: cs) := by
    rw [h.2.2,adjoin,Tree.cols,← t];cases d;rw [ker_shift_node];rfl
  obtain ⟨A,a,r⟩ := scope_split (F:=y.val.val) (generated_ok (R5PointAnchor.gen y))
    (bs:=x.val.val.cols) (c:=doubleRoot) (cs:=moved b cs) e
  rw [Nat.zero_add,w] at a r
  have sc : Scope b A 0 (1+b) (doubleRoot :: cs) := by
    rw [Scope, moved, List.map_cons,R4Validity.enc_node,List.map_cons,ok_cons]
    rw [R4Validity.enc_node] at r;exact ⟨a,r⟩
  have st : StartWalk b [] A (doubleRoot::cs) := by
    rintro c ds g p _ l
    obtain ⟨rfl,_⟩ := List.cons.inj g
    change seen b p ≤ 1 at l
    have z : p = 0 := by simp only [seen,raised,shiftVal] at l;split at l <;> omega
    rw [z];exact .done
  apply scan_site (s:=[]) sc st
  · refine List.forall_mem_cons.mpr ⟨by simp [doubleRoot,lowRoot],?_⟩
    intro c a z;subst c;exact (Bool.false_ne_true (n _ a))
  · intro i w a
    have eq : d = .node (doubleRoot::cs) := by rw [← t];cases d;rfl
    rw [eq];exact fuel_enough (Nat.lt_succ_self _) a
  rw [names_eq t] at m
  rw [unfold_scan];exact m
end R5ZBTMaterial
