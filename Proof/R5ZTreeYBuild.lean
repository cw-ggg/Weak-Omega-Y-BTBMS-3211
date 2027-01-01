import R5ZTreeYStar
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZTreeY
open R5Z.Letter hiding Stop
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone
variable {d e h k u v w x y : Word} {ds es : Blocks} {s t : Tree} {n : ℕ}
theorem raw_nil (v : Word) : raw [] v = lowOut 4 v := rfl


theorem inner_lt (i : Internal d) (a : HeadShape h) (k : treeHead d ≤ h)
    (p : Pieces (e :: es)) (l : d ≤ e) : d < h ++ raw (e :: es) [] := by
  obtain ⟨g,b,q,y⟩ := R5ZTreeY.decompose i
  rcases k.eq_or_lt with rfl|k
  · apply lt_of_eq_of_lt y
    rw [R5Z.Thin.lex_left]
    have f := (children i).2
    generalize (parts d).2 = v at q ⊢
    cases j : (parts d).1 with
    | nil =>
      obtain ⟨_,z,_⟩ := p.head
      rw [raw_cons,z,List.map_cons,List.cons_append]
      rw [raw_nil]
      rcases (low_out q 4).2.2 with z|⟨_,z⟩
      · rw [z];exact List.Lex.nil
      rw [z];exact List.Lex.rel (by decide)
    | cons c cs =>
      rw [j] at b f
      exact raw_lt b.tail q b.head p.head ((f _ List.mem_cons_self).2.trans_le l)
  exact lt_of_eq_of_lt y (head_lt g.2 a (raw_ok b q).2.1 k)

theorem high_tail (f : Above 6 w) (i : Double d) (v : TailBound (d.map (· + 2)) u) :
    TailBound (d.map (· + 2)) (w ++ u) := by
  induction w with
  | nil => exact v
  | cons x w ih =>
    intro n
    cases n with
    | zero =>
      obtain ⟨_,rfl,_⟩ := i
      exact le_of_lt (List.Lex.rel (f x List.mem_cons_self))
    | succ n => exact ih (fun _ y => f _ (.tail _ y)) n

theorem former (f : Above 6 w) (i : Double d) (p : Pieces ds) (l : ∀ e ∈ ds, d ≤ e) :
    TailBound (d.map (· + 2)) (w ++ ds.flatten.map (· + 2)) := by
  apply high_tail f i
  intro n
  have t := tail_chunks i p l n
  apply le_of_not_gt
  intro y;apply t.not_gt;apply (R5Z.Thin.lex_shift 2 _ _).mp
  rwa [List.map_append,List.map_drop]

theorem above_five (f : Above 6 w) (p : LettersOK ds) : Above 5 (w ++ ds.flatten.map (· + 2)) := by
  refine above_append.mpr ⟨fun _ m => (by decide : 5 < 6).trans (f _ m),?_⟩
  intro x h
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp h
  obtain ⟨d,h,m⟩ := List.mem_flatten.mp a
  obtain ⟨_,rfl,k⟩ := (p _ h).1
  rcases List.mem_cons.mp m with rfl|y
  · decide
  have := k i y;omega

theorem put_kids (a : RealHead h) (p : LettersOK ds) (s : Sorted ds) (cap : ∀ d ∈ ds, treeHead d ≤ h) :
    Internal (h ++ ds.flatten.map (· + 2)) := by
  induction ds using List.reverseRecOn with
  | nil => simpa using a.1
  | append_singleton ds d ih =>
    obtain ⟨p,i⟩ := List.forall_mem_append.mp p
    rw [List.forall_mem_singleton] at i
    obtain ⟨m,n⟩ := List.forall_mem_append.mp cap
    rw [List.forall_mem_singleton] at n
    obtain ⟨b,_,k⟩ := List.pairwise_append.mp s
    have v := ih p b m
    have l : ∀ e ∈ ds, d ≤ e := fun e h => le_of_not_gt (k e h _ List.mem_cons_self)
    have y : d < h ++ raw (ds ++ [d]) [] := by
      cases ds with
      | nil => exact inner_lt i a.2 n (List.forall_mem_singleton.mpr i.1) le_rfl
      | cons e es =>
        refine inner_lt i a.2 n ?_ (l _ List.mem_cons_self)
        exact List.forall_mem_append.mpr ⟨fun _ m => (p _ m).1,List.forall_mem_singleton.mpr i.1⟩
    rw [raw_eq,show lowOut 4 [] = [] from rfl,List.append_nil] at y
    obtain ⟨w,rfl,f⟩ := a.2
    rw [List.flatten_append,List.flatten_singleton,List.map_append,List.cons_append,←List.append_assoc] at y ⊢
    exact graft_child v (above_five f p) i (former f i.1 (fun _ m => (p _ m).1) l) y

theorem put (a : RealHead h) (p : LettersOK ds) (s : Sorted ds) (cap : ∀ d ∈ ds, treeHead d ≤ h)
    (q : Point v) : Internal (h ++ raw ds v) := by
  have i := put_kids a p s cap
  obtain ⟨w,rfl,f⟩ := a.2
  rw [raw_eq,List.cons_append,←List.append_assoc]
  exact graft_low i (above_five f p) q

theorem internal_iff : Internal d ↔
    ∃ h ds v, RealHead h ∧ LettersOK ds ∧ Sorted ds ∧ (∀ e ∈ ds, treeHead e ≤ h) ∧
      Point v ∧ d = h ++ raw ds v := by
  refine ⟨fun i => ?_,?_⟩
  · obtain ⟨b,_,q,e⟩ := R5ZTreeY.decompose i
    obtain ⟨s,g⟩ := children i
    exact ⟨_,_,_,b,fun _ m => (g _ m).1,s,fun _ m => mono_head (g _ m).1 i (g _ m).2.le,q,e⟩
  rintro ⟨_,_,_,a,p,s,c,q,rfl⟩;exact put a p s c q
end R5ZTreeY
