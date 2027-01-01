import R5ZSupportYTest
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {bs cs : Blocks}

theorem clip_prefix (n : ℕ) (d w : Word) : clip d n w <+: w := by
  induction n generalizing w with
  | zero => exact List.nil_prefix
  | succ n ih =>
    cases w with
    | nil => rw [clip_succ];exact List.nil_prefix
    | cons i w =>
      simp only [clip_succ,clipStep];split
      · exact List.nil_prefix
      obtain ⟨v,e⟩ := ih (w.dropWhile (· > i))
      exact ⟨v,by rw [List.append_assoc,e,List.cons_append,List.takeWhile_append_dropWhile]⟩

def HighTail (w : Word) := ∃ v, w = 1 :: 2 :: v ∧ ∀ i ∈ v, 4 ≤ i

theorem best_tail (h : HighTail w) : HighTail (best d w) := by
  suffices v : ∀ l : List (ℕ × Word), ∀ w, HighTail w → HighTail ((l.map material).foldl max w) from
    v _ _ h
  intro l;induction l with
  | nil => exact fun _ h => h
  | cons z l ih =>
    intro w k
    apply ih
    rcases le_total w (material z) with a|a
    · rw [max_eq_right a];exact ⟨_,rfl,fun _ h => of_decide_eq_true (while_mem h)⟩
    rwa [max_eq_left a]

theorem high_base (h : BaseStrong r) : HighTail r.val := by
  obtain ⟨w,e⟩ := h.thin.start
  refine ⟨w,e,?_⟩
  rcases h with h|h
  · rw [h] at e;simp at e;rw [e];simp
  exact fun _ k => R5Z.Thin.Head.high (.inr h) _ (by rw [e];exact k)

theorem materialized (h : HighTail w) (d : Word) : ∃ u : Expr, u.val = finish d w ∧ BaseStrong u ∧ u.val <+: w := by
  obtain ⟨v,rfl,p⟩ := h
  have z := clip_prefix (1::2::v).length d v
  obtain ⟨u,e,g⟩ := R5Z.Thin.head_of_high (fun i a => p i (z.subset a))
  refine ⟨u,e,g,?_⟩
  obtain ⟨a,k⟩ := z
  exact ⟨a,by rw [e,List.cons_append,List.cons_append,k]⟩

theorem Witness.run (h : Witness s t d) :
    ∃ u : Expr, RunSupport d u ∧ BaseStrong u ∧ Bound d s u.val := by
  obtain ⟨r,k,b⟩ := h.minimum
  obtain ⟨_,a,z⟩ := k.1
  have q := (best_bound h (v:=r.val) ⟨b,by change len r ≤ _;have := k.1.1;have := h.width;omega⟩).2
  obtain ⟨u,e,g,l⟩ := materialized (best_tail (d:=d) (high_base z.1.source)) d
  exact ⟨u,⟨_,anchor_min h.input h.raw k,e⟩,g,(pre_le l).trans q.1,l.length_le.trans q.2⟩

theorem member_run (b : Admissible bs) (m : d ∈ bs) :
    ∃! u : Expr, RunSupport d u ∧ BaseStrong u ∧ len u ≤ d.length+1 := by
  obtain ⟨a,p,s,j,h,k⟩ := b
  obtain ⟨_,_,w,_⟩ := any_witness h k (join_letters h a p j) m
  obtain ⟨_,r,y,_,z⟩ := w.run
  exact ⟨_,⟨r,y,z⟩,fun _ g => g.1.unique r⟩

def Ready (d : Word) (s : Expr) := s.val = [1,2] ∨ (AllHigh s ∧ ∃ e, DirectCap s e ∧ ¬Earlier d e)

theorem Ready.parts (u : Strong s) (l : Ready d t) (p : Pieces bs)
    (z : s.val = t.val ++ bs.flatten) : headWord s = t ∧ chunks s = bs := by
  have f : ∃ v, t.val = 1 :: 2 :: v ∧ ∀ i ∈ v, 4 < i := by
    rcases l with e|⟨h,_⟩
    · exact ⟨[],e,by simp⟩
    obtain ⟨v,e⟩ := h.start
    refine ⟨v,e,fun i y => ?_⟩
    have m : i ∈ t.val.drop 2 := by rw [e];exact y
    obtain ⟨_,_,rfl⟩ := List.mem_drop_iff_getElem.mp m
    exact h.strict (by omega) _
  obtain ⟨v,y,b⟩ := f
  have k : cut4 (s.val.drop 2) = (v,bs) := by
    rw [z,y];exact cut4_append b (cut4_flatten p)
  refine ⟨Subtype.ext ?_,by unfold chunks;rw [k]⟩
  rw [(decompose u).1,k,y]

def Check (bs : Blocks) := Pieces bs ∧ Sorted bs ∧ ∃ d rest a s, bs = d :: rest ∧
  RunSupport d a ∧ Ready d a ∧ JoinY bs s ∧ Strong s ∧ Relative s

theorem checked : Check bs ↔ Admissible bs := by
  refine ⟨?_,?_⟩
  · rintro ⟨p,k,d,r,a,s,rfl,h,y,j,u,q⟩
    refine ⟨p,k,_,letters_join u q ?_,u,q⟩
    obtain ⟨_,v,g⟩ := j
    obtain rfl := v.unique h
    unfold Letters
    rcases g with ⟨⟨w,b⟩,e⟩|⟨w,e⟩
    · obtain ⟨t,l⟩ := y.parts u p.tail e
      rw [t,l,if_neg w]
      refine ⟨d,(direct_cap (y.resolve_left w).1).mp b,?_⟩
      cases r with
      | nil => rfl
      | cons => rw [addCap,if_neg ((List.pairwise_cons.mp k).1 _ List.mem_cons_self)]
    obtain ⟨t,l⟩ := y.parts u p e
    rw [t,l];split
    · rfl
    next b =>
      obtain ⟨c,j,z,r⟩ := y.resolve_left b
      have g : Earlier j d := by
        by_contra m
        obtain rfl := Std.Trichotomous.trichotomous _ _ m r
        exact w ⟨b,z⟩
      exact ⟨_,(direct_cap c).mp z,by rw [addCap,if_pos g]⟩
  intro p
  obtain ⟨f,k,s,j,h,q⟩ := p
  obtain ⟨d,r,a,rfl,e,z⟩ := j
  have p : Admissible (d :: r) := ⟨f,k,s,⟨_,_,_,rfl,e,z⟩,h,q⟩
  refine ⟨f,k,_,_,_,_,rfl,(actual_level p).mpr e,?_,(join_actual p).mpr ⟨_,_,_,rfl,e,z⟩,h,q⟩
  rcases e.1 with y|⟨b,_,i,g,u⟩
  · exact .inl y
  exact .inr ⟨b,_,(direct_cap b).mpr g,u⟩
end R5Z.Letter.SupportY
