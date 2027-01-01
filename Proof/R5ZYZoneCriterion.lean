import R5ZYZoneDomain
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem start_necessary (p : Admissible (w :: bs)) (a : RunSupport w s) : Start w s := by
  rcases ((actual_level p).mp a).1 with h|⟨u,q,c,y,f⟩
  · exact .inl h
  exact .inr ⟨c,le_of_not_gt f,u,q,y⟩

theorem single_iff (k : Internal w) (a : RunSupport w s) : Admissible [w] ↔ Start w s :=
  ⟨fun p => start_necessary p a,single_of_start (domain.mpr k) a⟩

theorem criterion : Admissible (w :: bs) ↔
    (∀ c ∈ w :: bs, Internal c) ∧ Sorted (w :: bs) ∧
    (∃ s, RunSupport w s ∧ Start w s) ∧ Strict (w :: bs) := by
  constructor
  · intro p;obtain ⟨_,a,_⟩ := actual_total p
    exact ⟨fun _ m => member_internal p m,p.2.1,⟨_,a,start_necessary p a⟩,strict_of_admissible p⟩
  rintro ⟨h,k,⟨_,a,b⟩,m⟩
  exact (image (fun _ y => domain.mpr (h _ y))).mpr
    ⟨k,checked.mpr ((single_iff (h _ List.mem_cons_self) a).mpr b),m⟩

theorem criterion_of_anchor (a : AnchorCheck w) : Admissible (w :: bs) ↔
    (∀ c ∈ w :: bs, Internal c) ∧ Sorted (w :: bs) ∧ Strict (w :: bs) := by
  refine ⟨fun p => ⟨fun _ m => member_internal p m,p.2.1,strict_of_admissible p⟩,?_⟩
  rintro ⟨h,k,m⟩;exact sufficient (fun _ y => domain.mpr (h _ y)) a k m

theorem anchor_necessary (p : Admissible (w :: bs)) : AnchorCheck w := by
  intro s a y
  obtain ⟨u,h,_⟩ := actual_total p
  obtain ⟨d₀,k,_⟩ := permitted_data ⟨_,p,List.mem_cons_self⟩ a
  obtain ⟨t,f,e⟩ := h
  obtain rfl := a.unique f
  rw [best_split k,max_eq_left y.le] at e
  have z := k.resolve_left (fun r => y.not_ge (r.le.trans ((material_max ⟨_,p,List.mem_cons_self⟩).2 (.inl rfl))))
  obtain ⟨j,l⟩ := keep_parts d₀ z e
  have b : Relative u ∧ chunks u = [] := by
    rcases start_necessary p ⟨_,a,by rw [best_split k,max_eq_left y.le];exact e⟩ with r|⟨c,v,g,o,f⟩
    · refine ⟨?_,by rw [chunks,r];rfl⟩
      intro r₀ d i y f
      have m := f.bound_end;rw [code_n,len,r] at m
      have := f.width;have := f.start;simp at m;omega
    have q : Ready w u := .inr ⟨g,_,(direct_cap g).mpr f,v.not_gt⟩
    exact ⟨o,(q.parts g.toStrong (bs:=[]) (by simp [Pieces]) (by simp)).2⟩
  refine ⟨j ▸ head_relative b.1,?_⟩
  intro c cs r
  by_contra! k
  rw [b.2,r] at l;simp [keep,k] at l

theorem first_cut (p : Internal w) (a : AnchorY w s) (y : best w [1,2] < s.val) :
    Admissible [w] ↔ AnchorCheck w := by
  refine ⟨anchor_necessary,?_⟩
  intro g
  obtain ⟨d₀,h,t,b,k⟩ := permitted_data (domain.mpr p) a
  have u := h.resolve_left (fun r => y.not_ge (r.le.trans ((material_max (domain.mpr p)).2 (.inl rfl))))
  have f : keep w (chunks s) = [] := by
    cases r : chunks s with
    | nil => rfl
    | cons => simp [keep,((g a y).2 _ _ r).not_ge]
  obtain ⟨v,r,_⟩ := materialized (high_base h) w
  have eq : v = headWord s := Subtype.ext (by rw [(clipped d₀ u r).1,f];simp)
  have z : RunSupport w (headWord s) := ⟨s,a,by rw [←eq,best_split h,max_eq_left y.le];exact r⟩
  apply (single_iff p z).mpr
  rcases (decompose u).2.2.2 with m|m
  · exact .inl m
  obtain ⟨c,q,_⟩ := cap_total m
  exact .inr ⟨_,cap_le_min k b d₀ (List.take_prefix _ _) m q,m,(g a y).1,q⟩

end R5ZYZone
