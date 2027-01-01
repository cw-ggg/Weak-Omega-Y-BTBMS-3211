import R5ZFanPower

/-! 普通单根项按非增次序拼接的充要条件与有序序数和。 -/
set_option maxHeartbeats 1200000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global
open R5ZCheck.Outer (components)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {x y a v : Cut} {xs : List Cut}

abbrev raw (x : Cut) : Forest := x.val.val

theorem raw_injective : Function.Injective raw := fun _ _ h => Subtype.ext (Subtype.ext h)

theorem First.rest (h : First a v x) {b : Cut} (c : Ordinary.Clean b) (l : R b ≤ R v) : R b ≤ R a := by
  by_contra! u
  exact h.top.not_ge ((Ordinary.principal_le u ((Ordinary.clean_iff b).mp c).2).trans (l.trans h.small.le))

theorem decompose (x : Cut) : ∃ xs : List Cut, xs.map raw = components x.val.val ∧
    (∀ a ∈ xs, Ordinary.Clean a) ∧ xs.Pairwise (fun a b => R b ≤ R a) ∧ R x = (xs.map R).sum := by
  induction x using R5WEqualityWindow.orderF.wf.induction with
  | h x ih =>
    rcases (zero_le : 0 ≤ R x).eq_or_lt with e|p
    · refine ⟨[],?_,by simp,.nil,e.symm⟩
      rw [empty.mpr e.symm];rfl
    obtain ⟨a,v,f⟩ := first p
    obtain ⟨xs,k,c,g,r⟩ := ih _ ((R5TriProbe.compare _ _).mp f.small)
    refine ⟨a :: xs,by rw [List.map_cons,k,f.head],
      List.forall_mem_cons.mpr ⟨f.clean,c⟩,List.pairwise_cons.mpr ⟨?_,g⟩,?_⟩
    · intro b m
      have t := List.mem_map_of_mem (f:=raw) m
      rw [k] at t
      obtain ⟨z,e,_,l⟩ := components_valid v _ t
      obtain rfl : z = b := raw_injective e
      exact f.rest (c _ m) l
    rw [List.map_cons,List.sum_cons,← r,f.rank]

theorem bounded_sum (u : 0 < R a) (h : ∀ b ∈ xs, R b ≤ R a) : (xs.map R).sum < R a * ω := by
  have t := (mul_one (R a)).symm.trans_lt ((isNormal_mul_right u).strictMono one_lt_omega0)
  induction xs with
  | nil => exact u.trans t
  | cons b xs ih =>
    rw [List.map_cons,List.sum_cons]
    exact cap_principal _ u ((h b (.head _)).trans_lt t) (ih (fun i m => h i (.tail _ m)))

theorem assemble (c : ∀ a ∈ xs, Ordinary.Clean a) (g : xs.Pairwise (fun a b => R b ≤ R a)) :
    ∃ x : Cut, combine (xs.map raw) = x.val.val ∧ components x.val.val = xs.map raw ∧
      R x = (xs.map R).sum := by
  induction xs with
  | nil =>
    obtain ⟨x,e⟩ := zero_exists
    exact ⟨x,e.symm,by rw [e];rfl,empty.mp e⟩
  | cons a xs ih =>
    obtain ⟨h,k⟩ := List.forall_mem_cons.mp c
    obtain ⟨m,d⟩ := List.pairwise_cons.mp g
    obtain ⟨v,e,i,r⟩ := ih k d
    obtain ⟨x,b,f⟩ := add h (r.trans_lt (bounded_sum (Ordinary.positive h) m))
    refine ⟨x,?_,?_,?_⟩
    · rw [List.map_cons,combine,List.foldr_cons,← combine,e,b]
    · rw [b,components_plus h,i,List.map_cons]
    rw [f,r,List.map_cons,List.sum_cons]

theorem components_empty (x : Cut) : components x.val.val = [] ↔ R x = 0 := by
  rw [← empty]
  exact ⟨fun h => by rw [← combine_components x,h];rfl,fun h => by rw [h];rfl⟩

theorem First.strict (h : First a v x) (e : components v.val.val ≠ []) : R a < R x := by
  rw [h.rank]
  exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr (mt (components_empty _).mpr e))

theorem log_component {f : Forest} (m : f ∈ components x.val.val) : ∃ a t : Cut,
    a.val.val = f ∧ Ordinary.Clean a ∧ logB f = t.val.val ∧ R t = log ω (R a) ∧
    ω ^ R t = R a ∧ R t ≤ R a ∧ R a ≤ R x := by
  obtain ⟨a,rfl,c,l⟩ := components_valid x _ m
  obtain ⟨t,k,e⟩ := log_rank c
  obtain ⟨u,q⟩ := (Ordinary.clean_iff a).mp c
  exact ⟨a,t,rfl,c,k,e,by rw [e,Power.logarithm u q],e.trans_le (log_le_self _ _),l⟩

theorem log_decompose (x : Cut) : ∃ ts : List Cut,
    ts.map raw = (components x.val.val).map logB ∧ ts.Pairwise (fun a b => R b ≤ R a) ∧
    R x = (ts.map (fun t => ω ^ R t)).sum ∧ ∀ t ∈ ts, R t ≤ R x := by
  obtain ⟨xs,k,c,g,r⟩ := decompose x
  have step (zs : List Cut) (a : ∀ b ∈ zs, Ordinary.Clean b)
      (d : zs.Pairwise (fun a b => R b ≤ R a)) : ∃ ts : List Cut,
      ts.map raw = (zs.map raw).map logB ∧ ts.Pairwise (fun a b => R b ≤ R a) ∧
      ts.map (fun t => ω ^ R t) = zs.map R := by
    induction zs with
    | nil => exact ⟨[],rfl,.nil,rfl⟩
    | cons b zs ih =>
      obtain ⟨h,j⟩ := List.forall_mem_cons.mp a
      obtain ⟨m,v⟩ := List.pairwise_cons.mp d
      obtain ⟨w,e,f⟩ := log_spec h
      obtain ⟨ts,l,t,q⟩ := ih j v
      refine ⟨w :: ts,by rw [List.map_cons,l,List.map_cons,List.map_cons];exact congrArg (· :: _) e.symm,
        List.pairwise_cons.mpr ⟨?_,t⟩,by rw [List.map_cons,q,f,List.map_cons]⟩
      intro u p
      have bnd : ω ^ R u ∈ zs.map R := q ▸ List.mem_map_of_mem (f:=fun t => ω ^ R t) p
      obtain ⟨i,y,z⟩ := List.mem_map.mp bnd
      exact (isNormal_opow one_lt_omega0).strictMono.le_iff_le.mp (z.symm.trans_le ((m _ y).trans_eq f.symm))
  obtain ⟨ts,l,t,q⟩ := step xs c g
  rw [k] at l
  refine ⟨ts,l,t,by rw [q,r],?_⟩
  intro u p
  have v : raw u ∈ (components x.val.val).map logB := by rw [← l];exact List.mem_map_of_mem p
  obtain ⟨f,m,e⟩ := List.mem_map.mp v
  obtain ⟨_,z,_,_,h,_,_,b,w⟩ := log_component m
  obtain rfl : z = u := raw_injective (h.symm.trans e)
  exact b.trans w
end R5ZFan
