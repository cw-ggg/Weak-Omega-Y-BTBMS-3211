import R5ELimitResolve

/-! 全域互译与局部 ε 极限余类的充要条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Layers.ELimit.Global
open Eps
open Beyond
open Higher (Removed form_free plus_free pack_free)
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data tierB)
open R5WReselectReview (Cut)
open R5Global.Power (tag Can Window low)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Forest)
variable (g : Translation) {p : Data} {s t : GeneratedExpr} {K : ℕ}

open R5Global.Exponents
open R5Global.Exponents.Tier (massY size_cap size_put Lower moved)

theorem complete_atom (h : Solves g) (s : GeneratedExpr) (a : Atom s.val.val) :
    ∃ x, Range g (s.val.val,x) := by
  induction s using (measure (fun v : GeneratedExpr => massY v.val.val)).wf.induction with
  | h s ih =>
    by_cases e : s.val.val = [1]
    · rw [e];exact ⟨.node [[]],Range.start (by
        exact (Translation.merge_iff _ _ _ _).mpr (.inl ((Translation.merge_iff _ _ _ _).mpr (.inr rfl))))⟩
    by_cases v : ∃ t, s.val.val = t ++ [2]
    · obtain ⟨t,v⟩ := v
      let y : GeneratedExpr := ⟨_,s.property.take t.length⟩
      have b : y.val.val = t := by change s.val.val.take _ = _;rw [v,List.take_left]
      have u : t ≠ [] := by
        obtain ⟨l,w⟩ := first_one a.1
        intro z;rw [z,List.nil_append,w] at v;simp at v
      have d : massY y.val.val < massY s.val.val := by
        have m := (size_cap (y.val.val,.empty)).1
        change massY (y.val.val ++ [2]) = massY y.val.val+1 at m
        rw [b,← v] at m;rw [b];omega
      have f : Atom y.val.val := by
        rw [v,Atom,List.tail_append_of_ne_nil u] at a
        rw [b];exact ⟨u,fun j => a.2 (List.mem_append_left _ j)⟩
      obtain ⟨x,r⟩ := ih y d f
      rw [v,← b];exact ⟨_,Range.cap r f⟩
    by_cases k : Exponents.Band s.val.val
    · obtain ⟨t,u,c,w,m,n⟩ := Exponents.below k
      have eq (u : GeneratedExpr) : EqualRank u.val.val (R5WEquality.iso u).val.val :=
        ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso u).symm⟩
      obtain ⟨l,z,_⟩ := size_put (p:=(t.val.val,_)) (q:=(u.val.val,_)) (eq _) (eq _) c
      change massY t.val.val < massY (putY t.val.val u.val.val) at l
      change massY u.val.val < massY (putY t.val.val u.val.val) at z
      rw [← w] at l z
      obtain ⟨x,r⟩ := ih t l c.1.1
      obtain ⟨y,q⟩ := ih u z c.2.1.1
      rw [w];exact ⟨_,Range.put r q c⟩
    by_cases u : s.val.val = low (tag s.val.val)
    · rw [u];exact ⟨_,seed g (tag s.val.val)⟩
    by_cases z : Lower s.val.val
    · obtain ⟨t,b,f,m⟩ := Tier.below z
      obtain ⟨x,r⟩ := ih t m b.1
      rw [f];exact ⟨_,Range.move r b⟩
    by_cases j : Band s.val.val
    · obtain ⟨t,b,d⟩ := Jump.split j
      have eq : EqualRank t.val.val (R5WEquality.iso t).val.val :=
        ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso t).symm⟩
      have m := (Jump.size (p:=(t.val.val,_)) eq b).1
      change massY (Jump.addY _ t.val.val) = massY t.val.val+3 at m
      rw [← d] at m
      obtain ⟨x,r⟩ := ih t (show massY t.val.val < massY s.val.val by omega) b.1.1
      rw [d];exact ⟨_,Range.jump r b⟩
    by_cases f : Removed s.val.val
    · exact resolve g f (fun t m => ih t m)
    have d : Higher.Rest s.val.val := ⟨⟨⟨⟨⟨a,e,not_exists.mp v⟩,k,u⟩,z⟩,j⟩,f⟩
    by_cases l : Can s.val.val → LastY s.val.val ∧ ¬ Mark s.val.val
    · obtain ⟨x,r⟩ := h s ⟨⟨(Higher.left _).mp d,fun b => (l b).1⟩,fun b => (l b).2⟩
      exact ⟨x,base g (p:=(s.val.val,x)) r⟩
    exact local_resolve g d l (fun t k => ih t k)

theorem necessary (h : Domain g p) (c : Left p.1) : g.toOrdinary p.1 = some p.2 := by
  obtain ⟨s,x,k,_,_⟩ := (pair g h).2.2
  have r := c.1.1;rw [← k] at r
  have z := (Higher.left s).mpr r;rw [k] at z
  obtain ⟨rest,f⟩ := z
  have lc := c.1.2
  have v := (power_graph g (p:=p)).mp (Closure.only _ h rest.1.1.1)
  cases v with
  | start e =>
    rw [start_eq] at e
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · rcases (Translation.merge_iff _ _ _ _).mp u with q|q
      · exact q
      obtain ⟨a,t,_⟩ := (endY_iff _ _ _ _ _).mp q
      have z : p.1 = a.1 ++ [1] := congrArg Prod.fst t
      exact (Closure.omit_up (s:=a.1) (z ▸ rest.1.1.1)).elim
    obtain ⟨k,d⟩ := (seed_graph _ _).mp u
    have f : p = stamp k := d
    exact (rest.1.1.2.2 (by rw [f,tag_stamp];rfl)).elim
  | @cap a _ _ => exact (rest.1.1.1.2.2 a.1 rfl).elim
  | put a b l => exact (rest.1.1.2.1 (band_put (rank g a) (rank g b) l)).elim
  | move a l => exact (rest.1.2 (Tier.moved (rank g a) l)).elim
  | jump a l => exact (rest.2 (added (rank g a) l)).elim
  | form a => exact (f (form_free a)).elim
  | plus a b d _ _ => exact (f (plus_free a b d)).elim
  | plug a b d _ => exact (f (pack_free a b d)).elim
  | sum a b d _ _ =>
    obtain ⟨_,v,z,_⟩ := lift_up (inner_add a b d)
    exact (R5Series.Figure.Gate.Zero.sum_not_clean a.1 b.1 (lc (by unfold Can;rw [Beyond.up,z];exact v.1)).1.1).elim
  | mul a d _ =>
    obtain ⟨_,v,z,_⟩ := lift_up (times_inner a d)
    have b := lc (by unfold Can;rw [Beyond.up,z];exact v.1)
    have l := (R5Series.Figure.Gate.Zero.lower a.1).1
    exfalso;apply b.1.2
    rw [Beyond.up,times,endAt,List.drop_append_of_le_length l];simp
  | rise a d l _ =>
    obtain ⟨_,v,z,_⟩ := lift_up (higher a d l)
    exact ((lc (by unfold Can;rw [Beyond.up,z];exact v.1)).2 (by simp [Beyond.up,R5Series.Figure.Gate.Fall.four])).elim
  | join a b d _ _ =>
    obtain ⟨_,v,z,_⟩ := lift_up (raised_inner a b d)
    exact ((Eps.raised (cert a d.1) b ((Eps.bound a b d.1).mp d.2)).1
      (lc (by unfold Can;rw [Beyond.up,z];exact v.1)).1).elim

  | peak a d l _ =>
    obtain ⟨_,v,z,_⟩ := lift_up (ELimit.valid a d l)
    exact (c.2 (by unfold Can;rw [Beyond.up,z];exact v.1) (mark a d)).elim

theorem total_iff : Total (run g) ↔ Solves g := by
  constructor
  · intro h s c
    let x := R5WEquality.iso s
    have u : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩
    exact ⟨_,necessary g (p:=(s.val.val,x.val.val)) ((graph g _ _).mp ((h _ _).mpr u)) c⟩
  intro h
  apply (Closure.total_iff _).mpr
  intro s c
  obtain ⟨x,e⟩ := complete_atom g h s c.1
  exact ⟨x,(power_graph g (p:=(s.val.val,x))).mpr e⟩

theorem total : Total (run g) ↔ ∀ s : GeneratedExpr, Left s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  exact total_iff g

theorem totalB : Total (run g) ↔ ∀ x : Cut, Right x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [total_iff]
  constructor
  · intro h x c
    obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    obtain ⟨y,w⟩ := h s ((agree e).mpr c)
    have u := (g.sound w).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
      ⟨_,_,rfl,rfl,e⟩)
    rw [← u.mp rfl];exact ⟨_,(g.inverse _ _).mp w⟩
  intro h s c
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  obtain ⟨w,a⟩ := h _ ((agree e).mp c)
  have r := (g.inverse _ _).mpr a
  have u := (g.sound r).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
    ⟨_,_,rfl,rfl,e⟩)
  rw [← u.mpr rfl];exact ⟨_,r⟩

end R5Global.Layers.ELimit.Global
