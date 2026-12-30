import R5GlobalPowerRun

/-! 在保留原成功图的前提下，将剩余主项再严格缩小到区间幂式的像以外。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global.Power
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Forest)
variable (g : Translation) {p : Data} {s : GeneratedExpr} {K : ℕ}

def Image (w : List ℕ) := ∃ u : GeneratedExpr, Can u.val.val ∧ w = liftY u.val.val

def Narrow (w : List ℕ) := Closure.Core w ∧ ¬ Image w

def Solves := ∀ s : GeneratedExpr, Narrow s.val.val → ∃ x, g.toOrdinary s.val.val = some x

theorem prior (w : Can s.val.val) : s.val.val.length < (liftY s.val.val).length := by
  have e : EqualRank s.val.val (R5WEquality.iso s).val.val :=
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩
  have z := (lengths (p:=(s.val.val,(R5WEquality.iso s).val.val)) e w).1
  exact z ▸ (show s.val.val.length < s.val.val.length + 2 by omega)

theorem complete_atom (h : Solves g) (s : GeneratedExpr) (a : Atom s.val.val) :
    ∃ x, Range g (s.val.val,x) := by
  induction s using (measure (fun v : GeneratedExpr => v.val.val.length)).wf.induction with
  | h s ih =>
    by_cases e : s.val.val = [1]
    · rw [e];exact ⟨.node [[]],.start ((Translation.merge_iff g (after nil) [1] (.node [[]])).mpr (.inr rfl))⟩
    by_cases v : ∃ t, s.val.val = t ++ [2]
    · obtain ⟨t,v⟩ := v
      let y : GeneratedExpr := ⟨_,s.property.take t.length⟩
      have b : y.val.val = t := by change s.val.val.take _ = _;rw [v,List.take_left]
      have u : t ≠ [] := by
        obtain ⟨l,w⟩ := first_one a.1
        intro z;rw [z,List.nil_append,w] at v;simp at v
      have d : y.val.val.length < s.val.val.length := by rw [b,v,List.length_append];simp
      have f : Atom y.val.val := by
        rw [v,Atom,List.tail_append_of_ne_nil u] at a
        rw [b];exact ⟨u,fun j => a.2 (List.mem_append_left _ j)⟩
      obtain ⟨x,r⟩ := ih y d f
      rw [v,← b];exact ⟨_,Range.cap r f⟩
    by_cases k : Image s.val.val
    · obtain ⟨u,b,t⟩ := k
      have d : u.val.val.length < s.val.val.length := by rw [t];exact prior b
      obtain ⟨x,r⟩ := ih u d b.1
      rw [t];exact ⟨_,Range.lift r b⟩
    obtain ⟨x,r⟩ := h s ⟨⟨a,e,not_exists.mp v⟩,k⟩
    exact ⟨x,base g (p:=(s.val.val,x)) r⟩

theorem only (h : Domain g p) (c : Narrow p.1) : g.toOrdinary p.1 = some p.2 := by
  have v := (power_graph g (p:=p)).mp (Closure.only _ h c.1)
  cases v with
  | start e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact u
    obtain ⟨a,t,_⟩ := (endY_iff _ _ _ _ _).mp u
    have z : p.1 = a.1 ++ [1] := congrArg Prod.fst t
    exact (Closure.omit_up (s:=a.1) (z ▸ c.1)).elim
  | @cap a _ _ => exact (c.1.2.2 a.1 rfl).elim
  | @lift a r k =>
    obtain ⟨u,_,e,_⟩ := rank g r
    exact (c.2 ⟨u,by rw [e];exact k,by rw [e];rfl⟩).elim

theorem total_iff : Total (run g) ↔ Solves g := by
  constructor
  · intro h s c
    let x := R5WEquality.iso s
    have u : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩
    exact ⟨_,only g (p:=(s.val.val,x.val.val)) ((graph g _ _).mp ((h _ _).mpr u)) c⟩
  intro h
  apply (Closure.total_iff _).mpr
  intro s c
  obtain ⟨x,e⟩ := complete_atom g h s c.1
  exact ⟨x,(power_graph g (p:=(s.val.val,x))).mpr e⟩

theorem image_core {w : List ℕ} (u : Image w) : Closure.Core w := by
  obtain ⟨t,a,rfl⟩ := u
  let b := R5WEquality.iso t
  have h : EqualRank t.val.val b.val.val := ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso t).symm⟩
  have k := (sound (p:=(t.val.val,b.val.val)) h a).2.1
  refine ⟨k,fun e => ?_,fun s e => ?_⟩
  · have l := lengthY h a
    have m := prior a
    rw [e,List.length_singleton] at m;omega
  have no : 1 ∉ t.val.val.drop 2 := by
    rw [show (2:ℕ) = 1+1 by rfl,← List.drop_drop,List.drop_one (l:=t.val.val)]
    exact fun i => a.1.2 (List.mem_of_mem_drop i)
  have d := congrArg List.getLast? e
  rw [liftY,List.getLast?_append,List.getLast?_map] at d
  cases z : (t.val.val.drop 2).getLast? with
  | none =>
    rw [z] at d;simp at d
    obtain ⟨_,v⟩ := span a
    rw [← List.getElem?_take_of_lt (by decide : 1 < 2),(header v).2] at d;simp at d
  | some v =>
    have neq : v ≠ 1 := fun r => no (r ▸ List.mem_of_getLast? z)
    rw [z] at d;simp [neq] at d

theorem seed_window (K : ℕ) : Can (stamp K).1 := by
  change Window (tag (low K)) (low K)
  have e : tag (low K) = K := by simp [tag,low]
  rw [e]
  refine ⟨⟨by simp [low],by simp [low]⟩,le_rfl,?_⟩
  exact List.Lex.cons (List.Lex.cons List.Lex.nil)

theorem smaller (K : ℕ) : Closure.Core (lift (stamp K)).1 ∧ ¬ Narrow (lift (stamp K)).1 := by
  have e : Image (lift (stamp K)).1 := ⟨OmegaY.PTO.root (K+2),seed_window K,rfl⟩
  exact ⟨image_core e,fun h => h.2 e⟩

theorem strict : {s | Narrow s} ⊂ {s | Closure.Core s} :=
  ⟨fun _ h => h.1,fun h => (smaller 0).2 (h (smaller 0).1)⟩

end R5Global.Power
