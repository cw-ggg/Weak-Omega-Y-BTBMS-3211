import R5ExpRun

/-! 所有高位主项区间中指数不低于种子的部分可从剩余问题中删去。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Exponents
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open R5Global.Power (Can tag Window low)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Forest)
variable (g : Translation) {p : Data} {s t : GeneratedExpr} {K : ℕ}

def Band (w : List ℕ) := Can w ∧ [1,tag w+4,2,tag w+6] ≤ w

def Rest (w : List ℕ) := Closure.Core w ∧ ¬ Band w ∧ w ≠ low (tag w)

def Solves := ∀ s : GeneratedExpr, Rest s.val.val → ∃ x, g.toOrdinary s.val.val = some x

instance (w : List ℕ) : Decidable (Band w) := by unfold Band;infer_instance

theorem band (a : Window K s.val.val) : Band s.val.val ↔ Level.root K ≤ index s := by
  unfold Band Can tag;rw [Power.tier a,and_iff_right a,Level.threshold a]

theorem tag_stamp (K : ℕ) : tag (stamp K).1 = K := by change K+4-4 = K;omega

theorem band_put {q : Data} (a : EqualRank p.1 p.2) (b : EqualRank q.1 q.2) (l : Fits p.1 q.1) :
    Band (put p q).1 := by
  obtain ⟨⟨s,_,e,_⟩,u,v⟩ := sound a b l
  rw [← e] at u v ⊢
  unfold Band Can tag;rw [Power.tier u];exact ⟨u,v⟩

theorem below (a : Band s.val.val) : ∃ t v : GeneratedExpr,
    Fits t.val.val v.val.val ∧ s.val.val = putY t.val.val v.val.val ∧
    t.val.val.length < s.val.val.length ∧ v.val.val.length < s.val.val.length := by
  obtain ⟨t,v,h,b,l,e⟩ := Exponents.split a.1 ((band a.1).mp a)
  have c : Fits t.val.val v.val.val := by
    unfold Fits Can tag;rw [Power.tier h];exact ⟨h,b,(less h b).mpr l⟩
  have r (u : GeneratedExpr) : EqualRank u.val.val (R5WEquality.iso u).val.val :=
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso u).symm⟩
  have d : s.val.val.length = t.val.val.length + v.val.val.length := by
    rw [e];exact (sizes (p:=(t.val.val,_)) (q:=(v.val.val,_)) (r _) (r _) c).1
  have f := Power.lengthY (r _) h
  have k := Power.lengthY (r _) b
  exact ⟨t,v,c,e,by omega,by omega⟩
theorem complete_atom (h : Solves g) (s : GeneratedExpr) (a : Atom s.val.val) :
    ∃ x, Range g (s.val.val,x) := by
  induction s using (measure (fun v : GeneratedExpr => v.val.val.length)).wf.induction with
  | h s ih =>
    by_cases e : s.val.val = [1]
    · rw [e];exact ⟨.node [[]],inherit_range g (.start ((Translation.merge_iff g (after nil) [1] (.node [[]])).mpr (.inr rfl)))⟩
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
    by_cases k : Band s.val.val
    · obtain ⟨t,u,c,w,m,n⟩ := below k
      obtain ⟨x,r⟩ := ih t m c.1.1
      obtain ⟨y,q⟩ := ih u n c.2.1.1
      rw [w];exact ⟨_,Range.put r q c⟩
    by_cases u : s.val.val = low (tag s.val.val)
    · rw [u];exact ⟨_,seed g (tag s.val.val)⟩
    obtain ⟨x,r⟩ := h s ⟨⟨a,e,not_exists.mp v⟩,k,u⟩
    exact ⟨x,base g (p:=(s.val.val,x)) r⟩

theorem necessary (h : Domain g p) (c : Rest p.1) : g.toOrdinary p.1 = some p.2 := by
  have v := (power_graph g (p:=p)).mp (Closure.only _ h c.1)
  cases v with
  | start e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · rcases (Translation.merge_iff _ _ _ _).mp u with q|q
      · exact q
      obtain ⟨a,t,_⟩ := (endY_iff _ _ _ _ _).mp q
      have z : p.1 = a.1 ++ [1] := congrArg Prod.fst t
      exact (Closure.omit_up (s:=a.1) (z ▸ c.1)).elim
    obtain ⟨k,d⟩ := (seed_graph _ _).mp u
    have f : p = stamp k := d
    exact (c.2.2 (by rw [f,tag_stamp];rfl)).elim
  | @cap a _ _ => exact (c.1.2.2 a.1 rfl).elim
  | put a b l => exact (c.2.1 (band_put (rank g a) (rank g b) l)).elim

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

theorem narrower {w : List ℕ} (c : Rest w) : Power.Narrow w := by
  refine ⟨c.1,fun h => ?_⟩
  obtain ⟨u,b,e⟩ := h
  obtain ⟨t,d,a,r⟩ := raised b
  have v := (band a).mpr (by rw [r];exact (Power.test.mp b).2.1)
  exact c.2.1 (by rw [e,← d];exact v)

end R5Global.Exponents
