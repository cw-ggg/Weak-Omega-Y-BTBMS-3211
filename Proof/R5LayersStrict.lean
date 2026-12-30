import R5LayersInterval

/-! 每个旧开上界都是新旧域的一个严格差异点。旧程序仅在证明中按其成功图排除。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Global.Layers
open R5Series
open R5Global.Exponents
open R5Global.Exponents.Tier (stop)
open R5Series.Figure (Data)
open R5Translator (Translation EqualRank)
open Power (Window)
open BTBMS (Forest)
variable {p : Data} {K k t : ℕ} {s : List ℕ} {x : Forest}

theorem wrong (K k : ℕ) : (stop K).take 5 ≠ R5PointWeak.A (k+4) := by
  simp [stop,R5PointWeak.A];omega

theorem ladder (l : 1 ≤ t ∧ t ≤ k+10) (a : Option ℕ) :
    (Ladder.weak t k a).take 5 = R5PointWeak.A (k+4) := by
  cases a with
  | none => rfl
  | some n =>
    let y := R5Series.high (k+1) t (by omega)
    have e : y.val.val = Ladder.word t k := high_val (K:=k+1) (t:=t) (by omega)
    obtain ⟨u,z⟩ := OmegaY.Expansion.Dynamics.next_prefix y.val (Nat.zero_le n)
    rw [OmegaY.Expansion.Dynamics.next_zero,e] at z
    rw [Ladder.weak,← e,OmegaY.Expansion.Dynamics.next_run]
    change (OmegaY.Expansion.Dynamics.next y.val n).val.take 5 = _
    rw [← z];exact List.take_left (l₁:=R5PointWeak.A (k+4))

theorem nine (k : ℕ) (a : Nine.Key) : (Nine.weak k a).take 5 = R5PointWeak.A (k+4) := by
  cases a with
  | mother => rfl
  | base => rfl
  | row n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have u : Nine.weak k (.row (n+2)) = Ladder.weak 9 k (some (n+1)) := rfl
        rw [u];exact ladder (k:=k) (t:=9) (by omega) (some (n+1))

theorem peaks_skip (e : R5Translator.peaks.toOrdinary s = some x) (l : s = stop K) : False := by
  rw [R5Translator.peaks_iff,R5Translator.rows_iff,R5Translator.combined_iff,R5Translator.graph] at e
  rcases e with ((((⟨a,rfl,_⟩|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩)
  · have m := Program.readY_val a
    rw [l] at m
    have d : Program.readY (stop K) = .row (K+1) 0 := by
      change R5Series.Program.Key.row (K+5-4) 0 = _;rw [show K+5-4=K+1 by omega]
    rw [d] at m;rw [← m] at l
    exact wrong K (K+1) (by rw [← l];rfl)
  · have d : (Single.weak k a).length = 5 := by rw [l];rfl
    cases a with
    | none => change 3 = 5 at d;contradiction
    | some n =>
      rw [← Single.y_eq] at d
      change (OmegaY.PTO.child (Single.W k) n).val.val.length = _ at d
      rw [Single.W_width] at d;omega
  · have h : Six.weak k a = Ladder.weak 6 k a := by cases a <;> rfl
    exact wrong K k (by rw [← l,h];exact ladder (k:=k) (t:=6) (by omega) a)
  · exact wrong K k (by rw [← l];exact ladder (k:=k) (t:=7) (by omega) a)
  · exact wrong K k (by rw [← l];exact ladder (k:=k) (t:=8) (by omega) a)
  exact wrong K k (by rw [← l];exact nine k a)

theorem inside_skip (h : ∃ i, Figure.Nest.Inside i p) (v : p.1 = stop K) : False := by
  obtain ⟨i,u⟩ := h
  exact wrong K i (by rw [← v];exact u.matched.header)

theorem avoid (v : p.1 = stop K) (c : Closure.Core p.1) (h : Combined.Domain p) : False := by
  have e := Closure.only _ h c
  rw [Combined.source,Translation.merge_iff] at e
  rcases e with b|b
  · rw [Nested.base,Translation.merge_iff,Translation.merge_iff] at b
    rcases b with d|d|d
    · rw [R5Global.base,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff] at d
      rcases d with a|(a|a)|a
      · simp [nil,c.1.1] at a
      · exact peaks_skip a v
      · exact inside_skip (p:=p) (Figure.Nest.of_domain ((Figure.plus_graph _ _).mp a)) v
      exact Power.cap_skip (p:=p) (f:=heads) a c
    · exact inside_skip (p:=p) ((Figure.Nest.graph _ _).mp d) v
    exact Power.cap_skip (p:=p) (f:=Nested.heads) d c
  rcases (Nested.heads_iff (p:=p)).mp b with ⟨k,rfl⟩|d
  · have a := congrArg List.length v;change 2 = 5 at a;contradiction
  exact inside_skip d v

def sample (K : ℕ) := Jump.add K (stamp (K+1))

theorem form (K : ℕ) : (sample K).1 = stop K := rfl

theorem fits (K : ℕ) : Jump.Fits K (stamp (K+1)).1 := ⟨stamp_window _,.cons (.cons .nil)⟩

theorem family (g : Translation) (K : ℕ) : Range g (sample K) := .jump (seed _ _) (fits K)

theorem removed (K : ℕ) : Tier.Rest (sample K).1 ∧ Band (sample K).1 := by
  have a := Jump.sound (p:=stamp (K+1)) (stamp_rank _) (fits K)
  have b : Window (K+1) (sample K).1 := a.2.1.1
  have d : Power.tag (sample K).1 = K+1 := (Jump.tags a.1 b).1
  refine ⟨⟨⟨⟨b.1,?_,?_⟩,?_,?_⟩,?_⟩,added (p:=stamp (K+1)) (stamp_rank _) (fits K)⟩
  · rw [form];simp [stop]
  · intro t h;have m := congrArg List.getLast? h;rw [form] at m;simp [stop] at m
  · intro t;have l := t.2;rw [d,form] at l
    exact l.not_gt (.cons (.cons (.cons (.rel (show K+6 < K+7 by omega)))))
  · rw [form];simp [stop,Power.low]
  intro h;have m := h.2.2;rw [d,Nat.add_sub_cancel,form] at m;exact lt_irrefl _ m

theorem absent (K : ℕ) : ¬ Tier.Domain Combined.source (sample K) := by
  intro h
  have c := (removed K).1
  exact avoid (form K) c.1.1 (Closure.old _ (Tier.necessary _ h c))

theorem proper : {p | Tier.Domain Combined.source p} ⊂ {p | Domain Combined.source p} :=
  ⟨fun _ h => extend _ h,fun h => absent 0 (h (power _ (family _ 0)))⟩

theorem new_pairs (g : Translation) (K : ℕ) : let q := sample K
    (run g).toOrdinary q.1 = some q.2 ∧ (run g).toWeak q.2 = some q.1 ∧ EqualRank q.1 q.2 ∧
      Tier.sums.toOrdinary q.1 = none ∧ Tier.sums.toWeak q.2 = none := by
  let q := sample K
  obtain ⟨a,b,r⟩ := pair g (power g (family g K))
  refine ⟨a,b,r,?_,?_⟩
  · by_contra e
    obtain ⟨x,d⟩ := Option.ne_none_iff_exists'.mp e
    have v : q.2 = x := (r.identify (Tier.sums.sound d)).mp rfl
    exact absent K ((Tier.graph _ q.1 q.2).mp (by rw [v];exact d))
  by_contra e
  obtain ⟨s,d⟩ := Option.ne_none_iff_exists'.mp e
  have z := (Tier.sums.inverse _ _).mpr d
  have v : q.1 = s := (r.identify (Tier.sums.sound z)).mpr rfl
  exact absent K ((Tier.graph _ q.1 q.2).mp (by rw [v];exact z))

theorem strict : {s | Rest s} ⊂ {s | Tier.Rest s} :=
  ⟨fun _ h => h.1,fun h => (h (removed 0).1).2 (removed 0).2⟩

theorem strictB : {x | RestB x} ⊂ {x | Tier.RestB x} := by
  refine ⟨fun _ h => h.1,fun h => ?_⟩
  obtain ⟨s,x,w,_,r⟩ := rank nil (family nil 0)
  have c := removed 0
  rw [← w] at c
  exact (h ((Tier.rest_iff r).mp c.1)).2 ((band_iff r).mp c.2)

end R5Global.Layers
