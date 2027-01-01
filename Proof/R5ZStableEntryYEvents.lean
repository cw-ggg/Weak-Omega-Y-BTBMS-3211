import R5ZStableEntryYCut
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableEntryY
open R5Z R5Z.OY R5Z.Fee R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZTreeY R5ZZoneYRun
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ} {g : Addr} {A : Table}

abbrev level (d : ℕ) := Addr.sky.tip 2 d

theorem level_mono : StrictMono level := fun _ _ h => Addr.tip_right _ _ h

theorem at_level (a : Anchors A) (o : A.Ordered) (v : A g 2 x) (k : secondRow < g) :
    ∃ d, g = level d := by
  rcases (Table.loc v).atCol with t|⟨h,d,rfl,w⟩
  · rcases a.early o t (Table.lt t) with rfl|rfl
    · exact (first_lt.not_gt k).elim
    exact (lt_irrefl _ k).elim
  rcases w with rfl|b
  · exact ⟨d,rfl⟩
  have z := (Addr.permits_iff (Table.pos b)).mp (Table.valid v).2.2
  rcases a.early o b (Table.lt b) with rfl|rfl <;> exact (Nat.not_lt_zero _ z).elim

theorem root_peak (a : Anchors A) (o : A.Ordered) (r : Direct A 2 x) (z : A publicRow 2 x) :
    ∃ d, A.Peak x (level d) 2 := by
  obtain ⟨h,i,p⟩ := (split_last A x).resolve_left (fun n => n z)
  have k := public_lt.trans_le (p.high z).1
  obtain rfl : i = 2 := le_antisymm (r.2 (touch p.bit)) (a.at_public o p.bit k).2
  obtain ⟨d,rfl⟩ := at_level a o p.bit k
  exact ⟨d,p⟩

def prior : ℕ → Addr
  | 0 => secondRow
  | d+1 => level d

theorem prior_lt (d : ℕ) : prior d < level d := by
  cases d with
  | zero => exact public_lt
  | succ => exact level_mono (Nat.lt_succ_self _)

theorem prior_peak (a : Anchors A) (o : A.Ordered) (r : Direct A 2 x)
    (p : A.Peak x (level d) 2) : p.down.Peak x (prior d) 2 ∧ Direct p.down 2 x := by
  have b : p.down (prior d) 2 x := p.edge_iff.mpr ⟨by
    cases d with
    | zero => exact Loc.of_bit a.second.bit
    | succ => exact Loc.head _ _ _,prior_lt _⟩
  have u : Direct p.down 2 x := ⟨touch b,by
    rintro i ⟨g,k⟩;exact le_of_not_gt fun t => t.not_ge (r.2 (touch ((p.far_iff t).mp k)))⟩
  refine ⟨⟨b,?_⟩,u⟩
  intro g i t
  have m := u.2 (touch t)
  refine ⟨?_,fun _ => m⟩
  have l : secondRow ≤ prior d := by
    cases d with
    | zero => exact le_rfl
    | succ => exact (Addr.tip_left _ (by decide : 1 < 2) _ _).le
  rcases m.eq_or_lt with rfl|y
  · obtain ⟨v,h⟩ := (p.right_iff le_rfl).mp t
    rcases le_or_gt g secondRow with k|k
    · exact k.trans l
    obtain ⟨n,rfl⟩ := at_level a o v k
    have z := level_mono.lt_iff_lt.mp h
    cases d with
    | zero => omega
    | succ => exact level_mono.monotone (Nat.lt_succ_iff.mp z)
  have v := (p.left_iff y).mp t
  rcases a.early o v y with rfl|rfl
  · exact first_lt.le.trans l
  exact l

theorem input_of (e : s.val.take 3 = [1,2,4]) (b : ∀ i, 2 < i → i < len s → 4 < num s.val i) :
    Input s := by
  have q : s.val = [1,2,4] ++ s.val.drop 3 := by rw [←e,List.take_append_drop]
  refine input_raw (d:=4 :: s.val.drop 3) q ⟨_,rfl,?_⟩
  intro j m
  obtain ⟨i,l,rfl⟩ := List.mem_drop_iff_getElem.mp m
  have z := b _ (by omega) l;rw [val_num l] at z;simpa [Nat.add_comm] using z

theorem level_last (a : Input s) (r : Direct (code s) 2 x) (p : (code s).Peak x (level d) 2)
    (e : len s = x + 1) : num s.val x = d + 8 := by
  induction d generalizing s with
  | _ =>
    obtain ⟨k,b⟩ := prior_peak (Fee.relative a.first) (code_order _) r p
    obtain ⟨t,u,v,h,j⟩ := Figure.Affine.reduce e p
    rw [←v] at k b
    have l := p.left
    have eq := p.down_same
    rw [←v] at eq
    have f : t.val.take 3 = [1,2,4] := by
      rw [←a.first]
      exact congrArg Subtype.val (show Dynamics.take t 3 = Dynamics.take s 3 from code_injective (by
        rw [code_take,code_take];exact (eq.restrict l).cuts (by rw [code_n];omega) (by rw [code_n];omega)))
    have a' := input_of f (by
      intro i z y
      rcases (show i ≤ x by omega).eq_or_lt with rfl|m
      · rw [←a.four,←h _ l];exact larger b.1
      rw [h i m];exact a.body z (by omega))
    rw [j]
    first
    | rw [second_digit a' ⟨b.1,fun y t => y.not_ge (b.2 t)⟩ k]
    | rename_i d ih
      rw [ih a' b k u]

theorem level_digit (a : Input s) (r : Direct (code s) 2 x) (p : (code s).Peak x (level d) 2) :
    num s.val x = d + 8 := by
  let t := Dynamics.take s (x+1)
  have l := p.left
  have b : x < len s := p.bound.trans_eq (code_n _)
  have u : len t = x+1 := List.length_take.trans (min_eq_left b)
  have g : Same (code t) (code s) (x+1) := by unfold t;rw [code_take];exact take_same _ _
  have q : Input t := input_of (by change (s.val.take _).take _ = _;rw [List.take_take,min_eq_left (by omega),a.first])
    (by intro i k y;rw [same_num g u.ge b (by omega : i < x+1)];exact a.body k (by omega))
  have c := g (j:=x) (Nat.lt_succ_self _) (h:=level d) (i:=2)
  rw [←same_num g u.ge b (Nat.lt_succ_self _)]
  exact level_last q ⟨touch (c.mpr p.bit),fun ⦃_⦄ t => r.2 (touch ((g (Nat.lt_succ_self _)).mp t.choose_spec))⟩
    (p.transport (g.symm (Nat.lt_succ_self _))) u

/-- 每一行按次数列出，包含零次的公用行。 -/
def events (d : ℕ) := (List.range (d+1)).map fun k => (level k,2)

theorem at_level_le (p : A.Peak x (level d) 2) : A (level j) 2 x ↔ j ≤ d :=
  ⟨fun t => level_mono.le_iff_le.mp (p.high t).1,
    fun t => Table.lower p.bit (Loc.head _ _ _) (level_mono.monotone t)⟩

theorem all_events (a : Anchors A) (o : A.Ordered) (r : Direct A 2 x) (p : A.Peak x (level d) 2) :
    (rows A x).drop 2 = events d := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  have z : A publicRow 2 x := (at_level_le p).mpr (Nat.zero_le _)
  rw [a.remove o z]
  apply List.Pairwise.eq_of_mem_iff ((rows_asc A x).filter _)
  · rw [events,List.pairwise_map];exact List.pairwise_lt_range.imp (fun t => level_mono t)
  rintro ⟨g,i⟩
  rw [List.mem_filter,mem_rows,overRow,decide_eq_true_eq,events,List.mem_map]
  constructor
  · rintro ⟨e,h⟩
    change Pays (col A x) g i at e
    obtain rfl : i = 2 := le_antisymm (r.2 (touch e.1)) (a.at_public o e.1 h).2
    obtain ⟨j,rfl⟩ := at_level a o e.1 h
    exact ⟨j,List.mem_range.mpr (Nat.lt_succ_iff.mpr ((at_level_le p).mp e.1)),rfl⟩
  rintro ⟨j,m,q⟩
  cases q
  exact ⟨⟨(at_level_le p).mpr (Nat.lt_succ_iff.mp (List.mem_range.mp m)),fun ⦃_⦄ t => r.2 (touch t)⟩,
    Addr.tip_left _ (by decide : 1 < 2) _ _⟩

theorem last_paid (r : Direct A 2 x) (p : A.Peak x (level d) 2) : LastPaid A x 2 (level d) :=
  ⟨⟨p.bit,fun ⦃_⦄ t => r.2 (touch t)⟩,fun ⦃_ _⦄ t => (p.high t).1⟩

theorem only_record (r : Direct A 2 x) (p : A.Peak x (level d) 2) :
    records A x = [Outer.entry 2 (level d)] := by
  apply List.Pairwise.eq_of_mem_iff (sorted _ _) (List.pairwise_singleton _ _)
  intro t
  rw [has,List.mem_singleton]
  constructor
  · intro v
    have k := le_antisymm (r.2 (touch v.bit)) (le_of_not_gt fun l => (v.later l p.bit).not_ge (p.high v.bit).1)
    have h := le_antisymm (p.high v.bit).1 (v.top (by rw [k];exact p.bit))
    exact ofLex.injective (Prod.ext k h)
  rintro rfl
  exact ⟨p.bit,fun ⦃_⦄ t => (p.high t).1,fun ⦃_ _⦄ l t => (l.not_ge (r.2 (touch t))).elim⟩

theorem principal_eq (r : Direct A 2 x) (p : A.Peak x (level d) 2) :
    principal A x = if d = 0 then none else some (2,level d) := by
  split
  next b =>
    cases e : principal A x with
    | none => rfl
    | some y =>
      obtain ⟨m,h⟩ := y
      have v := principal_iff.mp e
      have u := v.positive
      rw [(v.last.unique (last_paid r p)).2,b] at u
      exact (Nat.lt_irrefl _ u).elim
  next b => exact principal_iff.mpr ⟨r,last_paid r p,Nat.pos_of_ne_zero b⟩

end R5ZStableEntryY
