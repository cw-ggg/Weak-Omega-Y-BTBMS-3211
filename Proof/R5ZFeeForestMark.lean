import R5ZFeeForestRead
/-! 在严格私片的每棵直接树上读实际次行付款父。旧父为公用点时，严格记录的首差给名次和 D/S 的先后。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x y i j u v m f q d r k n : ℕ} {g h : Addr} {s : Symbol}

def parity (g : Addr) (t : Symbol) := if g = secondRow ∧ t = [] then 0 else 1

inductive Mark (u : ℕ) : Symbol → Option ℕ → Prop where
  | plain : Mark u [entry u ground] none
  | early {j h t} : j < 2 → Mark u (entry u ground :: entry j h :: t) none
  | named {j h t} : 2 ≤ j → secondRow ≤ h →
      Mark u (entry u ground :: entry j h :: t) (some (2*j + parity h t))

theorem Place.first (p : Place A m u v) (b : i < v) (a : Direct A u i) :
    ∃ T, records A i = entry u ground :: T ∧
      ∀ z ∈ T, (ofLex z).1 < m ∧ ground < (ofLex z).2 := by
  have w := p.direct b a
  have e : entry u ground ∈ records A i := (has _).mpr
    ⟨w.bit,fun ⦃_⦄ y => w.high y,fun ⦃_ _⦄ l t => (l.not_ge (a.2 ⟨_,t⟩)).elim⟩
  obtain ⟨z,T,r⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem e)
  have sorted := Outer.sorted A i
  rw [r] at sorted e
  have c := (List.pairwise_cons.mp sorted).1
  have t := (has z).mp (by rw [r];exact List.mem_cons_self)
  have eq : z = entry u ground := by
    rcases List.mem_cons.mp e with rfl|l
    · rfl
    have y := c _ l
    exact (y.not_ge (Prod.Lex.le_iff.mpr ((a.2 ⟨_,t.bit⟩).lt_or_eq.imp_right
      fun x => ⟨x,w.high ((show (ofLex z).1 = u from x) ▸ t.bit)⟩))).elim
  subst z
  refine ⟨T,r,?_⟩
  intro z l
  have t := (has z).mp (by rw [r];exact List.mem_cons_of_mem _ l)
  have k : (ofLex z).1 < u := (Prod.Lex.lt_iff.mp (c _ l)).resolve_right fun y =>
    y.2.not_ge (ground_le (Table.valid t.bit))
  have h := t.later k w.bit
  exact ⟨lt_of_not_ge fun y => h.not_ge (p.weak a.1.left b y k.le t.bit),h⟩

theorem second_target (p : records A i = entry u ground :: entry j h :: s)
    (v : A g k i) (z : ground < g) : k ≤ j ∧ (k = j → g ≤ h) := by
  obtain ⟨a,t,y,b⟩ := cell_above v
  have l := Outer.sorted A i
  rw [p] at t l
  have r := (List.mem_cons.mp t).resolve_left (fun e => by rw [e] at b;exact z.not_ge b)
  have w : a ≤ entry j h := (List.mem_cons.mp r).elim Eq.le fun c =>
    ((List.pairwise_cons.mp (List.pairwise_cons.mp l).2).1 _ c).le
  have u0 : entry k g ≤ a := Prod.Lex.le_iff.mpr (y.lt_or_eq.imp_right fun e => ⟨e,b⟩)
  exact (Prod.Lex.le_iff.mp (u0.trans w)).elim (fun h => ⟨h.le,fun e => (h.ne e).elim⟩)
    fun t => ⟨t.1.le,fun _ => t.2⟩

theorem mark_none (p : ¬ A secondRow 2 i) (l : 0 < i) (m v : ℕ) :
    absName A m v i = none := by
  rw [absName,bodyNumber,Nat.sub_add_cancel l,if_neg (fun h => p h.2)]

/-- 第二记录真正用到的父号。在 2 或更早时不必查。 -/
def OpenSecond (A : Table) (u i : ℕ) := ∀ ⦃j h T⦄,
  records A i = entry u ground :: entry j h :: T → 2 < j → A publicRow 2 j

theorem Place.mark_of (p : Place A m u v) (b : i < v) (a : Direct A u i)
    (s : Anchors A) (o : A.Ordered) (pub : publicAt A m ∨ OpenSecond A u i) :
    Mark u (records A i) (absName A m v i) := by
  have l := Nat.zero_lt_of_lt a.1.left
  obtain ⟨T,t,h⟩ := p.first b a
  cases T with
  | nil =>
    have n : ¬ A secondRow 2 i := by
      intro w
      obtain ⟨z,y,_,k⟩ := cell_above w
      rw [t] at y
      obtain rfl := List.mem_singleton.mp y
      exact first_lt.not_ge k
    rw [t,mark_none n l];exact .plain
  | cons z T =>
    obtain ⟨⟨j,g⟩,rfl⟩ := toLex.surjective z
    have y : records A i = entry u ground :: entry j g :: T := t
    rcases lt_or_ge j 2 with j0|j0
    · have n : ¬ A secondRow 2 i := fun w => j0.not_ge (second_target y w first_lt).1
      rw [y,mark_none n l];exact .early j0
    have c : j < m ∧ ground < g := h _ List.mem_cons_self
    have k : A g j i := ((has (entry j g)).mp (by rw [y];simp)).bit
    have old := p.old a.1.left b
    have g0 := s.second_floor o k c.2
    have h0 : publicAt A j := by
      rcases pub with pub|pub
      · exact public_in_path (on_entry s o (pub.resolve_left (by omega)) old k j0 c.1 c.2).2.2
      exact j0.eq_or_lt.elim (fun t => .inl t.symm) (fun t => .inr (pub y t))
    have bw : A secondRow 2 i ∧ A secondRow j i := by
      rcases h0 with rfl|z
      · have t := Table.lower k (Table.dest s.second.bit) g0
        exact ⟨t,t⟩
      have t := Table.lower z (Table.dest s.second.bit) public_lt.le
      exact ⟨Table.trans t k g0,Table.lower k (Table.dest t) g0⟩
    obtain ⟨w,B⟩ := bw
    have z0 := path_mem.mpr (show j < m ∧ enabled A m j from
      ⟨c.1,h0.imp_right (fun a => ⟨a,s.ground_chain o B old c.1⟩)⟩)
    have last : (bodyNames A m (i-1)).getLast? = some j := by
      have t : j ∈ bodyNames A m (i-1) := by
        rw [bodyNames,List.mem_filter,Nat.sub_add_cancel l,decide_eq_true_eq]
        exact ⟨List.mem_append.mpr (.inl z0),B⟩
      have ne := List.ne_nil_of_mem t
      rw [List.getLast?_eq_some_getLast ne,Option.some.injEq]
      have r := of_decide_eq_true (List.mem_filter.mp (List.getLast_mem ne)).2
      rw [Nat.sub_add_cancel l] at r
      exact le_antisymm (second_target y r first_lt).1
        ((((extended_path A m).filter _).imp (fun b => b.le)).rel_getLast t)
    have high : ¬ A publicRow 2 i → g = secondRow ∧ T = [] := by
      intro n
      have go : ∀ ⦃a h⦄, A h a i → h ≤ secondRow := by
        intro r h h1
        by_contra! z
        have c0 := (s.at_public o h1 z).2
        rcases (second_target y h1 (first_lt.trans z)).1.lt_or_eq with t|rfl
        · have b0 : A ground j i := Table.lower B
            ((Table.localize (g:=ground) B (Nat.zero_le _) first_lt.le).mpr (Table.root (p.direct b a).bit)) first_lt.le
          have o0 := (on_entry s o (h0.resolve_left (by omega)) b0 h1 c0 t (first_lt.trans z)).2.2
          exact n (s.active o (public_in_path o0) h1 z)
        exact n (s.active o h0 h1 z)
      refine ⟨le_antisymm (go k) g0,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
      intro z tz
      have f := (has z).mp (by rw [y];simp [tz])
      have r := Outer.sorted A i
      rw [y] at r
      rcases Prod.Lex.lt_iff.mp ((List.pairwise_cons.mp (List.pairwise_cons.mp r).2).1 _ tz) with l|⟨e,l⟩
      · exact (go f.bit).not_gt (g0.trans_lt (f.later l k))
      change (ofLex z).1 = j at e
      exact l.not_ge (f.top (e.symm ▸ k))
    rw [absName,bodyNumber,last,Nat.sub_add_cancel l,if_pos ⟨b,w⟩,Option.map_some,y]
    have par : (if A publicRow 2 i then 1 else 0) = parity g T := by
      by_cases h1 : A publicRow 2 i
      · have n : ¬ (g = secondRow ∧ T = []) := by
          rintro ⟨rfl,rfl⟩
          obtain ⟨z,mem,_,gt⟩ := cell_above h1
          rw [y] at mem
          rcases List.mem_cons.mp mem with rfl|m0
          · exact public_lt.not_ge (gt.trans first_lt.le)
          obtain rfl := List.mem_singleton.mp m0
          exact public_lt.not_ge gt
        rw [if_pos h1,parity,if_neg n]
      rw [if_neg h1,parity,if_pos (high h1)]
    rw [par];exact .named j0 g0

theorem Place.mark (p : Place A m u v) (b : i < v) (a : Direct A u i)
    (s : Anchors A) (o : A.Ordered) (pub : publicAt A m) :
    Mark u (records A i) (absName A m v i) := p.mark_of b a s o (.inl pub)
end
end R5Z.Fee.Pieces.Forest
