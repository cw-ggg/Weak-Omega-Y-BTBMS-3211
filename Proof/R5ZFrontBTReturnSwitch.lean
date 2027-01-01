import R5ZFrontBTReturnMove

/-! 一份有新高叶的压名弱片在首次出口换成 [v,0]。允许处在任意深度。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun (Forward Link Exit Layer values start_link split_paint)
open R5ZRaisedBT hiding outer
open R5ZBTMaterial (paintAll)
open R5ZStableBT (decodeHead Original)
open R5ZFrontBTGate
open R5ZRaiseDescBT (Fix)
open R5Z.Cantor R5Z.Cantor.Queries
variable {H F X Y Z : Forest} {p r n : ℕ} {s t : Forward} {f : ℕ → ℕ}
  {P Q C D : Column} {xs ys zs cs ds bs ws : List Column}

def gap (r p : ℕ) (bs xs : List Column) := bare p :: (paintAll r p bs ++ xs)

inductive Plain (H : Forest) : ℕ → List Column → Prop where
  | nil {r : ℕ} : Plain H r []
  | cons {r : ℕ} {C : Column} {xs : List Column} : port C = none → (∀ e ∈ C, Plain H (r+1) e.2.cols) →
      Plain H (r+1) xs → Plain H r (C::xs)
  | low {r p : ℕ} {bs xs : List Column} : p < r → Exit p xs → Tree.node ([]::bs) ∈ values H →
      Plain H (r+(bs.length+1)) xs → Plain H r (gap r p bs xs)

theorem plain_of (a : Align (Original H) s t f n cs ds) (l : Link s t f) : Plain H t.length ds := by
  induction a with
  | nil => exact .nil
  | keep es _ off _ _ _ ir it =>
    refine .cons off ?_ (by simpa using it (l.push _))
    intro e m;obtain ⟨v,j,rfl⟩ := List.mem_map.mp m
    simpa using ir v j (l.push _)
  | gap live _ _ rel _ out _ ih =>
    exact .low (l.live live).lt out rel.2 (by simpa [R5ZZoneBTRun.skip] using ih (l.skip _ _))

theorem Plain.inner (a : Plain H r (C::xs)) : ∀ e ∈ C, Plain H (r+1) e.2.cols := by
  cases a with
  | cons _ g => exact g
  | low => intro e m;obtain rfl := List.mem_singleton.mp m;exact .nil

theorem Plain.bare (a : Plain H r (bare p::xs)) :
    ∃ bs ys, xs = paintAll r p bs ++ ys ∧ Exit p ys ∧ Tree.node ([]::bs) ∈ values H ∧
      Plain H (r+(bs.length+1)) ys := by
  cases a with
  | cons g => contradiction
  | low _ e m t => exact ⟨_,_,rfl,e,m,t⟩

def Big (H v : Forest) := ∀ x ∈ values H, x < v

theorem big_charge {d f v : Forest} {w : Layer} (s : Shape H)
    (t : Tagged Codec.forests (R5ZZoneBTRun.supportLeaves H)) (lo : width H ≤ n)
    (a : Raised (table n f) f d) (c : Charged (table n f) w v) (m : w.kids ≠ []) : Big H v := by
  intro x j
  have q := plain_price (f:=f) (n:=n) (s.standard _ (by rw [← R5ZZoneBTRun.values_eq];exact j))
    (by intro z i;exact (width_iff t).mp lo (Table.inside.mpr ⟨_,List.mem_map_of_mem j,i⟩)) a.order.high
  apply ((price_order a.order).order q c).mp
  obtain ⟨kids,x⟩ := w
  cases kids with
  | nil => contradiction
  | cons e es =>
    have b := c.ready.shape.blocks
    rw [c.ready.back] at b
    rw [R5ZTreeBT.packet_cons (b.2 e (.head _))]
    exact .enter

/-- 第一个参数是截断的出口，第二个参数是压名后的表。 -/
inductive Switch (H : Forest) : ℕ → List Column → List Column → Prop where
  | hit {r p : ℕ} {bs ys : List Column} : p < r → Exit p ys → Big H (.node ([]::bs)) →
      Switch H r [duo p 0] (gap r p bs ys)
  | keep {r : ℕ} {C : Column} {xs ys : List Column} : port C = none → Switch H (r+1) xs ys → Switch H r (C::xs) (C::ys)
  | skip {r p : ℕ} {bs xs ys : List Column} : p < r → Exit p xs → Exit p ys → Switch H (r+(bs.length+1)) xs ys →
      Switch H r (gap r p bs xs) (gap r p bs ys)
  | inner {r p : ℕ} {X Y : Forest} (P Q : Column) (ds : List Column) : Switch H (r+1) X.cols Y.cols →
      Switch H r [P ++ [(p,X)]] ((P ++ (p,Y)::Q)::ds)

theorem Switch.fix (a : Switch H r xs ys) : Fix (xs.map (Tree.mapCol Nat.succ)) := by
  induction a with
  | hit => exact .atTip rfl
  | @keep r C xs ys _ _ ih =>
    have ne : xs.map (Tree.mapCol Nat.succ) ≠ [] := by intro e;rw [e] at ih;cases ih <;> contradiction
    exact (R5ZStableBT.append_iff [Tree.mapCol Nat.succ C] ne).mpr ih
  | skip _ _ _ _ ih =>
    rw [gap,←List.cons_append,List.map_append]
    exact (R5ZStableBT.append_iff _ (by intro e;rw [e] at ih;cases ih <;> contradiction)).mpr ih
  | @inner r p X Y P Q ds _ ih =>
    rw [List.map_singleton,ker_mapCol_append]
    rw [←ker_map_cols] at ih
    exact .inner rfl List.getLast?_concat ih

theorem row_next (l : tokens (bare p) ≤ tokens C) (h : tokens C < tokens (duo p 0)) : C = bare p := by
  cases C with
  | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
  | cons e C =>
    obtain ⟨a,_⟩ := (cons_cases l).resolve_left (fun k =>
      (List.cons_lt_cons_iff.mp h).elim k.not_gt (fun t => k.ne t.1.symm))
    have eq := toLex.injective a
    subst e
    have m := ((List.cons_lt_cons_iff.mp h).resolve_left (lt_irrefl _)).2
    cases C with
    | nil => rfl
    | cons d C =>
      rcases List.cons_lt_cons_iff.mp m with k|⟨_,k⟩
      · exact ((R5ZTreeBT.min_token d).not_gt k).elim
      exact (List.not_lt_nil _ k).elim

theorem through_slot (P : Column)
    (l : tokens (P ++ (p,Y)::Q) ≤ tokens C) (h : tokens C < tokens (P ++ [(p,X)])) :
    ∃ v ∈ C, Y ≤ v.2 ∧ v.2 < X := by
  induction P generalizing C with
  | nil =>
    cases C with
    | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
    | cons e C =>
      obtain ⟨q,G⟩ := e
      have u : toLex (p,Y) ≤ toLex (q,G) := (cons_cases l).elim le_of_lt (fun t => t.1.le)
      have v : toLex (q,G) < toLex (p,X) := (List.cons_lt_cons_iff.mp h).resolve_right
        (fun t => List.not_lt_nil _ t.2)
      rw [Prod.Lex.le_iff] at u;rw [Prod.Lex.lt_iff] at v
      simp only [ofLex_toLex] at u v
      refine ⟨_,.head _,?_⟩
      rcases u with a|⟨rfl,g⟩ <;> rcases v with b|⟨e,k⟩ <;> first | omega | exact ⟨g,k⟩
  | cons e P ih =>
    cases C with
    | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
    | cons v C =>
      obtain ⟨a,t⟩ := (cons_cases l).resolve_left (fun k =>
        (List.cons_lt_cons_iff.mp h).elim k.not_gt (fun t => k.ne t.1.symm))
      obtain ⟨x,m,b⟩ := ih t ((List.cons_lt_cons_iff.mp h).resolve_left a.le.not_gt).2
      exact ⟨x,.tail _ m,b⟩

theorem through_first (l : board (C::ys) ≤ board zs) (h : board zs < board (C::xs)) :
    ∃ t, zs = C::t ∧ board ys ≤ board t ∧ board t < board xs := by
  cases zs with
  | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
  | cons v zs =>
    obtain ⟨a,t⟩ := (cons_cases l).resolve_left (fun k =>
      (List.cons_lt_cons_iff.mp h).elim k.not_gt (fun t => k.ne t.1.symm))
    exact ⟨zs,by rw [tokens_inj a],t,((List.cons_lt_cons_iff.mp h).resolve_left a.le.not_gt).2⟩

theorem cancel_le (bs cs ds : List Column) :
    board (bs ++ cs) ≤ board (bs ++ ds) ↔ board cs ≤ board ds := by
  rw [←not_lt,R5ZRaisedBT.cancel,not_lt]

theorem Switch.bound (a : Switch H r xs ys) (d : Plain H r zs) (l : board ys ≤ board zs) :
    board xs ≤ board zs := by
  by_contra! h
  induction a generalizing zs with
  | @hit r p bs ys b e high =>
    cases zs with
    | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
    | cons C zs =>
      have t := row_next (p:=p) (C:=C) ((cons_cases l).elim le_of_lt (fun a => a.1.le))
        ((List.cons_lt_cons_iff.mp h).resolve_right (fun g => List.not_lt_nil _ g.2))
      subst C
      obtain ⟨v,w,rfl,g,m,_⟩ := d.bare
      exact l.not_gt (gap_strict b g e (high _ m))
  | @keep r C xs ys off _ ih =>
    obtain ⟨u,rfl,b,g⟩ := through_first l h
    cases d with
    | cons _ _ e => exact ih e b g
    | low => contradiction
  | @skip r p bs xs ys b e g _ ih =>
    obtain ⟨u,rfl,k,j⟩ := through_first l h
    obtain ⟨v,w,rfl,o,_,d'⟩ := d.bare
    have t := segment_mono p k
    have q := segment_mono p j.le
    rw [(split_paint b bs g).1,(split_paint b v o).1] at t
    rw [(split_paint b bs e).1,(split_paint b v o).1] at q
    have eq : paintAll r p bs = paintAll r p v := (List.map_injective_iff.mpr tokens_inj) (t.antisymm q)
    have back := congrArg (R5ZBTZone.rename r p) eq
    rw [R5ZZoneBTRun.unpaint b,R5ZZoneBTRun.unpaint b] at back
    obtain rfl := Tree.node.inj back
    exact ih d' ((cancel_le _ _ _).mp k) ((R5ZRaisedBT.cancel _ _ _).mp j)
  | @inner r p X Y P Q ds _ ih =>
    cases zs with
    | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
    | cons C zs =>
      obtain ⟨v,m,y,x⟩ := through_slot (C:=C) (p:=p) (Q:=Q) (Y:=Y) (X:=X) P
        ((cons_cases l).elim le_of_lt (fun a => a.1.le))
        ((List.cons_lt_cons_iff.mp h).resolve_right (fun a => List.not_lt_nil _ a.2))
      apply ih (d.inner v m)
      · rwa [←board_le,R5ZPaste.node_cols,R5ZPaste.node_cols]
      rwa [←board_lt,R5ZPaste.node_cols,R5ZPaste.node_cols]

theorem Switch.strict (s : Shape H) (a : Switch H 1 X.cols Y.cols) (l : Y < tail (decodeHead H)) :
    X < tail (decodeHead H) := by
  have v := (board_le _ _).mpr (a.bound (plain_of (original s).2.1 start_link)
    ((board_le _ _).mp (by rw [R5ZPaste.node_cols];exact l.le)))
  rw [R5ZPaste.node_cols] at v
  apply v.lt_of_ne
  intro e
  have m := a.fix
  rw [e] at m
  have j := R5ZStableBT.stable_iff.mp s.literal
  rw [←(original s).2.2] at j
  exact j.2.2.1 m
end R5ZFrontBTReturn
