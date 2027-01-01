import R5ZRenameBTFullBase
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

theorem direct (c : ColAddr) : Lead E c (c.num 0-1) :=
  ⟨.refl,fun _ _ h _ => .inl h⟩

theorem entry_direct (a : InL E) (b : Bank R E F c z u v g) (h : Link u v g)
    (x : c.num 0 = u.length) (y : z.num 0 = v.length) (zero : Live u 0) (fix : g 0 = 0)
    (p : Live u (c.num 0-1)) (e : g (c.num 0-1) = z.num 0-1) : Entry R E F c z u v g := by
  refine ⟨b,h,x,y,zero,fix,_,p,direct _,by rw [e];exact direct _,?_,?_⟩
  · intro q j;have := parent_lt a.1 j;omega
  intro i o q _ path _;rw [e];exact .inl path

theorem Entry.push (a : InL E) (e : Entry R E F c z s t f) (l : Place R E F c z s t f n es)
    (k : port (dst f es) = none) {x : ColAddr} (h : x = outer 1 ∨ ∃ i, x = down i) :
    Entry R E F (underCol c x) (underCol z x) (s ++ [some n]) (t ++ [some n]) (extend s t f) := by
  have nx : x.num 0 = 1 := by rcases h with rfl|⟨i,rfl⟩ <;> rfl
  refine entry_direct a (e.bank.push l k h) (l.link.push n) ?_ ?_ (e.zero.append _)
    (by rw [extend,if_pos e.zero.lt,e.fix]) ?_ ?_
  · simp [num_underCol,nx,l.old]
  · simp [num_underCol,nx,l.new]
  · rw [num_underCol,nx,l.old,Nat.add_sub_cancel];exact ⟨_,List.getElem?_concat_length⟩
  simp [num_underCol,nx,l.old,l.new,extend]

abbrev past (z : ColAddr) (j : ℕ) := underCol z (outer j)

theorem past_num (z : ColAddr) (j : ℕ) : (past z j).num 0 = z.num 0 + j := by rw [past,num_underCol,outer_num]

theorem band_lead (l : r < z.num 0) (h : ∀ i, r ≤ i → i < z.num 0 →
    ∃ w a, z.resolve 0 i = some w ∧ Head F w a ∧ a < i ∧ (a = p ∨ r ≤ a)) (u : p < r) :
    Lead F z p ∧ ∀ j o, Base F z (z.num 0-1) j → z.resolve 0 j = some o → j < r → Base F z p j := by
  have aux (i) (a : r ≤ i) (b : i < z.num 0) : Base F z i p ∧
      ∀ j o, Base F z i j → z.resolve 0 j = some o → Base F z p j ∨ r ≤ j ∧ ∃ t, Head F o t ∧ p ≤ t := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      obtain ⟨w,t,e,k,g,v⟩ := h i a b
      have q : Base F z t p ∧ ∀ j o, Base F z t j → z.resolve 0 j = some o →
          Base F z p j ∨ r ≤ j ∧ ∃ t, Head F o t ∧ p ≤ t := by
        rcases v with rfl|m
        · exact ⟨.refl,fun _ _ y _ => .inl y⟩
        exact ih _ g m (g.trans b)
      refine ⟨q.1.head (base_step e k),?_⟩
      intro j o path y
      rcases path.cases_head with rfl|⟨x,⟨o',e',t'⟩,s⟩
      · obtain rfl := Option.some.inj (y.symm.trans e);exact .inr ⟨a,_,k,by omega⟩
      obtain rfl := Option.some.inj (e'.symm.trans e)
      rw [Scan.resp_eq_parents,cursor_nil_right,k] at t'
      obtain rfl := Option.some.inj t';exact q.2 _ _ s y
  obtain ⟨x,y⟩ := aux _ (by omega : r ≤ z.num 0-1) (by omega)
  exact ⟨⟨x,fun _ _ t v => (y _ _ t v).imp_right And.right⟩,fun _ _ t v l => (y _ _ t v).resolve_right (fun h => l.not_ge h.1)⟩

theorem drop_col {C : Column} (h : (localSuffix E c).cols = C::cs) : E.colAt c = some C := by
  have ht := congrArg List.head? h
  rw [localSuffix,Tree.cols,List.head?_drop] at ht
  rw [Tree.colAt];cases e : E.forestAt c.path with
  | none => simp [e,Tree.empty,Tree.cols] at ht
  | some => rw [e] at ht;exact ht

theorem past_slot {C : Column} (e : (localSuffix F z).cols[i]? = some C) :
    F.colAt (past z i) = some C := by
  rw [localSuffix,Tree.cols,List.getElem?_drop] at e
  change (F.forestAt z.path).bind (fun x => x.cols[z.col+i]?) = _
  cases t : F.forestAt z.path with
  | none => simp [t,Tree.empty,Tree.cols] at e
  | some => rw [t] at e;exact e

theorem zone_lead (a : InL Y) (l : p < z.num 0)
    (e : (localSuffix F z).cols = paintAll (z.num 0) p Y.cols ++ ds)
    (h : 0 < j) (y : j ≤ Y.cols.length) : Lead F (past z j) p ∧
      ∀ i o, Base F (past z j) ((past z j).num 0-1) i → (past z j).resolve 0 i = some o → i < z.num 0 → Base F (past z j) p i := by
  apply band_lead (r:=z.num 0) (by rw [past_num];omega) _ l
  intro i r t
  rw [past_num] at t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
  have n : k < j := by omega
  have m := n.trans_le y
  have w := List.getElem?_eq_getElem m
  have f : F.colAt (past z k) = some (paint (z.num 0) p Y.cols[k]) :=
    past_slot (by rw [e,List.getElem?_append_left (by simp [paintAll,m] : k < (paintAll _ _ Y.cols).length),
      paintAll,List.getElem?_map,w];rfl)
  have u : (past z j).resolve 0 (z.num 0+k) = some (past z k) := by
    rw [← past_num];exact same_resolve _ (Nat.add_lt_add_left n z.col)
  generalize Y.cols[k] = C at w f
  cases C with
  | nil => exact ⟨_,p,u,by rw [Head,parents,f];rfl,by omega,.inl rfl⟩
  | cons x xs =>
    have w' : Y.colAt (outer k) = some (x::xs) := w
    have v := parent_lt a.1 (c:=outer k) (k:=0) (p:=x.1) (by rw [parents,w'];rfl)
    rw [outer_num] at v
    exact ⟨_,x.1+z.num 0,u,by rw [Head,parents,f,paint_cons];rfl,by omega,.inr (by omega)⟩

theorem past_cols (E : Forest) (c : ColAddr) (i : ℕ) :
    (localSuffix E (past c i)).cols = (localSuffix E c).cols.drop i := by
  rw [localSuffix,localSuffix,Tree.cols,Tree.cols,List.drop_drop];rfl

theorem head_front (h : Head F z p) : front (localSuffix F z).cols = some p := by
  rw [Head,parents] at h
  cases e : F.colAt z with
  | none => rw [e] at h;contradiction
  | some C =>
    rw [e,Option.getD_some] at h
    rw [Tree.colAt] at e;obtain ⟨H,t,l⟩ := Option.bind_eq_some_iff.mp e
    rw [R5ZZoneBTRun.front,localSuffix,Tree.cols,t,Option.getD_some,List.head?_drop,l];cases C <;> exact h

theorem Entry.skip (e : Entry R E F c z s t f) (l : Live s p) (a : InL X) (b : InL Y)
    (x : (localSuffix E c).cols = paintAll (c.num 0) p X.cols ++ cs)
    (y : (localSuffix F z).cols = paintAll (z.num 0) (f p) Y.cols ++ ds)
    (hx : 0 < X.cols.length) (hy : 0 < Y.cols.length) (ex : Exit p cs) (ey : Exit (f p) ds) :
    Entry R E F (past c X.cols.length) (past z Y.cols.length) (skip s X.cols.length) (skip t Y.cols.length) f ∧
    (localSuffix E (past c X.cols.length)).cols = cs ∧ (localSuffix F (past z Y.cols.length)).cols = ds := by
  have v : (localSuffix E (past c X.cols.length)).cols = cs := by
    rw [past_cols,x];simp [paintAll]
  have w : (localSuffix F (past z Y.cols.length)).cols = ds := by
    rw [past_cols,y];simp [paintAll]
  have j := (zone_lead b ((e.link.live l).lt.trans_eq e.new.symm) y hy le_rfl).1
  refine ⟨⟨e.bank.skip _ _,e.link.skip _ _,by simp [past_num,e.old,R5ZZoneBTRun.skip],
    by simp [past_num,e.new,R5ZZoneBTRun.skip],e.zero.append _,e.fix,p,l.append _,
    (zone_lead a (l.lt.trans_eq e.old.symm) x hx le_rfl).1,j,?_,?_⟩,v,w⟩
  · intro q h;exact (ex _ (v ▸ head_front h)).le
  intro i o q h path r
  exact (j.split _ _ path r).imp_right fun ⟨a,g,t⟩ => ⟨a,g,(ey _ (w ▸ head_front h)).trans_le t⟩
end R5ZRenameBTFull
