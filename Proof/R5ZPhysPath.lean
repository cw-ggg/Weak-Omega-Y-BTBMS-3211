import R5ZPhysNative

/-! 实际等额命中插回发送链。全用原版在栈上解析的号码。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT Relation

variable {E : Forest} {c o : ColAddr} {k p a b : ℕ} {W : List Key}

def FEdge (E : Forest) (c : ColAddr) (W : List Key) (a b : ℕ) :=
  ∃ o, c.resolve 0 a = some o ∧ f (row E o) W = some b

abbrev FPath (E : Forest) (c : ColAddr) (W : List Key) := ReflTransGen (FEdge E c W)

abbrev GPath (E : Forest) (c : ColAddr) (W : List Key) := Path E (actualKeys E) c (W.map (↑))

theorem read_g (E : Forest) (c : ColAddr) (W : List Key) :
    g (row E c) W = (parents E c)[pos (row E c) W]? := by
  rw [g,rest,List.head?_drop,row,priceRow,List.getElem?_map]
  rw [parents,List.getElem?_map,Option.map_map];rfl

theorem read_edge (E : Forest) (c : ColAddr) (W : List Key) (a b : ℕ) :
    Edge E (actualKeys E) c (W.map (↑)) a b ↔
    ∃ o, c.resolve 0 a = some o ∧ g (row E o) W = some b := by
  simp only [Edge,Scan.resp_eq_parents,scan_eq,read_g]

theorem read_f (E : Forest) (c : ColAddr) (W : List Key) :
    f (row E c) W = if hit (row E c) W then
      (parents E c)[pos (row E c) W - 1]? else g (row E c) W := by
  rw [f]
  split
  · rw [row,priceRow,List.getElem?_map,parents,List.getElem?_map,Option.map_map];rfl
  · rfl

theorem parent_lt (v : CondV E) (h : (parents E c)[k]? = some p) : p < c.num 0 := by
  rw [parents_getElem?] at h
  obtain ⟨⟨x,H⟩,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  exact parent_lt_num_of_condV v hx

theorem FEdge.lt (v : CondV E) (e : FEdge E c W a b) : b < a := by
  obtain ⟨o,r,h⟩ := e
  rw [read_f,read_g] at h
  rw [← ColAddr.resolve_num r]
  split at h <;> exact parent_lt v h

theorem fle (v : CondV E) (path : FPath E c W a b) : b ≤ a := by
  induction path with
  | refl => exact le_rfl
  | tail _ e ih => exact (FEdge.lt v e).le.trans ih

theorem f_stack (v : CondV E) (r : c.resolve 0 p = some o) (lt : a < p) :
    FPath E c W a b ↔ FPath E o W a b := by
  have aux : ∀ {x y : ColAddr}, (∀ i < p, x.resolve 0 i = y.resolve 0 i) →
      ∀ {u}, u < p → FPath E x W u b → FPath E y W u b := by
    intro x y eq u hu z
    revert hu
    induction z using ReflTransGen.head_induction_on with
    | refl => exact fun _ => .refl
    | @head u w e _ ih =>
      intro hl
      refine .head ?_ (ih ((FEdge.lt v e).trans hl))
      unfold FEdge at *
      rwa [← eq u hl]
  exact ⟨aux (fun _ i => (ColAddr.resolve_of_resolve_lt r i).symm) lt,
    aux (fun _ i => ColAddr.resolve_of_resolve_lt r i) lt⟩

theorem f_suffix (v : CondV E) (u : FPath E c W a b) (t : FPath E c W a p)
    (pb : p ≤ b) : FPath E c W b p := by
  induction u with
  | refl => exact t
  | @tail x y _ e ih =>
    have l := FEdge.lt v e
    rcases (ih (pb.trans l.le)).cases_head with eq|⟨z,g,t⟩
    · omega
    obtain ⟨o,r,h⟩ := e
    obtain ⟨s,h',g'⟩ := g
    obtain rfl := Option.some.inj (r.symm.trans h')
    obtain rfl := Option.some.inj (h.symm.trans g')
    exact t

theorem hit_start (ne : W ≠ []) (he : hit (row E o) W) :
    0 < pos (row E o) W ∧ pos (row E o) W ≤ (parents E o).length ∧
    f (row E o) W = some (cutStart E o (pos (row E o) W)) := by
  have i : pos (row E o) W ≤ (parents E o).length := by
    have h := cursor_le_length (keys (row E o)) W
    simpa [keys,row,priceRow,raw,pos,parents] using h
  have nz : pos (row E o) W ≠ 0 := by
    intro h
    rw [hit,h] at he
    exact ne he.symm
  refine ⟨Nat.pos_of_ne_zero nz,i,?_⟩
  rw [read_f,if_pos he,cutStart,if_neg nz,List.getElem?_eq_getElem (by omega)]
  rfl

/-- 严格路径的每条边都在实际等额路径上。细分经过更早的实列，根号严格下降。 -/
theorem g_refines (h : InL E) (ne : W ≠ [])
    (edge : Edge E (actualKeys E) c (W.map (↑)) a b) : FPath E c W a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    obtain ⟨o,r,g⟩ := (read_edge _ _ _ _ _).mp edge
    by_cases e : hit (row E o) W
    · obtain ⟨_,_,hf⟩ := hit_start ne e
      have lt := FEdge.lt h.1 (c := c) (a := a) (W := W) ⟨o,r,hf⟩
      rw [read_g] at g
      have mem := mem_colAddrs_of_parents g
      have path := h.2.2.2.1 o mem _ _ g
      have q : query E o (pos (row E o) W) = W := e
      rw [query_eq,q] at path
      have path' : GPath E c W (cutStart E o (pos (row E o) W)) b :=
        (path_congr_stack h.1 (fun _ i => ColAddr.resolve_of_resolve_lt r i) lt).mp path
      have aux : ∀ {x y}, x < a → GPath E c W x y → FPath E c W x y := by
        intro x y l t
        induction t with
        | refl => exact .refl
        | tail p u m => exact m.trans (ih _ (lt_of_le_of_lt (path_le h.1 p) l) u)
      exact .head ⟨o,r,hf⟩ (aux lt path')
    · exact .single ⟨o,r,by rw [read_f,if_neg e];exact g⟩

theorem g_subpath (h : InL E) (ne : W ≠ []) (t : GPath E c W a b) : FPath E c W a b := by
  induction t with
  | refl => exact .refl
  | tail _ u m => exact m.trans (g_refines h ne u)

theorem to_along (path : Along E c k p) (w : query E c k = W) :
    GPath E c W (cutStart E c k) p := by
  unfold Along at path
  rwa [query_eq,w] at path

theorem of_along (w : query E c k = W) (path : GPath E c W (cutStart E c k) p) :
    Along E c k p := by
  rw [Along,query_eq,w];exact path

end R5Z.Phys
