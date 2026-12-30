import R5Powers
/-! 沿局部序的下降边追溯 H 连通前缀，得到可追加的同根双头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Eps
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Series.Figure (raw)
open R5Series.Figure.Gate (Short)
open R5Global.Level (Slice)
open R5Global.Exponents (Shift)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (H)
open Powers (Space)
variable {K x a i n : ℕ} {A B : Table} {g : Addr} {v : GeneratedExpr} {z : Cut}

def Deep (w : List ℕ) := Figure.Gate.Zero.Clean w ∧ 3 ∉ w.drop 3
instance (w : List ℕ) : Decidable (Deep w) := by unfold Deep;infer_instance

def Rich (A : Table) (i : ℕ) := ∃ g j, 2 ≤ j ∧ A g j i ∧ (2 < j ∨ G < g)

def Connected (A : Table) (x : ℕ) := ∀ i, 2 < i → i < x → Rich A i

theorem rich_same (b : ∀ {g j}, A g j i ↔ B g j i) : Rich A i → Rich B i := by
  rintro ⟨g,j,h,m,d⟩;exact ⟨_,_,h,b.mp m,d⟩

theorem connected (s : Slice K (board v)) (c : Deep v.val.val) : Connected (board v) (board v).n := by
  intro i l w
  let u : GeneratedExpr := ⟨_,v.property.take (i+1)⟩
  have h : board u = (board v).take (i+1) := code_take _ _
  have d : Slice K (board u) := by rw [h];exact Shift.cut s (by omega)
  have b := Figure.Gate.Zero.linked s c.1 l w
  have t : board u G 2 i := by rw [h];exact take_bit.mpr ⟨Nat.lt_succ_self _,b⟩
  obtain ⟨g,a,p⟩ := (split_last (board u) i).resolve_left fun r => r t
  have j := (d.cross (by decide : 0 < 1)).active p le_rfl t
  apply rich_same (A:=board u) (by rw [h];exact take_same _ _ (Nat.lt_succ_self i))
  refine ⟨_,_,j,p.bit,?_⟩
  rcases j.eq_or_lt with rfl|j
  · right;apply (minG p.bit).lt_of_ne;intro k;subst g
    have q : (board u).n = i+1 := by rw [h,take_n,min_eq_left w]
    have e := Figure.Affine.base (s:=u.val) ((code_n _).symm.trans q) (by decide) p
    rw [Figure.Gate.top_two d.attached (by omega)] at e
    have e' : Figure.Affine.num v.val.val i = 3 := (Figure.Affine.num_take _ (Nat.lt_succ_self i)).symm.trans e
    have b' : i < v.val.val.length := w.trans_eq (code_n _)
    apply c.2
    apply List.mem_iff_getElem.mpr
    refine ⟨i-3,by rw [List.length_drop];omega,?_⟩
    simp only [List.getElem_drop,show 3+(i-3)=i by omega]
    rw [Figure.Affine.num,List.getElem?_eq_getElem b',Option.getD_some] at e';exact e'
  exact .inl j

open Figure.Gate.Fall (Over)

theorem grow (c : Over K A B) (z : Connected B B.n) (e : Rich A B.n) : Space K B := by
  induction A using Table.wellFounded.transGen.induction with
  | h A ih =>
    obtain ⟨g,i,l,b,v⟩ := e
    obtain ⟨h,a,p⟩ := (split_last A B.n).resolve_left (fun d => d b)
    have u := (c.slice.cross (by decide : 0 < 1)).active p l b
    rcases u.eq_or_lt with rfl|u
    · have m : H ≤ h := by
        by_contra! f
        obtain rfl := (Grid.dichotomy (c.slice.cross (by decide)) p.left.le p.bit f.le).resolve_right f.ne
        obtain rfl := (minG b).antisymm (p.high b).1
        exact v.elim (fun o => o.not_ge ((p.high b).2 rfl)) (lt_irrefl _)
      rcases m.eq_or_lt with rfl|m
      · have w : p.down G 2 B.n := p.edge_iff.mpr ⟨Loc.of_bit
          ((c.slice.attached le_rfl (by decide) le_rfl (p.left.trans p.bound)).mpr ⟨rfl,rfl⟩),Grid.GH⟩
        obtain ⟨h,a,q⟩ := (split_last p.down B.n).resolve_left (fun d => d w)
        have d := c.lower p le_rfl
        have r := (d.slice.cross (by decide : 0 < 1)).active q le_rfl w
        rcases r.eq_or_lt with rfl|r
        · refine ⟨_,c,.of_basic ⟨p,le_rfl,w,?_⟩ (c.slice.cross (by decide))⟩
          intro g j b m
          have l := ((p.right_iff b).mp m).2
          have g0 := (Grid.dichotomy (d.slice.cross (by decide)) p.left.le m l.le).resolve_right l.ne
          have h0 := (Grid.dichotomy (d.slice.cross (by decide)) p.left.le q.bit
            ((p.right_iff le_rfl).mp q.bit).2.le).resolve_right ((p.right_iff le_rfl).mp q.bit).2.ne
          exact ⟨g0,(q.high m).2 (g0.trans h0.symm)⟩
        obtain ⟨j,k,f,t,o⟩ := z _ r q.left
        have y := (d.same q.left).mp t
        exact ih _ ((q.desc d.size).trans (p.desc c.size)) (d.lower q r.le)
          ⟨_,_,f,(q.left_iff (Table.lt y)).mpr y,o⟩
      exact ih _ (p.desc c.size) (c.lower p le_rfl)
        ⟨_,_,le_rfl,p.edge_iff.mpr ⟨Loc.head _ _ _,m⟩,.inr Grid.GH⟩
    obtain ⟨j,k,f,t,o⟩ := z _ u p.left
    have y := (c.same p.left).mp t
    exact ih _ (p.desc c.size) (c.lower p u.le) ⟨_,_,f,(p.left_iff (Table.lt y)).mpr y,o⟩

theorem longer (v : Slice K A) (w : B.n < A.n) (e : A.take B.n = B)
    (z : Connected B B.n) (b : Rich A B.n) : Space K B := by
  have t : 2 < B.n := by obtain ⟨_,_,l,u,_⟩ := b;exact l.trans_lt (Table.lt u)
  exact grow ⟨Shift.cut v (by omega : 2 ≤ B.n+1),by rw [take_n,min_eq_left w],
    by rw [take_take _ (Nat.le_succ _),e]⟩ z (rich_same (take_same _ _ (Nat.lt_succ_self _)).symm b)

theorem enter (c : Slice K A) (w : A.n = x+1) (p : A.Peak x g a) (l : 2 ≤ a)
    (b : Linked B 2 B.n) (z : Connected B B.n) (e : (term p n).take B.n = B) (y : x < B.n) : Space K B := by
  have k : B.n ≤ (term p n).n := by have t := congrArg Table.n e;rw [take_n] at t;omega
  have h := p.left
  have d : B.n < (term p (n+1)).n := k.trans_lt (by rw [term_n,term_n];exact border_strict h (Nat.lt_succ_self _))
  have r : (term p (n+1)).take B.n = B := by
    rw [← term_head p n,take_take _ (by rwa [term_n] at k)] at e;exact e
  apply longer (Shift.term_slice c w p l _) d r z
  rcases l.eq_or_lt with rfl|l
  · let i := B.n-(x-2)
    have hi : 2 < i := by unfold i;omega
    have ib : i < B.n := by unfold i;omega
    have t := b hi ib
    rw [← e] at t
    have m := (periodic p n).carry (ib.trans_le k) (take_bit.mp t).2
    rw [push_right hi.le,push_at,Nat.add_sub_of_le h.le,show i+(x-2)=B.n by unfold i;omega] at m
    exact ⟨_,_,h.le,m,.inl h⟩
  have bound := d.trans_eq (term_n p _)
  obtain ⟨i,j,t,u,m,q⟩ := slots_range h (h.trans y).le bound
  obtain ⟨g,k,f,v,o⟩ := z i (l.trans_le t) (u.trans y)
  rw [← e] at v
  have b := (p.down_same u).mpr ((term_pre p n u).mp (take_bit.mp v).2)
  have h0 := (tiles p (n+1)).block j m
  rw [term];apply rich_same (take_same _ _ bound).symm
  rw [q,← push_right t]
  rcases lt_or_ge k a with ek|ek
  · exact ⟨_,_,f,(h0.early (Nat.lt_succ_of_lt u) ek).mpr b,o⟩
  have w' := h0.carry (Nat.lt_succ_of_lt u) b
  have z' := l.trans_le ek
  rw [push_right ek] at w'
  exact ⟨_,_,by omega,w',.inl (by omega)⟩
theorem trace (q : Short K (raw v z)) (b : Linked (board v) 2 (board v).n)
    (con : Connected (board v) (board v).n) (c : Slice K A) (l : R z ≤ wt 2 A) : A.take (board v).n = board v ∨ Space K (board v) := by
  induction A using (wf 2).induction with
  | h A ih =>
    rcases l.eq_or_lt with e|l
    · obtain ⟨u,rfl⟩ := c.real
      obtain rfl := Figure.Gate.Zero.identified c q.1 e.symm;exact .inl (take_long le_rfl)
    obtain ⟨T,k,r⟩ : ∃ T, Edge 2 T A ∧ R z ≤ wt 2 T := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    have d : Slice K T := by
      cases k with
      | take _ h => exact Shift.cut c h
      | copy w p s a b => rw [term_eq p a b];exact Shift.term_slice c w p s _
    rcases ih T k d r with e|e
    · cases k with
      | take w h =>
        have m := congrArg Table.n e;rw [take_n,take_n] at m
        rw [take_take _ (by omega)] at e;exact .inl e
      | copy w p s a g =>
        rw [term_eq p a g] at e
        rcases le_or_gt (board v).n _ with t|t
        · rw [term_cut _ _ t] at e;exact .inl e
        exact .inr (enter c w p s b con e t)
    exact .inr e

theorem weak (q : Short K (raw v z)) (b : Deep v.val.val) : Space K (board v) := by
  obtain ⟨_,_,y,x,a,h⟩ := Figure.Gate.cofinal ((Figure.Nest.rank_lt _ _).mpr q.2)
  have m := Figure.Gate.Zero.eq_level a.shape
  have c : Slice K (board y) := ⟨⟨_,rfl⟩,m.base,m.attached⟩
  have z' := connected (Figure.Gate.Zero.slice q).1 b
  rcases trace q ((Figure.Gate.Zero.clean_iff q).mp b.1) z' c (h.le.trans_eq m.fixed.eq.symm) with e|e
  · have l : (board v).n < (board y).n := by
      by_contra! g
      rw [take_long g] at e
      exact h.ne (((Figure.Gate.Zero.slice q).2.1.symm.trans (congrArg (wt 2) e.symm)).trans m.fixed.eq)
    refine longer c l e z' ?_
    have d := (Figure.Gate.Zero.slice q).2.2
    rcases (show 3 ≤ (board v).n from d).eq_or_lt with f|f
    · rw [← f]
      have s : board y H 2 3 := by
        rw [← take_same _ _ (by decide : 3 < 5),a.shape.beginY,← take_same _ _ (by decide : 3 < 4),begin4 (by omega)]
        exact Table.lower (y_high (by omega : 1 ≤ K+2)).bit (Loc.head _ _ _)
          ((bare_mono 2).monotone (Nat.zero_le _))
      exact ⟨_,_,le_rfl,s,.inr Grid.GH⟩
    rw [a.shape.len] at l
    obtain ⟨_,_,t,_⟩ := a.shape.atCol (by omega : 2 ≤ (board v).n-2) (by omega)
    rw [← Nat.sub_add_cancel d.le]
    exact ⟨_,_,t.root,t.high,.inr Grid.GH⟩
  exact e

end R5Global.Layers.Eps
