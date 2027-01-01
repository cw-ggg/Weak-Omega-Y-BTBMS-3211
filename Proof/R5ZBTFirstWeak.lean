import R5ZBTFirstPiece
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

/-! 沿用 R5ZBTMaterialWeak、R5ZBTMaterialAttain 的分片归纳，强化归纳结论为最大材料的原生性。 -/
variable {s : Stack} {m : Mark} {bs es ts : List Column}
theorem zone_native (u : Supplied d) (pre : paintAll r p x.val.val.cols = bs ++ bare p :: cs)
    (l : p < r) (w : best d = material (r+bs.length) (.node (cs ++ ts)))
    (exit : ts = [] ∨ ∃ c ys, ts = c::ys ∧ stays p c = false) : Native (best d) := by
  obtain ⟨a,k,_,t,e,f⟩ := component l pre
  rw [e,List.append_assoc] at w
  have low : t ++ ts = [] ∨ ∃ c ds, t ++ ts = c::ds ∧ stays (r+bs.length) c = false := by
    rcases f with rfl|⟨z,rfl⟩
    · rw [List.nil_append]
      rcases exit with rfl|⟨c,ds,rfl,h⟩
      · exact .inl rfl
      refine .inr ⟨c,ds,rfl,?_⟩
      cases c with
      | nil => rfl
      | cons e =>
        change decide (p ≤ e.1) = false at h
        exact decide_eq_false (show ¬ r+bs.length ≤ e.1 by simp at h;omega)
    exact .inr ⟨bare p,_,rfl,decide_eq_false (by omega : ¬ r+bs.length ≤ p)⟩
  obtain ⟨a',b'⟩ := piece_bounds k low
  exact piece_native u k (a'.trans_eq w.symm) (w.trans_le b')

theorem zone_best (u : Supplied d) (h : Context d s (bare p :: cs))
    (mem : value (s.length+1) p cs ∈ names d) (g : m ∈ visits n (.node (bare p :: cs)))
    (w : (m.extend s).pays = true) (b : best d = (m.extend s).value) :
    Native (best d) ∨ ∃ a ∈ visits n (.node (cs.dropWhile (stays p))),
      m = a.extend ((bare p :: segment p cs).map R5ZSupportBT.whole) := by
  cases n with
  | zero => contradiction
  | succ n =>
    have ne : cs ≠ [] := by
      intro e;subst cs
      obtain ⟨bs,c,t,q,l⟩ := visit_iff.mp g
      cases bs with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj q
        obtain ⟨es,i,G,t',a,e,j,_⟩ := l.resolve_right (by simp)
        have m' : (i,G) ∈ bare p := by rw [e];simp
        exact visit_nonempty j (Prod.mk.inj (List.mem_singleton.mp m')).2
      | cons => simp [Tree.cols] at q
    have site : Mark.mk s (bare p) (.node cs) ∈ visits (mu d+1) d := by
      have l := h 1 _ (visit_iff.mpr ⟨[],_,_,rfl,.inr ⟨ne,rfl⟩⟩)
      simpa only [Mark.extend,List.map_nil,List.append_nil] using l
    obtain ⟨_,_,_,adm⟩ := R5ZPaste.supplied_iff.mp u
    obtain ⟨l,f⟩ := bare_past adm site
    obtain ⟨x,r⟩ := standard u _ mem
    rw [r] at f
    obtain ⟨bs,c,t,q,k⟩ := visit_iff.mp g
    let ds := cs.dropWhile (stays p)
    have eq : (bare p :: segment p cs) ++ ds = bs ++ c::t := by
      rw [List.cons_append,segment,List.takeWhile_append_dropWhile];exact q
    rcases List.append_eq_append_iff.mp eq with ⟨es,e,z⟩|⟨es,e,z⟩
    · right;subst bs
      rcases k with ⟨a,i,G,ts,j,v,y,rfl⟩|⟨ne',rfl⟩
      · exact ⟨j.extend (es.map R5ZSupportBT.whole ++ [active a i]),visit_iff.mpr
          ⟨es,_,_,z,.inl ⟨_,_,_,_,_,v,y,rfl⟩⟩,by simp [Mark.extend,List.append_assoc]⟩
      exact ⟨⟨es.map R5ZSupportBT.whole,c,.node t⟩,visit_iff.mpr ⟨es,_,_,z,.inr ⟨ne',rfl⟩⟩,
        by simp [Mark.extend]⟩
    cases es with
    | nil =>
      rw [List.append_nil] at e;rw [e]
      right
      rcases k with ⟨a,i,G,ts,j,v,y,rfl⟩|⟨ne',rfl⟩
      · exact ⟨j.extend [active a i],visit_iff.mpr ⟨[],_,_,z.symm,.inl ⟨_,_,_,_,_,v,y,rfl⟩⟩,by simp [Mark.extend,List.append_assoc]⟩
      exact ⟨⟨[],c,.node t⟩,visit_iff.mpr ⟨[],_,_,z.symm,.inr ⟨ne',rfl⟩⟩,by simp [Mark.extend]⟩
    | cons a es =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj z
      rw [e] at f
      obtain ⟨rfl,rfl⟩ := on_zone f k w
      rw [Mark.value,Mark.extend,List.length_append,List.length_map,show s.length+bs.length+1 =
        s.length+1+bs.length by omega] at b
      left;apply zone_native u f l b
      cases g : ds with
      | nil => exact .inl rfl
      | cons a es =>
        right;refine ⟨a,es,rfl,?_⟩
        have t := List.head?_dropWhile_not (p:=stays p) (l:=cs)
        rw [show cs.dropWhile (stays p) = _ from g] at t;exact t
theorem scan_best (u : Supplied d) (h : Context d s cs)
    (mem : ∀ v ∈ scan (s.length+1) cs, v ∈ names d) (g : m ∈ visits n (.node cs))
    (w : (m.extend s).pays = true) (b : best d = (m.extend s).value) (a : m.current = bare p) :
    Native (best d) := by
  induction cs using (measure mass).wf.induction generalizing s n m with
  | h cs ih =>
    rw [unfold_scan] at mem
    cases cs with
    | nil => exact (visit_nonempty g rfl).elim
    | cons c cs =>
      rw [R5ZBTZone.step] at mem
      cases e : port c with
      | some q =>
        rw [e] at mem;obtain rfl := port_iff.mp e
        rcases zone_best u h (mem _ (.head _)) g w b with x|⟨t,k,rfl⟩
        · exact x
        let ds := bare q :: segment q cs
        have eq : ds ++ cs.dropWhile (stays q) = bare q :: cs := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← eq] at h
        refine ih _ ?_ h.tail ?_ k ?_ ?_ a
        · have v := rest_lt (bare q) cs
          have l := segment_mass q cs;change mass _ < mass _;omega
        · rw [List.length_append,List.length_map,show s.length+ds.length+1 =
            s.length+1+1+(segment q cs).length by simp [ds];omega]
          exact fun v m => mem v (.tail _ m)
        · simpa only [Mark.extend,List.append_assoc,List.map_singleton] using w
        simpa only [Mark.extend,List.append_assoc,List.map_singleton] using b
      | none =>
        rw [e] at mem
        cases n with
        | zero => contradiction
        | succ n =>
          obtain ⟨bs,d',t,r,k⟩ := visit_iff.mp g
          rw [Tree.cols] at r
          cases bs with
          | nil =>
            obtain ⟨rfl,rfl⟩ := List.cons.inj r
            rcases k with ⟨es,q,G,ts,j,f,z,rfl⟩|⟨_,rfl⟩
            · have mm : (q,G) ∈ c := by rw [f];simp
              refine ih (n:=n) (m:=j) _ (inner_lt mm cs) (h.inner f) ?_ ?_ ?_ ?_ a
              · rw [List.length_append,List.length_singleton]
                exact fun v m => mem v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,mm,m⟩))
              · cases G;exact z
              · simpa only [Mark.extend,List.append_assoc,List.map_nil,List.nil_append] using w
              simpa only [Mark.extend,List.append_assoc,List.map_nil,List.nil_append] using b
            have t := e.symm.trans (port_iff.mpr a);contradiction
          | cons x bs =>
            obtain ⟨rfl,k'⟩ := List.cons.inj r
            have t' : ∃ t ∈ visits (n+1) (.node cs), m = t.extend [R5ZSupportBT.whole c] := by
              rcases k with ⟨es,q,G,ts,j,f,z,rfl⟩|⟨ne,rfl⟩
              · exact ⟨j.extend (bs.map R5ZSupportBT.whole ++ [active es q]),visit_iff.mpr
                  ⟨_,_,_,k',.inl ⟨_,_,_,_,_,f,z,rfl⟩⟩,rfl⟩
              exact ⟨⟨bs.map R5ZSupportBT.whole,d',.node t⟩,visit_iff.mpr ⟨_,_,_,k',.inr ⟨ne,rfl⟩⟩,rfl⟩
            obtain ⟨t',l,rfl⟩ := t'
            refine ih _ (rest_lt c cs) (Context.tail (ds:=[c]) h) ?_ l ?_ ?_ a
            · rw [List.length_append,List.length_map,List.length_singleton]
              exact fun v m => mem v (List.mem_append_right _ m)
            · simpa only [Mark.extend,List.append_assoc,List.map_singleton] using w
            simpa only [Mark.extend,List.append_assoc,List.map_singleton] using b

theorem weak_best (u : Supplied d) (g : m ∈ visits (mu d+1) d)
    (w : m.pays = true) (b : best d = m.value) (a : m.current = bare p) : Native (best d) := by
  have k : Tree.node d.cols = d := by cases d;rfl
  apply scan_best (s:=[]) (m:=m) (cs:=d.cols) (n:=mu d+1) u _ _ _ w b a
  · intro i m r;rw [k] at r;exact fuel_enough (Nat.lt_succ_self _) r
  · rw [names,unfold_scan 0];exact fun _ h => h
  rw [k];exact g
end R5ZBTFirst
