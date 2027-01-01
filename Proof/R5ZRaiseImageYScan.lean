import R5ZRaiseImageYRise
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseImageY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5ZZoneYRun R5ZYZone
open R5Z.Outer.Y (State initial hidden advance delta)
variable {s t : Expr} {i j k n m : ℕ} {g h : Addr} {u v x y d pre : Word} {ds : Blocks}

def Good (t : Expr) := ∀ ⦃j⦄, 2 < j → j < len t → (code t) second 1 j → (code t) second 2 j

theorem tail_scan (a : Above m u) (l : 0 < m) (b : Scan ⟨pre.reverse,m⟩ (u ++ v)) :
    Scan ⟨(pre ++ u).reverse,m⟩ v := by
  induction u generalizing pre with
  | nil => simpa using b
  | cons x u ih =>
    have k : hidden ⟨pre.reverse,m⟩ x := ⟨l,a _ List.mem_cons_self⟩
    have e : advance ⟨pre.reverse,m⟩ x = ⟨(pre ++ [x]).reverse,m⟩ := by simp [advance,k]
    rw [List.cons_append,scan_cons,e] at b
    simpa using ih (pre:=pre ++ [x]) (fun _ h => a _ (.tail _ h)) b.2

theorem next_clean (a : R5ZRaiseGridY.Clean t (fullHead pre).length)
    (b : (code t) second 2 (fullHead pre).length) (x : ℕ) :
    R5ZRaiseGridY.Clean t (fullHead (pre ++ [x])).length := by
  rw [show (fullHead (pre ++ [x])).length = (fullHead pre).length + 1 by simp [fullHead]]
  intro i j l r y p
  rcases (Nat.le_of_lt_succ r).eq_or_lt with rfl|r
  · exact b
  exact a l r (by omega) p

theorem scan_bit (b : Input t) (z : t.val = fullHead pre ++ u)
    (l : 4 ∈ pre) (k : 6 ∉ pre) (f : Above 6 u) (c : R5ZRaiseGridY.Clean t (fullHead pre).length)
    (a : Scan ⟨(fullHead pre).reverse,n⟩ u) (p : ∀ x ∈ u.head?, ¬ hidden ⟨(fullHead pre).reverse,n⟩ x)
    (r : (fullHead pre).length ≤ j) (w : j < len t) : (code t) second 1 j → (code t) second 2 j := by
  induction u using (measure List.length).wf.induction generalizing pre n with
  | h u ih =>
    cases u with
    | nil => rw [len,z,List.append_nil] at w;omega
    | cons x u =>
      have h := f x List.mem_cons_self
      obtain ⟨m,o,q,y,_⟩ := owner_data l (by omega : 4 < x)
      have e : delta ⟨(fullHead pre).reverse,n⟩ x = x-m := by
        rw [delta,if_neg (p _ rfl)];exact congrArg (x - ·) (owner_eq q)
      rw [scan_cons,e] at a
      by_cases eq : m+1 = x
      case neg =>
        have sec := c.keep b l (by omega : 4 < x) q (by omega) z
        rcases r.eq_or_lt with rfl|r
        · exact fun _ => sec
        have g : advance ⟨(fullHead pre).reverse,n⟩ x = ⟨(fullHead (pre ++ [x])).reverse,0⟩ := by
          rw [advance,if_neg (p _ rfl),e,if_neg (by omega)];simp [fullHead]
        rw [g] at a
        exact ih u (by change u.length < (x::u).length;simp) (by rw [z];simp [fullHead]) (List.mem_append_left _ l)
          (by simp [k,h.ne]) (fun _ m => f _ (.tail _ m)) (next_clean c sec x) a.2 (by simp [Outer.Y.hidden])
          (by simp [fullHead] at r ⊢;omega)
      subst x
      have m₀ : 7 ≤ m := by
        have : m ≠ 6 := fun y => k (y ▸ List.mem_reverse.mp (List.mem_of_find?_eq_some o))
        omega
      let v := u.takeWhile (· > m)
      let y := u.dropWhile (· > m)
      have g : v ++ y = u := List.takeWhile_append_dropWhile
      have hi : Above m v := above_take _ _
      have st : R5ZZoneYRun.Stop m y := stop_drop _ _
      rw [←g,←List.cons_append] at z f
      rw [above_append] at f
      rcases lt_or_ge j (fullHead pre ++ (m+1)::v).length with t₀|t₀
      · exact fun r' => (weak_cell b l m₀ q z hi r t₀ r').elim
      have eq : advance ⟨(fullHead pre).reverse,n⟩ (m+1) = ⟨(fullHead pre ++ [m+1]).reverse,m⟩ := by
        rw [advance,if_neg (p _ rfl),e];simp
      rw [eq,←g] at a
      have aa := tail_scan hi (by omega) a.2
      rw [List.append_assoc,List.singleton_append] at aa
      rw [←List.append_assoc] at z
      exact ih y (by change y.length < ((m+1)::u).length;have := congrArg List.length g;simp at this ⊢;omega)
        (pre:=pre ++ (m+1)::v) z (List.mem_append_left _ l)
        (fun i => (List.mem_append.mp i).elim k (fun y => (f.1 _ y).false)) f.2
        (c.after z (List.forall_mem_cons.mpr ⟨Nat.lt_succ_self _,hi⟩) st)
        aa (fun _ m u => (st _ m).not_gt u.2) t₀

theorem good_of_scan (b : Input t) (e : t.val = R5ZRaisedY.base u) (h : Above 6 u)
    (a : Scan initial u) : Good t := by
  intro j k l
  exact scan_bit (pre:=[4]) (n:=0) b e List.mem_cons_self (by decide) h
    (by intro i x l k;change i < 3 at k;omega) a (by simp [Outer.Y.hidden]) k l

theorem plain_zones {a : Zones} (b : Input t) (h : Good t) (z : t.val = fullHead pre ++ render a)
    (l : 4 ∈ pre) (f : Above 6 (render a)) (c : R5ZRaiseGridY.Clean t (fullHead pre).length)
    (p : Legal true (fullHead pre) a) : Legal false (fullHead pre) a ∧ OnlyLow a := by
  induction a generalizing pre with
  | nil => exact ⟨.nil _,by simp [OnlyLow]⟩
  | cons x a ih =>
    cases p with
    | @keep _ _ x m o w p =>
      rw [render_keep] at z f
      change m+2 < x at w
      have d := c.keep b l (by have := f x List.mem_cons_self;omega : 4 < x) o w z
      obtain ⟨r,y⟩ := ih (pre:=pre ++ [x]) (by rw [z];simp [fullHead]) (List.mem_append_left _ l)
        (fun _ h => f _ (.tail _ h)) (next_clean c d x) p
      exact ⟨.keep o (by change m+1 < x;omega) r,fun _ _ _ k => y _ _ _ (by simpa using k)⟩
    | @hole _ _ m ds v w o st p =>
      rw [render_hole] at z f
      rw [above_append] at f
      have e : ds = [] := by
        by_contra u
        obtain ⟨_,⟨r,d⟩,_⟩ := w.data
        rw [leading,if_neg u] at d o
        have y := f.1 (m+2) (by rw [d];simp)
        obtain ⟨n,g,q,_⟩ := owner_data l (by omega : 4 < m+2)
        obtain rfl := Option.some.inj (q.symm.trans o)
        rw [d,List.cons_append] at z
        obtain ⟨i,j,k,a,_,r⟩ := owner_at g (z:=[1,2]) z (by decide)
        have i₀ : 2 ≤ i := by
          by_contra! t₀
          have : num t.val i = 2 := by rw [show i=1 by omega,z];rfl
          omega
        have m₀ : (fullHead pre).length < len t := by rw [len,z];simp
        have pk := plus_two b i₀ k m₀ (by intro i y l;have := r _ y l;omega)
          (fun _ h a => c.clear b h a.lt le_rfl a) ((at_append z).trans (by rw [a]))
        exact lt_irrefl _ (pk.above (h (i₀.trans_lt k) m₀ pk.bit) (by decide))
      subst ds
      rw [←List.append_assoc] at z
      obtain ⟨q,r⟩ := ih (pre:=pre ++ emit (.hole m [] v)) z (List.mem_append_left _ l)
        f.2 (c.after z w.data.1 st) p
      refine ⟨.hole ⟨w.pieces,fun _ => rfl,w.point,w.live⟩ o st q,?_⟩
      intro i ds y mem
      rcases List.mem_cons.mp mem with eq|mem
      · cases eq;rfl
      exact r i ds y mem

theorem no_children (i : Internal (4 :: u)) (e : t.val = R5ZRaisedY.base u) (h : Above 6 u)
    (q : Good t) : Scan initial u ∧ OnlyLow (atHead true (4 :: u)) ∧
      atHead true (4 :: u) = atHead false (4 :: u) := by
  obtain ⟨a,y,z,g⟩ := actual i true
  obtain rfl := (List.cons.inj g).2
  obtain ⟨f,r⟩ := plain_zones (pre:=[4]) (input_raw e i.1) q e List.mem_cons_self h
    (by intro i x l k;change i < 3 at k;omega) z
  refine ⟨scanned z f h (n:=0) (by simp [Outer.Y.hidden]),?_,?_⟩
  · rw [y];exact fun _ _ _ k => r _ _ _ (by simpa [R5ZZoneYRun.front] using k)
  rw [y,at_four];exact congrArg R5ZZoneYRun.front (f.scan le_rfl).symm
end R5ZRaiseImageY
