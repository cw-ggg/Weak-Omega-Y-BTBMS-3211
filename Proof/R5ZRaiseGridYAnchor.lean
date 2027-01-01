import R5ZRaiseGridYSiblings
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
variable {s t : Expr} {i j x a m : ℕ} {g : Addr} {pre v w u : Word}

theorem bad_one (h : Input t) (p : (code t).Peak x second 1) (c : (code t).Child a x) :
    num t.val x = num t.val a + 2 := by
  have k : x < len t := p.bound.trans_eq (code_n _)
  let s := Dynamics.take t (x+1)
  have e : Same (code s) (code t) (x+1) := by unfold s;rw [code_take];exact take_same _ _
  have w : len s = x+1 := List.length_take.trans (min_eq_left k)
  have z := p.left
  have root : (code t).Child 0 1 := ⟨touch ((h.strong.pre (by decide : 1 < 2)).mpr (base_peak 0).bit),
    fun y b => by have := b.lt;omega⟩
  have f := bad_digit w (h.strong.take (by omega) k) (p.transport (e.symm (Nat.lt_succ_self _)))
    (c.change e (Nat.lt_succ_self _)) (root.change e (by omega))
  rw [same_num e w.ge k (Nat.lt_succ_self _),same_num e w.ge k (Nat.lt_succ_of_lt c.path.lt),
    same_num e w.ge k (by omega : 1 < x+1),same_num e w.ge k (by omega : 0 < x+1)] at f
  obtain ⟨_,r⟩ := h.strong.start
  rw [show num t.val 1 = 2 by rw [r];rfl,show num t.val 0 = 1 by rw [r];rfl] at f;omega

def Clean (t : Expr) (j : ℕ) := ∀ ⦃i x⦄, 2 < i → i < j → j ≤ x →
    (code t).Touch i x → (code t) second 2 i

theorem Clean.clear (b : Input t) (f : Clean t j) : Clear t j := by
  intro i x l k n r
  rcases (show 2 ≤ i from l).eq_or_lt with rfl|y
  · exact (slot_four b.strong b.first).1
  exact Table.trans (slot_four b.strong b.first).1 (f y k n r)

theorem Clean.keep (b : Input t) (f : Clean t (fullHead pre).length)
    (h : 4 ∈ pre) (a : 4 < x) (o : owner (fullHead pre) x = some m) (l : m+2 < x)
    (e : t.val = fullHead pre ++ x :: v) : (code t) second 2 (fullHead pre).length := by
  obtain ⟨n,g,y,_⟩ := owner_data h a
  obtain rfl := Option.some.inj (y.symm.trans o)
  have z : 1 < (fullHead pre).length := by simp [fullHead]
  have sec := clear_high b.strong (f.clear b) z (skipped g (z:=[1,2]) e (by decide) (by omega))
  by_contra k
  have low : ∀ ⦃i g⦄, 2 ≤ i → (code t) g i (fullHead pre).length → g = G := by
    intro i g y u
    rcases (minG u).eq_or_lt with rfl|r
    · rfl
    have j := above_min b.strong.toThin u r
    rcases y.eq_or_lt with rfl|y
    · exact (k (lower u (Loc.of_bit (slot_four b.strong b.first).1) j)).elim
    exact (k (Table.trans (f y (lt u) le_rfl (touch u)) u j)).elim
  have p : (code t).Peak (fullHead pre).length second 1 := by
    refine ⟨sec,?_⟩
    intro g i v
    rcases lt_or_ge i 2 with r|r
    · rcases early b r v with rfl|rfl
      · exact ⟨gap.le,fun _ => by omega⟩
      exact ⟨le_rfl,fun _ => by omega⟩
    exact ⟨(low r v).le.trans gap.le,fun eq => (gap.ne ((low r v).symm.trans eq)).elim⟩
  obtain ⟨j,_,k',d,_,r⟩ := owner_at g (z:=[1,2]) e (by decide)
  have ht : (fullHead pre).length < len t := by rw [len,e];simp
  have eq := at_append e
  have c : (code t).Child j (fullHead pre).length := by
    refine ⟨under_digits k' ht ?_,?_⟩
    · intro i b h
      rcases h.eq_or_lt with rfl|h
      · omega
      have := r _ b h;omega
    intro i b u;have := r _ b u.lt;have := larger u;omega
  have := bad_one b p c;omega

theorem Clean.after (f : Clean t pre.length) (eq : t.val = pre ++ u ++ v)
    (b : Above m u) (k : R5ZZoneYRun.Stop m v) : Clean t (pre ++ u).length := by
  intro i x l a r h
  rcases lt_or_ge i pre.length with z|z
  · exact f l z (by rw [List.length_append] at r;omega) h
  have y : m < num t.val i := by
    rw [eq,num,List.getElem?_append_left a,List.getElem?_append_right z,
      List.getElem?_eq_getElem (by rw [List.length_append] at a;omega)]
    exact b _ (List.getElem_mem _)
  have j := larger ((code_order t).interval h a r)
  cases v with
  | nil => have := h.bound;rw [code_n,len,eq,List.append_nil] at this;omega
  | cons => rw [at_append eq] at j;have := k _ rfl;omega

theorem weak_cell (b : Input t) (h : 4 ∈ pre) (l : 7 ≤ m)
    (o : owner (fullHead pre) (m+1) = some m) (e : t.val = fullHead pre ++ ((m+1) :: u ++ v))
    (hi : Above m u) (y : (fullHead pre).length ≤ j) (r : j < (fullHead pre ++ (m+1) :: u).length) :
    ¬ (code t) second 1 j := by
  obtain ⟨n,g,d,_⟩ := owner_data h (by omega : 4 < m+1)
  obtain rfl := Option.some.inj (d.symm.trans o)
  rw [List.cons_append] at e
  obtain ⟨a,p,k,f,_,q⟩ := owner_at g (z:=[1,2]) e (by decide)
  have w : j < len t := by rw [len,e,←List.cons_append,←List.append_assoc,List.length_append];omega
  have pe := weak_peak k (y.trans_lt w) (fun i _ z => by rw [f];exact q _ ‹_› z)
    ((at_append e).trans (by rw [f])) b.strong.toThin p
  have m' : (code t).Touch a j := by
    apply under_digits (k.trans_le y) w
    intro i c d
    rw [f];rcases lt_or_ge i (fullHead pre).length with z|z
    · exact q _ c z
    rw [e,←List.cons_append,←List.append_assoc,num,List.getElem?_append_left (d.trans_lt r),
      List.getElem?_append_right z,List.getElem?_eq_getElem (by rw [List.length_append] at r;omega)]
    exact (show Above n ((n+1)::u) from List.forall_mem_cons.mpr ⟨by omega,hi⟩) _ (List.getElem_mem _)
  intro x
  exact gap.not_ge (pe.high ((weak_back b.strong pe p y m' (by simp [fullHead] : 1 < (fullHead pre).length)).mpr x)).1

theorem Trace.second {o : Books} (b : Input t) (p : Trace o (fullHead pre) w v)
    (h : 4 ∈ pre) (hi : Above 4 v) (f : Clean t (fullHead pre).length)
    (e : t.val = fullHead pre ++ v) (k : (fullHead pre).length ≤ j) (l : j < len t) :
    (code t) Letter.second 1 j → (code t) Letter.second 2 j := by
  generalize eq : fullHead pre = a at p
  have same : Agree a (fullHead pre) w := by rw [eq];exact fun _ _ _ _ => rfl
  clear eq
  induction p generalizing pre with
  | done => rw [len,e,List.append_nil] at l;omega
  | @keep a i m w v o r _ ih =>
    have g := f.keep b h (hi _ List.mem_cons_self) ((same _ rfl _ le_rfl).symm.trans o) r e
    rcases k.eq_or_lt with rfl|k
    · exact fun _ => g
    have z : (fullHead (pre ++ [i])).length = (fullHead pre).length+1 := by simp [fullHead]
    apply ih (List.mem_append_left _ h) (fun _ m => hi _ (.tail _ m)) _ (by rw [e];simp [fullHead]) (by rw [z];exact k) (same.keep _)
    rw [z]
    intro x y c d u s
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|d
    · exact g
    exact f c d (by omega) s
  | @hole a m ds u y w v p l' d o g r next ih =>
    have lo := (low_out p.point m).1
    obtain ⟨_,he⟩ := d.data.2.1
    rw [he,List.cons_append] at same
    have ord := (same _ rfl _ (lead_range m ds).1).symm.trans (owner_lower o (Nat.lt_succ_self m) (lead_range m ds).1)
    have e' : t.val = fullHead pre ++ lowOut m y ++ v := by rw [List.append_assoc];exact e
    rcases lt_or_ge j (fullHead pre ++ lowOut m y).length with z|z
    · obtain ⟨_,a⟩ := R5ZRenameY.start p.point p.2.1 m
      rw [a] at lo z e
      exact fun t => (weak_cell b h l' ord e (fun _ m => lo _ (.tail _ m)) k z t).elim
    have c : Agree (a ++ emit (.hole m ds u)) (fullHead pre ++ lowOut m y) w := by
      intro i n a y;have t := y.trans (g _ n);rw [bypass d.data.1 t,bypass lo t]
      exact same _ rfl _ (t.trans (lead_range m ds).1.le)
    exact ih (pre:=pre ++ lowOut m y) (List.mem_append_left _ h) (above_append.mp hi).2
      (f.after e' lo r) e' z c
end R5ZRaiseGridY
