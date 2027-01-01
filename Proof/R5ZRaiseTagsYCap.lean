import R5ZRaiseTagsYScan
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseTagsY
open R5Z R5ZZoneYRun R5ZYZone R5ZRaisedY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial advance delta hidden hat_one hat_cons)
variable {p r u v w d t : Word} {m n j x : ℕ} {g : Zones}

theorem shared (a : p ++ v ≤ w) (b : w ≤ p ++ u) :
    ∃ r, w = p ++ r ∧ v ≤ r ∧ r ≤ u := by
  induction p generalizing w with
  | nil => exact ⟨w,rfl,a,b⟩
  | cons x p ih =>
    cases w with
    | nil => exact (a.not_gt List.Lex.nil).elim
    | cons y w =>
      rw [List.cons_append,Outer.Y.cons_le] at a b
      obtain ⟨rfl,k⟩ := a.resolve_left (by rcases b with l|⟨e,_⟩ <;> omega)
      obtain ⟨r,f,h,l⟩ := ih k (b.resolve_left (lt_irrefl _)).2
      exact ⟨_,congrArg (List.cons _) f,h,l⟩

theorem hat_step {c : State} (a : u ≠ [] ∨ delta c x ≠ 3) :
    Outer.Y.hat c (x :: u) = x :: Outer.Y.hat (advance c x) u := by
  cases u with
  | nil => rw [hat_one,if_neg (a.resolve_left (not_not.mpr rfl))];rfl
  | cons => rfl

theorem stop_le (h : Stop m t) (k : r ≤ t) : Stop m r := by
  cases r with
  | nil => simp [Stop]
  | cons y r =>
    cases t with
    | nil => exact (k.not_gt List.Lex.nil).elim
    | cons x t =>
      have l := h x rfl
      rw [Outer.Y.cons_le] at k
      simp only [Stop,List.head?_cons,Option.mem_def,Option.some.injEq]
      intro i e;rcases k with z|⟨z,_⟩ <;> omega

/-- 帽与原高段之间的首块仍保留全部普通片。 -/
theorem between_scan (a : Legal false p g) (k : Above 7 (render g)) (s : Stop 7 t)
    (h : ∀ i ∈ (render g).head?, ¬ hidden ⟨p.reverse,j⟩ i)
    (lo : Outer.Y.hat ⟨p.reverse,j⟩ (render g) ≤ w) (hi : w ≤ render g ++ t)
    (size : w.length ≤ n) : values g <+: values (sweep false n p w) := by
  induction a generalizing w n j with
  | nil => exact List.nil_prefix
  | @keep p g x m o l leg ih =>
    by_cases z : render g = [] ∧ delta ⟨p.reverse,j⟩ x = 3
    · have q : g = [] := by
        have e := leg.scan le_rfl
        rw [z.1] at e;exact e.symm
      rw [values_keep,q];exact List.nil_prefix
    change m+1 < x at l
    rw [render_keep] at lo hi
    have b : delta ⟨p.reverse,j⟩ x = x-m := by
      rw [delta,if_neg (h x rfl)];exact congrArg (x - ·) (owner_eq o)
    have e : advance ⟨p.reverse,j⟩ x = ⟨(p ++ [x]).reverse,0⟩ := by
      rw [advance,if_neg (h x rfl),b,if_neg (by omega)];simp
    rw [hat_step (or_iff_not_imp_left.mpr (fun f => fun y => z ⟨not_not.mp f,y⟩)),e] at lo
    obtain ⟨r,rfl,y,u⟩ := shared (p:=[x]) lo hi
    rw [List.singleton_append,List.length_cons] at size
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [List.singleton_append,sweep_cons,o,values_keep]
    simp only [limit,Bool.false_eq_true,if_false,if_neg l.not_ge,values_keep]
    exact ih (fun _ y => k _ (.tail _ y)) (by simp [Outer.Y.hidden]) y u (by omega)
  | @hole p g m ds v a o z _ ih =>
    obtain rfl := a.plain rfl
    obtain ⟨b,⟨u,e⟩,_,f⟩ := a.data
    change emit (.hole m [] v) = (m+1) :: u at e
    rw [render_hole,above_append,e] at k
    have y := k.1 _ List.mem_cons_self
    rw [render_hole,e,List.cons_append] at h lo
    rw [render_hole,e,List.append_assoc] at hi
    rw [e] at b f ih
    have d : delta ⟨p.reverse,j⟩ (m+1) = 1 := by
      rw [delta,if_neg (h _ rfl)]
      change m+1 - Outer.Y.owner (m+1) p.reverse = 1
      rw [owner_eq (x:=m+1) o];omega
    have adv : advance ⟨p.reverse,j⟩ (m+1) = ⟨(p ++ [m+1]).reverse,m⟩ := by
      rw [advance,if_neg (h _ rfl),d];simp
    have high : Above m u := fun _ l => b _ (.tail _ l)
    rw [hat_step (.inr (by omega)),adv,hat_tail high (by omega),List.append_assoc,List.singleton_append] at lo
    obtain ⟨r,rfl,ll,uu⟩ := shared (p:=(m+1)::u) lo hi
    have st := stop_le (stop_append z (fun i l => (s i l).trans (by omega))) uu
    obtain ⟨c,q⟩ := cut high st
    rw [List.length_append,List.length_cons] at size
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have step := ih (n:=n) k.2 (fun i h a => (z i h).not_gt a.2) ll uu (by omega)
    change owner p (m+1) = some m at o
    rw [List.cons_append,sweep_cons,o,values_hole]
    simp only [limit,Bool.false_eq_true,if_false,le_refl,if_true,c,q,f,values_hole]
    obtain ⟨s,k⟩ := step
    exact ⟨s,congrArg (List.cons _) k⟩

theorem middle_names (a : Internal (4 :: v)) (k : Above 7 v) (s : Stop 7 t)
    (lo : cap v ≤ d) (hi : d ≤ 4 :: (v ++ t)) : names (4 :: v) <+: names d := by
  obtain ⟨g,e,l,z⟩ := actual a false
  obtain rfl := (List.cons.inj z).2
  obtain ⟨w,rfl,b,c⟩ := shared (p:=[4]) (v:=Outer.Y.hat initial (render g)) lo hi
  rw [names,e,List.singleton_append,names,at_four]
  exact between_scan (g:=g) (w:=w) l k s (j:=0) (by simp [Outer.Y.hidden]) b c le_rfl

theorem cap_equal (a : Internal (4 :: v)) (k : High initial v) : names (cap v) = names (4 :: v) := by
  have h := cap_names k.1 (r:=[]) (by simp [Stop])
  rw [List.append_nil] at h
  have l : cap v ≤ 4 :: (v ++ []) := by
    rw [cap,Outer.Y.cons_le,List.append_nil];exact .inr ⟨rfl,(hat_data k (by decide)).2.1⟩
  have p := middle_names a k.1 (by simp [Stop]) le_rfl l
  exact h.eq_of_length_le p.length_le

variable {ds xs : Blocks}

theorem top_names (f : Frame u v xs ds) (a : Internal (4 :: v)) (z : Word) :
    z ∈ (topped v ds).flatMap names ↔ z ∈ names (4 :: v) ++ ds.flatMap names := by
  rw [topped];split
  · next e => rw [e,show names [4] = [] from rfl,List.nil_append]
  cases ds with
  | nil => rw [addCap,List.flatMap_cons,cap_equal a f.high]
  | cons d ds =>
    rw [addCap];split
    · next lt =>
        have h := f.bound (.inr lt)
        rw [f.eq] at h
        have p := middle_names a f.high.1 (stop f.seven) (le_of_lt lt) h
        rw [List.flatMap_cons,List.mem_append (a:=z) (s:=names (4::v))]
        exact ⟨Or.inr,fun m => m.elim (fun b => List.mem_append_left _ (p.subset b)) id⟩
    rw [List.flatMap_cons,cap_equal a f.high]
end R5ZRaiseTagsY
