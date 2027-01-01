import R5ZSupportYParent
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {g h : Addr}

theorem low_digit (l : len s = x+1) (u : (code s).Peak x G p) :
    num s.val x = num s.val p + 1 := by
  have b := u.left
  have k : Under (code s) p x := fun ⦃_⦄ y w => (code_order s).interval (touch u.bit) y w.le
  obtain ⟨r,e,w,m,f⟩ := repeat_at k b (by omega)
  obtain ⟨t,n,v,_,y⟩ := Figure.Affine.reduce l u
  have eq : t = r := by
    apply code_injective;rw [v]
    apply (u.down_same.trans e.symm).forced u.down_n ((code_n _).trans w)
    rw [f];intro h i a
    rcases lt_or_ge i p with z|z
    · exact u.left_iff z
    exact iff_of_false (fun c => ((u.right_iff z).mp c).2.not_ge (minG c)) (fun c => z.not_gt (lt c))
  rwa [eq,m] at y

def Flat (B : Table) (L : ℕ) := ∀ ⦃h i⦄, B h i (1+L) → h = G

theorem no_gap (k : A.Slide B 1 L n) (c : Cross A 1 1) (f : Flat B L) (w : i < n) (z : 1 ≤ i)
    (e : Loc B (push 1 L i) g) : g = G ∨ bare (1+L) 0 ≤ g := by
  induction g generalizing i with
  | sky => exact False.elim (by rcases e.atCol with y|⟨_,_,y,_⟩;exact Table.pos y rfl;cases y)
  | tip P j d ih =>
    rcases e.prefix with rfl|y
    · rcases lt_or_ge j (1+L) with b|b
      · have a : B (bare j d) j (push 1 L i) := by
          rcases e.atCol with a|⟨_,_,eq,_⟩
          · exact a
          cases eq;rw [push_right z] at b;omega
        rcases z.eq_or_lt with rfl|y
        · rw [push_at] at a;exact .inl (f a)
        rcases lt_or_ge j 1 with t|t
        · exact .inl (c t z ((k.early w t).mp a)).1
        exact .inl (f (k.middle w y t b a))
      rcases b.eq_or_lt with rfl|t
      · exact .inr ((bare_mono _).monotone (Nat.zero_le _))
      exact .inr (Addr.tip_left _ t _ _).le
    have d' := (Addr.permits_iff (Table.pos y)).mp e.valid.2.2
    have b : 1+L ≤ j := by
      by_contra! b
      have a : B (P.tip j d) j (push 1 L i) := by
        rcases e.atCol with a|⟨_,_,eq,_⟩
        · exact a
        cases eq;rw [push_right z] at b;omega
      have l := lt y
      have eq : P.tip j d = G := by
        rcases z.eq_or_lt with rfl|t
        · rw [push_at] at a;exact f a
        exact f (k.middle w t (by omega) b a)
      cases eq;omega
    have j' : j ≤ push 1 L i := by
      rcases e.atCol with a|⟨_,_,eq,_⟩
      · exact (lt a).le
      cases eq;exact le_rfl
    rw [push_right z] at j'
    have v := ih (i:=j-L) (by omega) (by omega)
      (by rw [push_right (by omega : 1 ≤ j-L),Nat.sub_add_cancel (by omega : L ≤ j)];exact dest y)
    rcases v with rfl|v
    · exact (Nat.not_lt_zero _ d').elim
    have m : bare (1+L) 0 < P := v.lt_of_ne (by rintro rfl;exact Nat.not_lt_zero _ d')
    have l : 1+L < j := by
      rcases b.eq_or_lt with rfl|l
      · rw [f y] at d';exact (Nat.not_lt_zero _ d').elim
      exact l
    exact .inr (Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩) l m d).le

theorem flat_open (k : A.Slide B 1 L (x+1)) (c : Cross A 1 1) (f : Flat B L)
    (b : 1 ≤ a) (r : A h a x) : OpenBelow A B (push 1 L) a h := by
  intro g v w
  obtain ⟨u,t,q,z⟩ := (k.round (Nat.lt_succ_of_lt (lt r))).iff_le k.strict v (valid r) w.le
  refine ⟨_,t,z.lt_of_ne ?_,q.cap⟩
  rintro rfl
  have eq := (q.at_cut v.valid w.ne).1
  have d := (q.new w.ne).2
  have e := root r
  rw [eq] at e
  obtain ⟨n,rfl⟩ := (low_or_own c e).resolve_right (by rintro rfl;contradiction)
  change n = 0 at d;subst n
  rcases no_gap k c f (Nat.lt_succ_of_lt (lt r)) b v with rfl|l
  · exact gap.ne (q.unique (Round.same k.strict (h:=G) (by exact ⟨trivial,Nat.zero_le _,trivial⟩))).symm
  exact w.not_ge l

theorem move_down {a' x' : ℕ} (b : x = x') (z : a = a') (p : B.Peak x g a) (q : B.Peak x' g a') :
    p.down = q.down := by subst x;subst a;rfl

theorem flat_last (k : (code s).Slide (code t) 1 L (x+1)) (c : Cross (code s) 1 1)
    (f : Flat (code t) L) (z : Linked (code s) 1 (code s).n) (y : 1 < x)
    (w : len s = x+1) (v : len t = x+L+1) :
    num t.val (x+L) + num s.val 1 = num s.val x + num t.val (1+L) := by
  generalize e : num s.val x = n
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    have u := z y (by rw [code_n];omega)
    obtain ⟨h,a,p⟩ := (split_last _ _).resolve_left (fun b => b u)
    have l := c.active p le_rfl u
    have t' := k.peak (Single.push y L) p
    have g : (code t).Peak (x+L) (h.map (push 1 L)) (a+L) := by
      rwa [push_right y.le,push_right l] at t'
    by_cases m : a = 1 ∧ h = G
    · obtain ⟨rfl,rfl⟩ := m
      rw [low_digit w p] at e
      have r := low_digit v g
      omega
    have z' : StopBelow (code s) (code t) (push 1 L) a h := by
      rcases l.eq_or_lt with rfl|l
      · apply k.below_of_early (by omega)
        intro g i _ b;rw [push_at] at b;rw [f b]
        exact (minG p.bit).lt_of_ne (fun r => m ⟨rfl,r.symm⟩)
      exact Slide.stop_of_ne _ _ l.ne'
    have d := k.down (Single.push y L) p t' z' (flat_open k c f l p.bit)
    rw [move_down (push_right y.le) (push_right l) t' g] at d
    have r : Linked p.down 1 p.down.n := by
      intro j b t
      rw [p.down_n] at t
      rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|t
      · rcases l.eq_or_lt with rfl|l
        · exact p.edge_iff.mpr ⟨loc u,(minG p.bit).lt_of_ne (fun r => m ⟨rfl,r.symm⟩)⟩
        exact (p.left_iff l).mpr (z l (p.left.trans p.bound))
      exact (p.down_same t).mpr (z b (t.trans p.bound))
    have b := c.down p l
    have f' : Flat g.down L := fun ⦃_ _⦄ h => f ((g.down_same (by omega : 1+L < x+L)).mp h)
    obtain ⟨s',w',a',s₀,s₁⟩ := Figure.Affine.reduce w p
    obtain ⟨t'',v',b',t₀,t₁⟩ := Figure.Affine.reduce v g
    have d' : (code s').Slide (code t'') 1 L (x+1) := by
      rw [a',b'];exact d
    rw [←a'] at r b;rw [←b'] at f'
    have h' := ih _ (by omega : num s'.val x < n) d' b f' r w' v' rfl
    rw [s₀ 1 y,t₀ _ (by omega : 1+L < x+L)] at h';omega

theorem flat_digit (k : (code s).Slide (code t) 1 L n) (h : Strong s) (f : Flat (code t) L)
    (l : 1 < x) (b : x < n) (w : x < len s) (v : x+L < len t) :
    num t.val (x+L) + 2 = num s.val x + num t.val (1+L) := by
  let a := Dynamics.take s (x+1)
  let r := Dynamics.take t (x+L+1)
  have u := h.take (Nat.succ_lt_succ l) w
  have k' : (code a).Slide (code r) 1 L (x+1) := by
    unfold a r;rw [code_take,code_take]
    apply ((k.restrict b).source (take_same _ _)).target (take_same _ _).symm
    intro i b;unfold push;split <;> omega
  have y := flat_last k' u.cross (by unfold r;rw [code_take];exact fun ⦃_ _⦄ t => f (take_bit.mp t).2)
    (one_link u.upper ((u.pre (by decide : 1 < 2)).mpr (base_peak 0).bit)) l
    (List.length_take.trans (min_eq_left w)) (List.length_take.trans (min_eq_left v))
  change num (t.val.take _) _ + num (s.val.take _) _ = num (s.val.take _) _ + num (t.val.take _) _ at y
  rw [num_take _ (by omega),num_take _ (by omega),num_take _ (by omega),num_take _ (by omega)] at y
  obtain ⟨_,e⟩ := h.start
  rwa [show num s.val 1 = 2 by rw [e];rfl] at y
end R5Z.Letter.SupportY
