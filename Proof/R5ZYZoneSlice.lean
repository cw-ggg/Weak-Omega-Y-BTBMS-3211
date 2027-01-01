import R5ZSupportY
/-! 推广 R5ZThinSlice。片外只保留任意固定的最低行支付集合，不要求祖先连续。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}

structure Footing (B : Table) (e : ℕ) (P : ℕ → Prop) : Prop where
  pos : 1 ≤ e
  zero : P 0
  width : e ≤ B.n
  fill : ∀ ⦃g i j⦄, i < e → e ≤ j → j < B.n → (B g i j ↔ g = G ∧ P i)

structure Slice (A B : Table) (e : ℕ) (P : ℕ → Prop) : Prop extends Footing B e P where
  length : A.n + e = B.n + 1
  low : Attached A 0 1
  fwd : Maps 1 e A B A.n
  rev : Maps e 1 B A B.n

theorem Footing.cross (p : Footing B e P) : Cross B e 1 :=
  fun ⦃_ _ _⦄ i j t => ⟨((p.fill i j (bound t)).mp t).1,Nat.one_pos⟩

theorem Slice.cross (p : Slice A B e P) : Cross A 1 e :=
  fun ⦃_ _ _⦄ i j t => ⟨((p.low (Nat.zero_le _) i j (bound t)).mp t).1,p.pos⟩

theorem Slice.weight (p : Slice A B e P) : wt 1 A = wt e B :=
  shifted p.cross p.toFooting.cross p.length p.fwd p.rev

local notation "μ" => push 1 (e-1)

theorem Footing.dom (p : Footing B e P) (o : Ordered B) (l : i < j) :
    Dom (col (collect B (μ)) j) (col (collect B (μ)) i) i := by
  intro r h k u v
  have ip := p.pos
  have yi := push_right (d:=e-1) (by omega : 1 ≤ i)
  have yj := push_right (d:=e-1) (by omega : 1 ≤ j)
  have t : B (h.map (μ)) (μ r) (μ j) := u
  have f : ¬B (h.map (μ)) (μ r) (μ i) := v
  have ri : 1 ≤ r := by
    by_contra! m
    rw [push_left m] at f t
    have z := (p.fill (by omega : r < e) (by omega : e ≤ μ j) (bound t)).mp t
    exact f ((p.fill (by omega) (by omega) (((pushMono 1 (e-1)) l).trans (bound t))).mpr z)
  obtain ⟨s,g,rs,si,w,z⟩ := o ((pushMono 1 (e-1)) l) ((pushMono 1 (e-1)) k) t f
  rw [push_right ri] at rs
  have se : e ≤ s := by omega
  have eq : μ (mv e 1 s) = s := mv_unshift ip se
  have m := mv_slide_rev p.cross w se ip
  refine ⟨mv e 1 s,g.map (mv e 1),?_,?_,?_,?_⟩
  · unfold mv;split <;> omega
  · unfold mv;split <;> omega
  · unfold col collect;rwa [m,eq]
  unfold col collect;rwa [m,eq]

theorem Footing.fits (p : Footing B e P) (o : Ordered B) (j : ℕ) :
    Fits (collect B (μ)) j (col (collect B (μ)) j) := by
  have y := pushMono 1 (e-1)
  refine ⟨fun ⦃_ _⦄ t => ⟨(collect_loc y).mpr (loc t),y.lt_iff_lt.mp (lt t)⟩,
    fun ⦃_ _ _ _⦄ t l u => branch t (y l) ((Addr.strict y).monotone u),
    fun ⦃_ _ _⦄ t v l => lower t ((collect_loc y).mp v) ((Addr.strict y).monotone l),
    ?_,fun ⦃_ _⦄ t => p.dom o (y.lt_iff_lt.mp (lt t))⟩
  exact ((B.finite (μ j)).preimage (Addr.strict y).injective.injOn).subset
    (by rintro g ⟨i,u⟩;exact ⟨μ i,u⟩)

theorem Footing.pick (p : Footing B e P) (o : Ordered B) :
    ∃ u : Expr, Slice (code u) B e P := by
  let A := ofColumns (B.n-e+1) (collect B (μ)) (fun j _ => p.fits o j)
  have z {g i j} : A g i j ↔ j < B.n-e+1 ∧ B (g.map (μ)) (μ i) (μ j) := Iff.rfl
  have ord : Ordered A := by
    intro i j l r h t v f
    obtain ⟨w,v'⟩ := z.mp v
    obtain ⟨s,g,a,c,y,k⟩ := p.dom o l t v' (fun e => f (z.mpr ⟨l.trans w,e⟩))
    exact ⟨s,g,a,c,z.mpr ⟨l.trans w,y⟩,fun x => k (z.mp x).2⟩
  obtain ⟨u,eq⟩ := ord.represent
  have y := p.pos
  have m := p.width
  refine ⟨u,?_⟩;rw [← eq]
  have low : Attached A 0 1 := by
    intro g i j _ a t w
    obtain rfl : i = 0 := by omega
    change j < B.n-e+1 at w
    rw [z,and_iff_right w,push_left Nat.one_pos,push_right t,p.fill (by omega) (by omega) (by omega)]
    have he : G.map (μ) = G := rfl
    conv => lhs;lhs;rhs;rw [← he]
    rw [(shiftMono 1 (e-1)).injective.eq_iff]
    simp [p.zero]
  refine ⟨p,by change B.n-e+1+e = _;omega,low,?_,?_⟩
  · intro h i j k _ v
    have w : Cross A 1 e := fun ⦃_ _ _⦄ t l r => ⟨((low (Nat.zero_le _) t l (bound r)).mp r).1,y⟩
    rw [mv_slide w v k y,mv_shift y k,mv_shift y (k.trans (lt v).le)]
    exact (z.mp v).2
  intro h i j k l v
  have q := k.trans (lt v).le
  apply z.mpr
  rw [mv_slide_rev p.cross v k y,mv_unshift y k,mv_unshift y q]
  exact ⟨by unfold mv;split <;> omega,v⟩

end R5ZYZone
