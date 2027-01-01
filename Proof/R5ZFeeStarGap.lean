import R5ZFeeStarRows
/-! 分开真实间隙行与复制后才在晚号上延长的行。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Failure.FeeStar
open OmegaY.Normalization.Scale Table OY
open OneY.Normalization (push)
variable {A B : Table} {x q d n : ℕ} {g h H : Addr} {a : Row}
local notation "μ" => push q d

theorem anchor {p : A.Peak (q+d) H q} (v : Virtual p B) (o : B.Ordered) : A.Anchor B q d := by
  apply Anchor.basic o
  · exact ((v.start.restrict (Nat.le_succ _)).trans p.down_same).symm.restrict p.left
  intro g i l
  exact ((v.start (Nat.lt_succ_self _)).trans (p.left_iff l)).symm

def Level : Addr → ℕ
  | .sky => 0
  | .tip P _ _ => P.deg

def Fresh (q d : ℕ) (g : Addr) := ∀ h : Addr, h.Valid → g ≠ h.map (push q d)

/-- 去掉末端所有不早于 z 的新延长，所剩确为 z 的原生实行。 -/
theorem peel (s : A.Slide B q d n) (u : A.Anchor B q d) (l : x < n) (bq : q ≤ x)
    (y : B g g.q (x+d)) (m : Fresh q d g) :
    ∃ P G : Addr, B G G.q (q+d) ∧ q ≤ G.q ∧ Loc A q (P.tip q 0) ∧
      Round (μ) G (P.tip q 0) ∧ Round (μ) g (P.tip q 0) ∧
      (g = G ∨ g < G ∧ g.deg < G.deg ∧ 0 < Level g ∧ Level g ≤ G.deg) := by
  induction g generalizing x with
  | sky => exact (Table.pos y rfl).elim
  | tip T i k ih =>
    have t : i < x+d := Table.lt y
    have f := Table.valid y
    have r : q ≤ i := by
      by_contra! e
      exact m _ f (map_left f (show (T.tip i k).size ≤ q from Nat.succ_le_of_lt e)).symm
    have low (j : ℕ) (e : j < q) : μ j < i := (push_left (d:=d) e).trans_lt (e.trans_le r)
    rcases lt_or_ge i (q+d) with b|b
    · have w : B (T.tip i k) i (q+d) := by
        rcases lt_or_ge q x with j|j
        · have a := (s.back l j ⟨b.le.trans_eq (push_at q d).symm,fun ⦃i⦄ => low i⟩
            (by rw [push_right j.le]; exact y : B (T.tip i k) i (μ x))).1
          rw [push_at] at a
          exact a.resolve_left (fun e => b.ne e.1)
        have eq : x = q := by omega
        rwa [eq] at y
      obtain ⟨P,v,z⟩ := u.above (h:=T.tip i k) w r
      exact ⟨P,_,w,r,v,z,z,.inl rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
    have e : μ j = j+d := push_right (by omega)
    have prev : Fresh q d T := by
      intro a _ w
      exact m (a.tip j k) ((Addr.map_valid s.strict).mp (by rw [Addr.map_tip,e,← w];exact f))
        (by rw [Addr.map_tip,e,← w])
    have z : T ≠ .sky := fun w => prev .sky trivial w
    have p := (Table.loc y).prefix.resolve_left z
    obtain ⟨P,G,w,b',v,h',r',a⟩ := ih (by omega : j < n) (by omega) p prev
    refine ⟨P,G,w,b',v,h',r'.further_gap s.strict low k,.inr ?_⟩
    have g := Addr.tip_lt T (j+d) k
    have h := (Addr.permits_iff z).mp f.2.2
    exact a.elim (fun e => ⟨g.trans_eq e,h.trans_eq (congrArg Addr.deg e),Nat.zero_lt_of_lt h,(congrArg Addr.deg e).le⟩)
      (fun e => ⟨g.trans e.1,h.trans e.2.1,Nat.zero_lt_of_lt h,e.2.1.le⟩)

/-- 只有这一类源低位能出现新行。`G` 本身也出现在目标付款表上，
    且与它的一切晚延长及低位像同父。 -/
structure GroupAt (A B : Table) (x q d : ℕ) (a b : Row) (P G : Addr) : Prop where
  src : b ∈ rows A x
  dest : a ∈ rows B (x+d)
  low : b.1 = P.tip q 0
  loc : Loc A q b.1
  gap : B G G.q (q+d)
  start : q ≤ G.q
  actual : (G,a.2) ∈ rows B (x+d)
  payer : a.2 = push q d b.2
  rounded : Round (push q d) a.1 b.1
  cap : Round (push q d) G b.1
  bound : G < b.1.map (push q d)
  kind : a.1 = G ∨ a.1 < G ∧ a.1.deg < G.deg ∧ 0 < Level a.1 ∧ Level a.1 ≤ G.deg

theorem group_at (s : A.Slide B q d n) (u : A.Anchor B q d) (l : x < n)
    (c : CopyAt A B q d x) (y : a ∈ rows B (x+d)) (e : old A x q d a ≠ true) :
    ∃ b P G, GroupAt A B x q d a b P G := by
  obtain ⟨b,v,r,_,k,w⟩ := locate c y e
  have m : Fresh q d a.1 := by
    intro h t z
    rw [z] at r
    have eq := r.unique (.same s.strict t)
    exact k.ne (z.trans (congrArg (Addr.map (μ)) eq.symm))
  have qx := c.root.left
  have real : B a.1 a.1.q (x+d) := (Table.dest (mem_rows.mp y).1).source
    ((Table.loc (mem_rows.mp y).1).root.trans_lt (Table.lt (mem_rows.mp y).1))
  obtain ⟨P,G,z,t,f,p,r',a'⟩ := peel s u l qx.le real m
  have eq := r.unique r'
  rw [← eq] at p f
  have gt := Table.lt z
  have lt : G < b.1.map (μ) := p.cap.lt_of_ne fun id => by
    rw [id,eq,Addr.map_tip,Addr.q_tip,push_at] at gt
    exact lt_irrefl _ gt
  refine ⟨b,P,G,v,y,eq,f,z,t,?_,w,r,p,lt,a'⟩
  have h := (mem_rows.mp v).1
  have ax : A b.1 q x := by
    have o := (Table.loc h).root
    rw [eq,Addr.q_tip] at o
    rcases o.eq_or_lt with j|j
    · rw [j];exact h
    have k : A b.1 q b.2 := by
      rw [eq] at f ⊢
      exact (Table.loc (eq ▸ h : A (P.tip q 0) b.2 x)).source j
    exact (Table.branch h j le_rfl).mpr k
  have sh := s.carry l ax
  rw [push_at,push_right qx.le] at sh
  have act := (Table.branch sh gt lt.le).mpr z
  have pay := (c.pay _ _).mpr (mem_rows.mp v)
  have root := (Table.loc pay.1).root
  rw [eq,Addr.map_tip,Addr.q_tip,push_at] at root
  have rg := (Table.branch pay.1 (gt.trans_le root) lt.le).mp act
  apply mem_rows.mpr
  rw [show (G,a.2).2 = μ b.2 from w]
  exact (c.extra _ _).mpr ⟨_,_,mem_rows.mp v,rfl,Loc.of_bit rg,p⟩

end R5Z.Failure.FeeStar
