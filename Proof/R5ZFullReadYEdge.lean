import R5ZFullReadYRows
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5ZFullReadY
open OmegaY.Normalization.Scale Table OmegaY.Expansion.Dynamics
open R5Z R5Z.Letter R5Z.LetterRun R5Z.StrongRun R5ZYLiftPosition
open R5Series (G)
variable {A B C : Table} {i j n a : ℕ} {g h : Addr}

theorem before (v : A g j (i+1)) (t : j < i) : g < bare i 0 :=
  Addr.lt_tip (valid v) ((size v).trans t) (Addr.lt_sky (pos v)) _

theorem local_high (u : Loc A i g) (l : bare i 0 < g) : bare i 1 ≤ g := by
  have small {z : Addr} (b : A z z.q i) : z < bare i 0 :=
    Addr.lt_tip (valid b) ((size b).trans (Table.lt b)) (Addr.lt_sky (pos b)) _
  rcases u.atCol with b|⟨H,d,rfl,rfl|b⟩
  · exact (l.asymm (small b)).elim
  · cases d with
    | zero => exact (lt_irrefl _ l).elim
    | succ d => exact (bare_mono i).monotone (by omega)
  exact (l.asymm ((Addr.tip_lt _ _ _).trans (small b))).elim

theorem drop_edge (p : A.Peak (i+1) h a) (e : A.Edge i (i+1) (bare i 1)) :
    p.down.Edge i (i+1) (bare i 0) := by
  have z := Nat.le_of_lt_succ p.left
  refine ⟨(p.right_iff z).mpr ⟨Table.lower e.bit (Loc.head _ _ _) ((bare_mono i).monotone (by decide)),
    (bare_mono i (by decide : 0 < 1)).trans_le (p.high e.bit).1⟩,?_⟩
  intro k b
  obtain ⟨t,u⟩ := (p.right_iff z).mp b
  have f : a = i := by
    apply le_antisymm z;exact le_of_not_gt fun w => (before p.bit w).not_ge
      (((bare_mono i).monotone (by decide : 0 ≤ 1)).trans (p.high e.bit).1)
  subst a
  exact le_of_not_gt fun v => u.not_ge ((e.high p.bit).trans (local_high (loc t) v))

theorem raise_edge (p : A.Peak (i+1) h a) (e : p.down.Edge i (i+1) (bare i 0)) :
    A.Edge i (i+1) (bare i 1) := by
  have z := Nat.le_of_lt_succ p.left
  have l := ((p.right_iff z).mp e.bit).2
  have f : a = i := le_antisymm z (le_of_not_gt fun w => l.asymm (before p.bit w))
  subst a
  have v := local_high (loc p.bit) l
  refine ⟨Table.lower p.bit (Loc.head _ _ _) v,fun ⦃_⦄ b => (p.high b).1.trans ?_⟩
  exact le_of_not_gt fun w => (bare_mono i (by decide : 0 < 1)).not_ge
    (e.high (p.edge_iff.mpr ⟨Loc.head _ _ _,w⟩))

/-- 分列虽只规定末列降一后的像，本名 1 的相邻格仍原次平移。 -/
theorem move_edge {J : Addr} (p : Split A B a J n) (l : a ≤ i) (t : i < n)
    (e : A.Edge i (i+1) (bare i 1)) : B.Edge (i+1) (i+1+1) (bare (i+1) 1) := by
  obtain ⟨_,_,_,_,u,v,w⟩ := p.lower
  have m (d : ℕ) (k : u.down.Edge i (i+1) (bare i d)) :
      v.down.Edge (i+1) (i+1+1) (bare (i+1) d) := by
    have g := (w.edge (Nat.succ_lt_succ t)).mpr k
    simpa [bare,Addr.map,OneY.Normalization.push,l.not_gt,show ¬i+1 < a by omega] using g
  rcases (show i+1 ≤ n from t).eq_or_lt with rfl|z
  · exact raise_edge v (m 0 (drop_edge u e))
  have q := m 1 ⟨(u.down_same z).mpr e.bit,fun ⦃_⦄ b => e.high ((u.down_same z).mp b)⟩
  exact ⟨(v.down_same (Nat.succ_lt_succ z)).mp q.bit,fun ⦃_⦄ b => q.high ((v.down_same (Nat.succ_lt_succ z)).mpr b)⟩

open R5ZZoneYRun

def Chain (A : Table) (n : ℕ) := ∀ i < n, A.Edge (i+2) (i+3) (bare (i+2) 1)

/-- 对任意实际单字母，所有相邻格的最高地址恰为本名第一次。 -/
theorem chain {d : Word} (hn : 1 ≤ n) (j : entry (b n) = [d]) :
    ∃ s : Expr, s.val = fullHead d ∧ s.val.take 3 = [1,2,4] ∧ len s = n+3 ∧ Chain (code s) n := by
  obtain ⟨t,⟨x,p⟩,_⟩ := open_exists (weak_high hn)
  have w : len (weak n).val = n+1 := (sizes n).2
  have hx : x = n := Nat.succ.inj (p.left.symm.trans ((code_n _).trans w))
  subst x
  have z := (open_iff (weak_high hn) (weak n).property).mp (show OpenRoot (weak n).val t from ⟨n,p⟩)
  have h := open_high z.1 (weak_high hn) ⟨n,p⟩
  have q : 4 ∉ t.val := by
    obtain ⟨u,g⟩ := h.start
    intro m
    have k : 4 ∈ t.val.drop 2 := by rw [g] at m ⊢;simpa using m
    obtain ⟨i,v,m4⟩ := List.mem_drop_iff_getElem.mp k
    exact (h.strict (i:=2+i) (by omega) (by unfold len;omega)).ne m4.symm
  have a : OpenStrong (weak n).val t := by rw [OpenStrong,if_neg (weak_high hn).high];exact ⟨_,p⟩
  change entry (weak n).val.val = _ at j
  rw [entry,strong_eq (epsilon hn) a,letters,List.idxOf_of_notMem q,if_pos h.wide,
    List.take_length,List.drop_length] at j
  obtain ⟨s,y,k,rfl⟩ := (capY_cap h).mp (List.cons.inj j).1
  have hy : y = n+1 := Nat.succ.inj (k.left.symm.trans p.width)
  subst y
  have f := (k.anchor h).first
  have g : s.val.take 2 = [1,2] := by
    have l := congrArg (List.take 2) f;rw [List.take_take,min_eq_left (by decide : 2 ≤ 3)] at l;exact l
  refine ⟨s,(List.take_append_drop 2 s.val).symm.trans (by rw [g];rfl),f,
    (code_n _).symm.trans k.width,?_⟩
  intro i l
  have u : (code (weak n).val).Full (n+1) 1 := saturated 1 n
  have y := u (h:=bare i 1) (i:=i) (j:=i+1) (Nat.succ_lt_succ l)
  have e : (code (weak n).val).Edge i (i+1) (bare i 1) :=
    ⟨y.mpr ⟨Nat.lt_succ_self _,Loc.head _ _ _,le_rfl⟩,
      fun ⦃_⦄ b => ((u (Nat.succ_lt_succ l)).mp b).2.2⟩
  exact move_edge k (by omega : 1 ≤ i+1) (Nat.succ_lt_succ l) (move_edge p (Nat.zero_le _) l e)
end R5ZFullReadY
