import R5ZStableLineYRound
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ}

open R5Z.Fee.Pieces R5Z.Failure.FeeStar
open R5Series hiding level
variable {y : ℕ} {A : Table}

def LateLow (A : Table) (y : ℕ) := ∀ ⦃i g⦄, 2 < i → A g i y → g ≤ ground

theorem prior_low (a : Anchors A) (o : A.Ordered) (p : A.Peak y (level d) 2)
    (l : LateLow A y) : p.down.Peak y (prior d) 2 ∧ LateLow p.down y := by
  have k : LateLow p.down y := fun ⦃_ _⦄ u v => l u ((p.far_iff u).mp v)
  refine ⟨⟨p.edge_iff.mpr ⟨?_,prior_lt _⟩,?_⟩,k⟩
  · cases d with
    | zero => exact Loc.of_bit a.second.bit
    | succ => exact Loc.head _ _ _
  intro g i t
  have h : secondRow ≤ prior d := by
    cases d with
    | zero => exact le_rfl
    | succ => exact (Addr.tip_left _ (by decide : 1 < 2) _ _).le
  rcases lt_trichotomy i 2 with u|rfl|u
  · refine ⟨?_,fun _ => u.le⟩
    rcases a.early o ((p.left_iff u).mp t) u with rfl|rfl
    · exact first_lt.le.trans h
    exact h
  · refine ⟨?_,fun _ => le_rfl⟩
    obtain ⟨v,b⟩ := (p.right_iff le_rfl).mp t
    rcases le_or_gt g secondRow with q|q
    · exact q.trans h
    obtain ⟨n,rfl⟩ := at_level a o v q
    have z := level_mono.lt_iff_lt.mp b
    cases d with
    | zero => omega
    | succ => exact level_mono.monotone (Nat.lt_succ_iff.mp z)
  have w := (k u t).trans_lt (first_lt.trans_le h)
  exact ⟨w.le,fun e => (w.ne e).elim⟩

theorem last_value (a : Input s) (p : (code s).Peak y (level d) 2) (l : LateLow (code s) y)
    (c : (code s).Child x y) (u : 2 < x) (w : len s = y+1) :
    num s.val y = num s.val x + 4 + d := by
  induction d generalizing s with
  | _ =>
    obtain ⟨k,b⟩ := prior_low (Fee.relative a.first) (code_order _) p l
    have cy := c.path.lt
    have ux := u.trans cy
    have j := still_child p ((first_lt.trans public_lt).trans_le
      (level_mono.monotone (Nat.zero_le _))) c (base_loc a.strong.toThin (by omega))
    obtain ⟨t,e,f,m,h⟩ := Figure.Affine.reduce w p
    have eq := p.down_same
    rw [←f] at k b j eq
    have z : t.val.take 3 = [1,2,4] := by
      rw [←a.first]
      exact congrArg Subtype.val (show Dynamics.take t 3 = Dynamics.take s 3 from code_injective (by
        rw [code_take,code_take];exact (eq.restrict ux).cuts (by rw [code_n];omega) (by rw [code_n];omega)))
    have v := larger j.path
    have a' := input_of z (by
      intro i r n
      rcases (show i ≤ y by omega).eq_or_lt with rfl|q
      · exact lt_trans ((m _ cy).symm ▸ a.body u (by omega) : 4 < num t.val x) v
      rw [m _ q];exact a.body r (by omega))
    rw [h,←m _ cy]
    first
    | rename_i d ih
      rw [ih a' k b j e];omega
    | have r : (code t).Child 1 2 := ⟨touch (Fee.relative a'.first).second.bit,fun i s => by have := s.lt;omega⟩
      have q := bad_digit e a'.strong k j r
      obtain ⟨_,y⟩ := a'.strong.start
      rw [a'.four,show num t.val 1 = 2 by rw [y];rfl] at q
      omega

theorem copy_value (a : Input s) (r : Root s x) (z : 8 < num s.val x)
    (e : records (code s) y = copyRow x) : num s.val y = num s.val x + 5 := by
  obtain ⟨d,t,p,_⟩ := r.peak
  have k : Issuer (code s) x 2 (level d) := ⟨r.direct,last_paid r.direct p,show 0 < d by omega⟩
  obtain ⟨g,m,_⟩ := (mirror_iff k).mp e
  have w : g = level 1 := by
    have h := (k.sub_record m).symm.trans e
    exact (Prod.mk.inj (toLex.injective (List.cons.inj (List.cons.inj h).2).1)).2
  subst g
  have v : (code s).Peak y (level 1) 2 :=
    ⟨m.endAt.paid.1,fun t => ⟨m.endAt.high t,fun h => m.endAt.paid.2 (h ▸ t)⟩⟩
  have l : LateLow (code s) y := fun ⦃_ _⦄ h b =>
    le_of_not_gt fun q => h.not_ge (k.at_low m.direct m.lowChild b q)
  let b := Dynamics.take s (y+1)
  have u := r.direct.1.left
  have f := m.direct.1.left
  have i : y < len s := v.bound.trans_eq (code_n _)
  have n : len b = y+1 := List.length_take.trans (min_eq_left i)
  have j : Same (code b) (code s) (y+1) := by unfold b;rw [code_take];exact take_same _ _
  have a' : Input b := input_of (by change (s.val.take _).take _ = _;rw [List.take_take,min_eq_left (by omega),a.first])
    (by intro t h q;rw [same_num j n.ge i (by omega : t < y+1)];exact a.body h (by omega))
  have c : (code s).Child x y := ⟨m.direct.1,fun h t => h.not_ge (m.direct.2 t)⟩
  rw [←same_num j n.ge i (Nat.lt_succ_self _),←same_num j n.ge i (Nat.lt_succ_of_lt f)]
  exact last_value a' (v.transport (j.symm (Nat.lt_succ_self _)))
    (fun ⦃_ _⦄ h t => l h ((j (Nat.lt_succ_self _)).mp t)) (c.change j (Nat.lt_succ_self _)) u n

theorem even_value (a : Input s) (r : Root s x) (z : num s.val x = 8)
    (t : SlotMax (code s) (x+1) 2 secondRow) (v : SlotMax (code s) (x+1) x secondRow) :
    num s.val (x+1) = 13 := by
  have u := r.direct.1.left
  have p : (code s).Peak (x+1) secondRow x := by
    refine ⟨v.bit,?_⟩
    intro g i h
    have b := Nat.lt_succ_iff.mp (Table.lt h)
    refine ⟨?_,fun _ => b⟩
    rcases b.eq_or_lt with rfl|l
    · exact v.high h
    have k := r.direct.2 ((code_order _).interval (touch h) l (Nat.le_succ _))
    rcases k.eq_or_lt with rfl|e
    · exact t.high h
    rcases (Fee.relative a.first).early (code_order _) h e with rfl|rfl
    · exact first_lt.le
    exact le_rfl
  have c : (code s).Child x (x+1) := ⟨touch v.bit,fun l b => l.not_ge (Nat.lt_succ_iff.mp b.lt)⟩
  have g : (code s).Child 2 x := ⟨r.direct.1,fun l b => l.not_ge (r.direct.2 b)⟩
  let b := Dynamics.take s (x+2)
  have i : x+1 < len s := p.bound.trans_eq (code_n _)
  have n : len b = x+2 := List.length_take.trans (min_eq_left i)
  have j : Same (code b) (code s) (x+2) := by unfold b;rw [code_take];exact take_same _ _
  have q := bad_digit n (a.strong.take (by omega) i) (p.transport (j.symm (by omega)))
    (c.change j (by omega)) (g.change j (by omega))
  rw [same_num j n.ge i (by omega : x+1 < x+2),same_num j n.ge i (by omega : x < x+2),
    same_num j n.ge i (by omega : 2 < x+2),z,a.four] at q
  exact q
end R5ZStableLineY
