import R5ZFrontProtectPrefix
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}
variable {w d q : ℕ} {l : Column} {full : Prop}

theorem BackTo.shift (le : w ≤ x) (k : BackTo x R) (d : ℕ) : BackTo (x+d) (R.map (move w d)) := by
  obtain ⟨c,T,p,rfl,u,l⟩ := k
  exact ⟨_,_,_,rfl,(first_moved w d).mpr u,by rw [shiftVal];split <;> omega⟩

theorem pivot (form : Formed V) (fin : Closes A (project w V) G)
    (eq : G.cols = P ++ c::U) (pay : paysFirst c p) (low : p ≤ x) (z : x+1 < A.length+P.length) :
    ∃ R, V.cols = P.map (move w 1) ++ R ∧ BackTo (x+1) R := by
  have ne : G ≠ Tree.empty := by rintro rfl;simp [Tree.empty,Tree.cols] at eq
  obtain ⟨B,l,r,J,q,H,a,R,rfl,k,u⟩ := last_origin form (.inr fin) ne
  obtain ⟨K,_,_,end0⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := end0.split
  rcases locate eq with ⟨W,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨W,rfl,y⟩
  · refine ⟨_,?_,_,W.map (move w 1) ++ (move w 1 l ++ (q,H)::a)::R,_,rfl,(first_moved w 1).mpr pay,by rw [shiftVal];split <;> omega⟩
    change (P ++ c::W).map _ ++ _ = _
    rw [List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  · refine ⟨_,rfl,?_⟩
    cases l with
    | nil =>
      have h : r = p := Option.some.inj pay
      have y : q = shiftVal w 1 r ∨ q = r := by
        cases k with
        | found _ k => exact k.elim (fun t => .inr (t.1.trans t.2.1.symm)) (fun t => .inl t.1)
        | whole y => exact .inl y
      exact ⟨_,_,q,rfl,rfl,by unfold shiftVal at y;split at y <;> omega⟩
    | cons v l =>
      have h : v.1 = p := Option.some.inj pay
      exact ⟨_,_,shiftVal w 1 v.1,rfl,rfl,by rw [shiftVal];split <;> omega⟩
  rcases tail with rfl|rfl
  · simp at y
  have m : (closeLevel (A.length+B.length) (l ++ [(r,K)]))[W.length]? = some c := by
    rw [y,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  obtain ⟨_,f⟩ := chain_step m
  have e := Option.some.inj (pay.symm.trans (next_first f))
  simp only [List.length_append,List.length_singleton] at z
  omega

theorem move_back (gap : Gap w d A B) (old : Invariant B V s full) (lt : w < A.length)
    (er : Early w s) (root : ∀ z, A.length=z+1 → Public B (z+d)) (sync : HistEntry.Sync w d A B s)
    (pos : (A ++ U).length = x+1) (pub : Public (A ++ U) x) (gate : port (PhysBT.read (A ++ U) x) s = true)
    (sc : Scanned x s P) (src : ∃ T, V.cols = (U ++ P).map (move w d) ++ T ∧ (full ∨ BackTo (x+d) T))
    (f : Formed (forest P)) (se : Sealed (A ++ U) (forest P))
    (g : Port) (gx : g.x = x) (gs : g.s = s) : Protected g (A ++ U) (forest P) (forest P) := by
  have l : w ≤ x := by rw [List.length_append] at pos;omega
  obtain ⟨T,e,k⟩ := src
  rw [List.map_append,List.append_assoc] at e
  obtain ⟨j,h,u⟩ := raisePort g d
  obtain ⟨K,y,_⟩ := protect_unique g (A ++ U) f
  have bnd := gap.append U
  have q := old _ _ _ _ (bnd.len.trans (by rw [pos];omega)) e (activeShift gap root pos pub)
    (((sync.push gap er U) x pos).1.trans gate) (scanShift er l sc d) k
    (by rw [← Phys.shift_cols];exact shifted_formed _ _ f) (by rw [← Phys.shift_cols];exact bnd.seal.mpr se)
    j (by rw [h,gx]) (u.trans gs)
  rw [Protected,← Phys.shift_cols,betaShift (l.trans_eq gx.symm) h u (gs.symm ▸ er)] at q
  obtain rfl := shift_inj _ _ (close_same (gap_close bnd y) q)
  exact y
end R5ZFrontProtect
