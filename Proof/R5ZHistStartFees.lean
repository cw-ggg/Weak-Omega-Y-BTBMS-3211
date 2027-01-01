import R5ZHistStartShape
/-! 实例中的实付界与本根穿越检查。 -/
set_option autoImplicit false
namespace R5Z.HistStart.Bare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem charge_bar (x n : ℕ) : Charge x (x+1) (bar x (n+1)) (budget x (bar x (n+1))) := by
  refine ⟨?_,?_⟩
  · intro i p
    refine le_trans (le_first ?_) (le_max_right _ _)
    refine ⟨_,?_,le_rfl⟩
    rw [initial_bill (line x n).ord (show PhysBT.parent (priceRow (x+1) (bar x (n+1))) 0 = some x by rfl) p le_rfl]
    exact List.take_prefix _ _
  intro v m;rw [(List.mem_replicate.mp m).2];exact limit_empty _ _ _

theorem store : Store [] [] start := by
  constructor
  · intro a m
    have q : bar 0 3 = a := Option.some.inj m
    subst a
    refine limit_cons.mpr ⟨charge_bar 0 2,limit_cons.mpr ⟨⟨?_,?_⟩,limit_empty _ _ _⟩⟩
    · intro i p
      obtain ⟨v,t,h⟩ := Option.map_eq_some_iff.mp p
      obtain ⟨y,k,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? t)
      rw [(List.mem_replicate.mp k).2] at h;contradiction
    intro v k;rw [(List.mem_replicate.mp k).2];exact limit_empty _ _ _
  refine ledger_cons.mpr ⟨?_,ledger_cons.mpr ⟨by simp [Front,forest,Tree.cols],by simp [Ledger]⟩⟩
  intro _ a m
  obtain rfl : bar 1 4 = a := Option.some.inj m
  exact limit_cons.mpr ⟨charge_bar 1 3,limit_empty _ _ _⟩

theorem stack : Orderly 1 start := by
  intro P c T e p h B a H v q F m
  change [bar 0 3,bar 1 4] = _ at e
  cases P with
  | nil => exact (Nat.lt_or_ge q 1).imp_left (fun u => by omega)
  | cons b P =>
    cases P with
    | nil =>
      obtain ⟨_,rfl,_⟩ := List.cons.inj e |>.imp_right List.cons.inj
      have t : 1 = p := Option.some.inj h
      simp;omega
    | cons => simp at e

theorem pass : Passing [] [] start := by
  intro B c H i v _ p f _ through
  rcases v.cases' with ⟨T,e,rfl⟩|⟨P,a,T,q,F,U,e,m,u,rfl⟩
  · cases B with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      obtain rfl : 0 = p := Option.some.inj f
      cases through <;> omega
    | cons d B =>
      cases B with
      | nil =>
        obtain ⟨_,_,rfl⟩ := List.cons.inj e |>.imp_right List.cons.inj
        exact empty_le_D3 _
      | cons => simp at e
  have g : a ∈ [bar 0 3,bar 1 4] := by rw [e];simp
  rcases List.mem_cons.mp g with rfl|k
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2;exact (empty_no_place u).elim
  obtain rfl := List.mem_singleton.mp k
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2;exact (empty_no_place u).elim

end R5Z.HistStart.Bare
