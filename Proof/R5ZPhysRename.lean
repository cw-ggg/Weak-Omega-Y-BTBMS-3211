import R5ZPhysMinimum
import R5ZPhysBTNames

/-! 严格移号保持每一件外名的早晚，保持纯档次数与最低末件，故真实未满标记不变。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {w d z x p i : ℕ} {c a : Column} {R : Row Key} {Q : List Key}

theorem early_atoms (x : ℕ) (h : Key) : early x h = true ↔
    ∀ a ∈ gword h, GAtom.map (kappaLabel x 1 1) a = a := by
  rw [early,decide_eq_true_eq,kappa,← gword_injective.eq_iff,gword_map]
  exact (List.map_inj_left (g := id)).symm.trans (by rw [List.map_id]) |>.symm

theorem old_label (x : ℕ) (y : Bool × ℕ) : kappaLabel x 1 1 y = y ↔ (y.1 = false → y.2 < x) := by
  obtain ⟨s,j⟩ := y
  cases s <;> simp [kappaLabel,not_le]

theorem old_atom (w d x : ℕ) (a : GAtom (Bool × ℕ)) :
    GAtom.map (kappaLabel (shiftVal w d x) 1 1) (GAtom.map (kappaLabel w d 1) a) =
    GAtom.map (kappaLabel w d 1) a ↔ GAtom.map (kappaLabel x 1 1) a = a := by
  obtain ⟨i,j,k⟩ := a
  induction k using WithBot.recBotCoe with
  | bot => rfl
  | coe k =>
    suffices e : kappaLabel (shiftVal w d x) 1 1 (kappaLabel w d 1 k) = kappaLabel w d 1 k ↔
        kappaLabel x 1 1 k = k by
      have eq (a b : Bool × ℕ) : ((i,j,(↑a : WithBot (Bool × ℕ))) : GAtom (Bool × ℕ)) =
          ((i,j,(↑b : WithBot (Bool × ℕ))) : GAtom (Bool × ℕ)) ↔ a = b :=
        ⟨fun t => WithBot.coe_injective (congrArg (fun v => (ofLex (ofLex v).2).2) t),fun t => t ▸ rfl⟩
      exact (eq _ _).trans (e.trans (eq _ _).symm)
    rw [old_label,old_label]
    obtain ⟨s,j⟩ := k
    cases s
    · by_cases v : w ≤ j <;> simpa [kappaLabel,shiftVal,v] using (ker_shiftVal_strictMono w d).lt_iff_lt (a := j) (b := x)
    · simp [kappaLabel]

theorem moved_early (w d x : ℕ) (h : Key) :
    early (shiftVal w d x) (kappa w d 1 h) = early x h := by
  rw [Bool.eq_iff_iff,early_atoms,early_atoms,kappa,gword_map,List.forall_mem_map]
  exact forall_congr' fun a => forall_congr' fun _ => old_atom _ _ _ _

theorem moved_duo (w d : ℕ) : Tree.mapCol (kappaLabel w d 1) duo = duo := rfl

theorem moved_pure (w d j : ℕ) : kappa w d 1 (pureFee j) = pureFee j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [kappa,pureFee,List.replicate_succ,Tree.map,Tree.mapCols,moved_duo] at ih ⊢
    rw [Tree.node.inj ih]

theorem moved_floor (w d j x : ℕ) :
    kappa w d 1 (floorFee j x) = floorFee j (shiftVal w d x) := by
  induction j with
  | zero => by_cases b : w ≤ x <;>
      simp [kappa,floorFee,Tree.map,Tree.mapCols,Tree.mapCol,kappaLabel,shiftVal,b,Tree.empty]
  | succ j ih =>
    simp only [kappa,floorFee,List.replicate_succ,List.cons_append,Tree.map,Tree.mapCols,moved_duo] at ih ⊢
    rw [Tree.node.inj ih]

theorem moved_degree (w d : ℕ) (h : Key) : degree (kappa w d 1 h) = degree h := by
  obtain ⟨R⟩ := h
  induction R with
  | nil => rfl
  | cons a R ih =>
    have eq : Tree.mapCol (kappaLabel w d 1) a = duo ↔ a = duo := by
      have b := (kappa_strictMono w d 1).injective.eq_iff (a := .node [a]) (b := pureFee 1)
      rw [moved_pure] at b
      simpa [kappa,Tree.map,Tree.mapCols,pureFee] using b
    simp only [degree,kappa,Tree.map,Tree.mapCols,Tree.cols,List.takeWhile_cons,decide_eq_true_eq,eq] at ih ⊢
    split <;> simp [ih]

theorem moved_positive (w d : ℕ) (h : Key) : positivePure (kappa w d 1 h) = positivePure h := by
  have b := (kappa_strictMono w d 1).injective.eq_iff (a := h) (b := pureFee (degree h))
  rw [moved_pure] at b
  have e := (kappa_strictMono w d 1).injective.eq_iff (a := h) (b := .empty)
  rw [show kappa w d 1 .empty = .empty by rfl] at e
  simp only [positivePure,moved_degree,b,e,ne_eq]

theorem moved_unpaid_tail (w d : ℕ) (Q : List Key) : unpaidTail (fees w d Q) = unpaidTail Q := by
  rcases Q with _|⟨a,_|⟨b,s⟩⟩
  · rfl
  · simp [unpaidTail,fees,moved_positive]
  · rfl

theorem moved_fine (w d p : ℕ) (Q : List Key) : fine (shiftVal w d p) (fees w d Q) = fine p Q := by
  have e : early (shiftVal w d p) ∘ kappa w d 1 = early p := funext (moved_early w d p)
  rw [fine,fine,fees,List.dropWhile_map,e]
  cases Q.dropWhile (early p) with
  | nil => rfl
  | cons a T =>
    have b := (kappa_strictMono w d 1).injective.eq_iff (a := a) (b := floorFee (degree a) p)
    rw [moved_floor] at b
    simp only [List.map_cons,moved_degree,b]
    split
    · exact moved_unpaid_tail _ _ _
    rfl

theorem moved_unpaid (w d : ℕ) (R : Row Key) (i : ℕ) : unpaid (moved w d R) i = unpaid R i := by
  rw [unpaid,unpaid]
  simp only [moved,List.getElem?_map]
  cases g : R[i]? with
  | none => rfl
  | some a =>
    exact (congrArg (fine (shiftVal w d a.1)) (moved_due w d R i)).trans (moved_fine _ _ _ _)

theorem moved_mark (w d : ℕ) (R : Row Key) : mark (moved w d R) = mark R := by
  rw [mark,mark,funext (moved_unpaid w d R),moved,List.length_map]

end R5Z.Phys
