import R5ZPhysResumed

/-! 恰好支付到本最高额时，实价中必有晚外号，非空插号严格增加该价。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {w d z x p i j k : ℕ} {c a : Column} {R T : Row Key} {Q : List Key}

theorem fixed_atom {a : GAtom (Bool × ℕ)} (hd : 0 < d)
    (eq : GAtom.map (kappaLabel w d 1) a = a) : GAtom.map (kappaLabel w 1 1) a = a := by
  obtain ⟨i,j,k⟩ := a
  induction k using WithBot.recBotCoe with
  | bot => rfl
  | coe k =>
    have y : kappaLabel w d 1 k = k := WithBot.coe_injective
      (congrArg (fun v => (ofLex (ofLex v).2).2) eq)
    have t : kappaLabel w 1 1 k = k := by
      rw [old_label]
      intro e
      by_contra! h
      rw [kappaLabel,if_pos ⟨e,h⟩,one_mul] at y
      have t : k.2 + d = k.2 := congrArg Prod.snd y;omega
    exact congrArg (fun q : Bool × ℕ => ((i,j,(↑q : WithBot (Bool × ℕ))) : GAtom (Bool × ℕ))) t

theorem fees_inc (w d : ℕ) (Q : List Key) : Q ≤ fees w d Q := by
  apply pointwise
  intro i b g
  exact ⟨_,by rw [fees,List.getElem?_map,g];rfl,key_le_kappa_G6 w d 1 b⟩

theorem fees_grow (hd : 0 < d) (late : ¬Early w Q) : Q < fees w d Q := by
  apply (fees_inc _ _ _).lt_of_ne
  intro e
  apply late
  intro k m
  apply (early_represented w k).mp
  apply (early_atoms w k).mpr
  have t := List.map_inj_left.mp (show Q.map (kappa w d 1) = Q.map id by rw [List.map_id];exact e.symm) k m
  have g := congrArg gword (show kappa w d 1 k = k from t)
  rw [kappa,gword_map] at g
  intro a b
  exact fixed_atom hd (List.map_inj_left.mp (g.trans (List.map_id _).symm) a b)

theorem mark_late (m : mark R = some i) (p0 : PhysBT.parent R i = some p) (le : x ≤ p) :
    ¬Early x (due R i) := by
  intro early
  have y := (mark_spec m).2
  rw [PhysBT.parent] at p0
  obtain ⟨b,g,rfl⟩ := Option.map_eq_some_iff.mp p0
  rw [unpaid,g] at y
  change fine b.1 (due R i) = true at y
  have e : Early b.1 (due R i) := by
    intro k u
    obtain ⟨H,rfl⟩ := early k u
    exact ⟨_,(key_remount le H).symm⟩
  rw [no_fine e] at y;contradiction

/-- 不丢弃已被实际累加吸收的列内容。首段的费用词本身达到 Q。 -/
def Pays (R : Row Key) (x : ℕ) (Q : List Key) : Prop :=
  ∃ U, bill x U <+: R ∧ Q ≤ U

theorem Pays.moved {d : ℕ} (u : Pays (priceRow (x+1) a) x Q) :
    Pays (priceRow (x+d+1) (move x d a)) (x+d) (fees x d Q) := by
  obtain ⟨U,⟨D,e⟩,l⟩ := u
  refine ⟨fees x d U,⟨PhysBT.moved x d D,?_⟩,?_⟩
  · have y := moved_inner d (Nat.le_succ x) a
    unfold PhysBT.row at y
    rw [show x.succ+d = x+d+1 by omega] at y
    have b := moved_bill x d x U
    rw [show shiftVal x d x = x+d by rw [shiftVal,if_pos le_rfl]] at b
    rw [y,← e,b,PhysBT.moved,List.map_append]
  rw [← not_lt,fees_lt];exact l.not_gt

theorem Pays.weaken (m : Pays R x Q) {U : List Key} (l : U ≤ Q) : Pays R x U := by
  obtain ⟨V,a,g⟩ := m;exact ⟨V,a,l.trans g⟩

theorem min_pays (start : x < z) (well : Earlier z c) (paid : Pays (priceRow (x+1) a) x Q)
    (m : mark (priceRow z c) = some i) (l : due (priceRow z c) i ≤ Q)
    (par : due (priceRow z c) i = Q → ∃ p, PhysBT.parent (priceRow z c) i = some p ∧ x ≤ p)
    (tail : Stack) : forest (closeLevel z c) ≤ shift x (z-x) (forest (a::tail)) := by
  have grow : due (priceRow z c) i < fees x (z-x) Q := by
    rcases l.eq_or_lt with rfl|less
    · obtain ⟨p,g,le⟩ := par rfl
      exact fees_grow (by omega) (mark_late m g le)
    exact less.trans_le (fees_inc _ _ _)
  have p := paid.moved (d := z-x)
  rw [Nat.add_sub_of_le start.le] at p
  obtain ⟨U,⟨D,t⟩,lt⟩ := p
  rw [close_eq]
  cases v : nextMin z c with
  | none => exact empty_le_D3 _
  | some b =>
    obtain ⟨j,n,r⟩ := next_row v
    obtain rfl := Option.some.inj (n.symm.trans m)
    change forest (b :: _) ≤ forest (move x (z-x) a :: _)
    refine le_of_lt (head_lt ?_ _ _)
    rw [single_price (z+1),r,← t,minRow]
    apply higher_bill _ (grow.trans_le lt)
    apply short_early
    intro a u
    obtain ⟨y,mw,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop u)
    exact well y mw

end R5Z.Phys
