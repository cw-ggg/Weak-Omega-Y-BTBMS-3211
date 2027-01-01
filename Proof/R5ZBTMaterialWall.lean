import R5ZBTMaterialSite
import R5ZPhysSibling

/-! 非空查询在单裸处耗尽，同胞次序排除同挂点的强列。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {r i j k p q : ℕ} {E F : Forest} {c o : ColAddr} {a : Column}

def Wall (E : Forest) (r : ℕ) (c : ColAddr) := ∀ i o, r ≤ i → c.resolve 0 i = some o →
  (∃ p, E.colAt o = some (bare p)) ∨ (∀ p ∈ parents E o, r ≤ p)

theorem Wall.next (h : Wall E r c) (v : (∃ p, E.colAt c = some (bare p)) ∨
    (∀ p ∈ parents E c, r ≤ p)) {d : ColAddr} (n : d.num 0 = c.num 0 + 1)
    (t : d.resolve 0 (c.num 0) = some c) : Wall E r d := by
  intro i o l e
  have u := ColAddr.resolve_lt e
  rcases (show i ≤ c.num 0 by omega).eq_or_lt with eq|lt
  · rw [eq] at e;obtain rfl := Option.some.inj (e.symm.trans t);exact v
  exact h i o l ((ColAddr.resolve_of_resolve_lt t lt).trans e)

theorem Wall.path (h : Wall E r c) {W : List (WithTop Key)} (ne : W ≠ []) (ord : Noninc W)
    (s : r ≤ i) (w : Path E (actualKeys E) c W i j) : r ≤ j := by
  induction w with
  | refl => exact s
  | tail _ step ih =>
    obtain ⟨o,e,g⟩ := step
    rcases h _ _ ih e with ⟨p,t⟩|l
    · obtain ⟨y,V,rfl⟩ := List.exists_cons_of_ne_nil ne
      have low : (↑(Tree.empty : Key) : WithTop Key) ≤ y := by
        induction y using WithTop.recTopCoe with
        | top => exact le_top
        | coe z =>
          apply WithTop.coe_le_coe.mpr
          cases z with
          | node cs => cases cs with
            | nil => exact le_rfl
            | cons => exact le_of_lt (by rfl)
      have z := cursor_singleton_cons (↑(Tree.empty : Key) : WithTop Key) y V ord
      have eq : cursor [↑(Tree.empty : Key)] (y::V) = 1 :=
        low.eq_or_lt.elim (fun x => (z.2.1 x).1) (fun x => (z.1 x).1)
      have t' : actualKeys E o = [↑(Tree.empty : Key)] := by rw [actualKeys,t];rfl
      rw [Scan.resp,t',eq,t] at g;contradiction
    rw [Scan.resp_eq_parents] at g
    exact l _ (List.mem_of_getElem? g)

theorem Wall.high (h : Wall E r c) (std : IsStd E) (a : (parents E c)[0]? = some p)
    (s : r ≤ p) : ∀ q ∈ parents E c, r ≤ q := by
  intro q m
  obtain ⟨k,g⟩ := List.mem_iff_getElem?.mp m
  clear m
  induction k generalizing q with
  | zero => rwa [← Option.some.inj (a.symm.trans g)]
  | succ k ih =>
    have l := (List.getElem?_eq_some_iff.mp g).1
    have len : (parents E c).length = (actualKeys E c).length := by simp [parents,actualKeys]
    have j : k < (parents E c).length := by omega
    have f := List.getElem?_eq_getElem j
    have path := (std_inL std).2.2.2.1 c (mem_colAddrs_of_parents g) _ _ g
    rw [if_neg (by omega),Nat.add_sub_cancel,f,Option.getD_some] at path
    exact h.path (boundary_ne_nil (by omega : k < (actualKeys E c).length))
      (cutQuery_noninc _ _) (ih _ f) path

theorem equal_parent (std : IsStd E) (t : E.colAt o = some (bare p))
    (e : c.resolve 0 r = some o) (a : (parents E c)[0]? = some q)
    (l : p ≤ q) (u : q < r) : q = p := by
  have h := std_inL std
  have w := base_interval h (previous_paid h a) u.le (show r ≤ c.num 0 - 1 by
    have k := ColAddr.resolve_lt e;omega)
  obtain ⟨x,⟨v,g,z⟩,k⟩ := w.cases_head.resolve_left u.ne'
  obtain rfl := Option.some.inj (g.symm.trans e)
  rw [Scan.resp_eq_parents,cursor_nil_right,parents,t] at z
  obtain rfl := Option.some.inj (show some p = some x from z)
  exact (path_le h.1 k).antisymm l

theorem bare_sibling (std : IsStd E) (t : E.colAt o = some (bare p))
    (e : c.resolve 0 r = some o) (a : (parents E c)[0]? = some p) :
    E.colAt c = some (bare p) := by
  have l := native_sibling std a e (by rw [parents,t];rfl)
  obtain ⟨d,rfl'⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents a))
  rw [parents,rfl',Option.getD_some] at a
  cases d with
  | nil => contradiction
  | cons h ds =>
    obtain ⟨q,H⟩ := h
    obtain rfl := Option.some.inj (show some q = some p from a)
    rw [row,row,R5Z.Phys.raw,R5Z.Phys.raw,t,rfl',Option.getD_some,Option.getD_some] at l
    have v := cons_cases (show toLex (q,relKey (c.num 0) H) :: tokens (priceRow (c.num 0) ds) ≤
      [toLex (q,(Tree.empty : Key))] from l)
    have h : ¬ relKey (c.num 0) H < Tree.empty := by
      cases H with
      | node xs => cases xs with
        | nil => exact lt_irrefl _
        | cons => exact (show Tree.empty < relKey _ _ by rfl).not_gt
    obtain ⟨y,z⟩ := v.resolve_left (by rw [Prod.Lex.lt_iff];simp [h])
    have f : H = Tree.empty := relKey_injective (c.num 0) (congrArg Prod.snd (toLex.injective y))
    subst H
    cases ds with
    | nil => exact rfl'
    | cons => exact ((List.nil_lt_cons _ _).not_ge z).elim

end R5ZBTMaterial
