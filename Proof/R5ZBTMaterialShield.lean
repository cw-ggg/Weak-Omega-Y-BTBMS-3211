import R5ZBTMaterialStandard

/-! 片内非空查询不越过直接单裸，活动宿主也适用。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {r p i n : ℕ} {s t : Stack} {c a : Column} {F E : Forest} {m : Mark} {v : Visible}

def Shield (r : ℕ) (v : Visible) := ∀ i : ℕ, ∀ q : List Key, q ≠ [] → ∀ p, respond i v q = some p → r ≤ p

def High (r : ℕ) (c : Column) := ∀ e ∈ c, r ≤ e.1

theorem shield_high (h : High r c) {o : Option ℕ} (l : ∀ i, o = some i → r ≤ i) : Shield r (c,o) := by
  intro i q _ p t
  unfold respond at t;dsimp only at t
  generalize pos (priceRow i c) q = k at t
  cases e : c[k]? with
  | none => rw [e] at t;exact l p t
  | some a =>
    rw [e] at t
    obtain rfl := Option.some.inj (show some a.1 = some p from t)
    exact h _ (List.mem_of_getElem? e)

theorem raised_high (r : ℕ) (a : Column) : High r (raiseCol r a) := by
  rw [raiseCol,treeMapCol_eq_map];intro e m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m;simp [push,shiftVal]

theorem shield_paint (r p : ℕ) (a : Column) : Shield r (whole (paint r p a)) := by
  by_cases n : a = []
  · subst a;rw [paint_nil]
    intro i q ne j h
    obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil ne
    have t : (Tree.empty : Key) ≤ y := by
      cases y with
      | node xs => cases xs with
        | nil => exact le_rfl
        | cons => exact le_of_lt (by rfl)
    have e : cursor [Tree.empty] (y::ys) = 1 := by
      rcases t.eq_or_lt with rfl|g <;> simp [cursor, *]
    change (((bare p)[cursor [Tree.empty] (y::ys)]?).map Prod.fst).or none = some j at h
    rw [e] at h;contradiction
  rw [paint_ne n];exact shield_high (raised_high _ _) fun _ e => nomatch e

theorem raised_active {es ts : Column} (e : raiseCol r a = es ++ (p,F) :: ts) :
    Shield r (active es p) ∧ ∃ G, F = shift 0 r G := by
  have u : (p,F) ∈ raiseCol r a := by rw [e];simp
  refine ⟨shield_high (fun _ m => raised_high _ _ _ (by rw [e];exact List.mem_append_left _ m))
    (fun j h => (Option.some.inj h) ▸ (show r ≤ p from raised_high _ _ _ u)),?_⟩
  rw [raiseCol,treeMapCol_eq_map] at u
  obtain ⟨⟨q,G⟩,_,z⟩ := List.mem_map.mp u;exact ⟨G,(Prod.mk.inj z).2.symm⟩

theorem raised_visit (e : m ∈ visits n (shift 0 r F)) : (∀ v ∈ m.before, Shield r v) ∧ High r m.current := by
  induction n generalizing m F with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨bs,c,cs,h,k⟩ := visit_iff.mp e
    have g (d : Column) (t : d ∈ bs ++ c::cs) : ∃ a, d = raiseCol r a := by
      rw [← h,shift,ker_map_cols] at t;obtain ⟨_,_,rfl⟩ := List.mem_map.mp t;exact ⟨_,rfl⟩
    have b : ∀ v ∈ bs.map R5ZSupportBT.whole, Shield r v := by
      intro v m;obtain ⟨d,t,rfl⟩ := List.mem_map.mp m
      obtain ⟨a,rfl⟩ := g d (List.mem_append_left _ t)
      exact shield_high (raised_high _ _) fun _ k => nomatch k
    obtain ⟨a,rfl⟩ := g c (by simp)
    rcases k with ⟨es,p,G,ts,w,l,j,rfl⟩|⟨_,rfl⟩
    · obtain ⟨s,H,rfl⟩ := raised_active l
      obtain ⟨t,q⟩ := ih j
      exact ⟨by simp only [Mark.extend,List.forall_mem_append,List.forall_mem_singleton];exact ⟨⟨b,s⟩,t⟩,q⟩
    exact ⟨b,raised_high _ _⟩

theorem shield_stop (b : ∀ v ∈ m.before, Shield (s.length+1) v) (y : (m.extend s).pays = true) :
    ¬High (s.length+1) m.current := by
  obtain ⟨a,l,w⟩ := (pays_iff _).mp y
  have u : a ∈ m.current := List.mem_of_mem_getLast? l
  have z {i : ℕ} : amount (priceRow i m.current) ≠ [] := by
    let r := keys (priceRow i m.current)
    have t : 0 < r.length := by simp [r,keys,priceRow,List.length_pos_iff,List.ne_nil_of_mem u]
    obtain ⟨ds,z,k⟩ := (List.eq_nil_or_concat r).resolve_left (List.length_pos_iff.mp t)
    change nu r ≠ [];rw [k,List.concat_eq_append,nu,List.foldl_append];simp
  intro h
  have g := h a u
  change Walk 1 (s ++ m.before) (amount (priceRow _ m.current)) a.1 at w
  generalize a.1 = i at g w
  clear u l h
  induction w with
  | done => omega
  | @next j k d e t _ ih =>
    rw [List.getElem?_append_right (by omega)] at e
    exact ih (b d (List.mem_of_getElem? e) _ _ z _ t)
end R5ZBTMaterial
