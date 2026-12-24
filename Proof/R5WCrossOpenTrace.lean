import R5WCrossStepStack
import R5WLetterOrderStandard
/-! 规范步迹的每个离层前缀都给出同一标准森林中的可见地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R5WCrossOpen
open OneY.PairPTO.ACA R5WCode R5WInternal R5WBlocks R5WBranches R5WPool R5WHistory
open R5WCrossStep (Follows)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

abbrev line (v n : N) := R.left (node R v n)
abbrev gate (v n : N) := R.left (R.right (node R v n))
abbrev point (v n i : N) := site R (line R v n) (level R v n) i
abbrev numAt (v n i : N) := add R (level R v n) i

open BTBMS BTBMS.Scan BTBMS.Closure R5KRank Encodable
open scoped R5WCode R5WBlocks.Standard
variable {E F : Forest} {π : Route} {p : Line} {s v n i j d : Nat}

def Traced (E : Forest) (s v n : Nat) (π : Route) (p : Line) (F : Forest) :=
  Context E π p F ∧ line StdM v n = code F ∧ level StdM v n = p.length ∧
  (∀ j, ∀ k < p.length, ∀ a, ColAddr.resolve 0 ⟨π,j⟩ k = some a →
    get StdM s k = encode (R4Validity.col ((E.colAt a).getD []))) ∧
  ∀ d < n, ∀ i ≤ gate StdM v d, ∃ ρ q G, Context E ρ q G ∧ line StdM v d = code G ∧
    level StdM v d = q.length ∧ i < G.cols.length ∧
    ∀ j, ColAddr.resolve 0 ⟨π,j⟩ (numAt StdM v d i) = some ⟨ρ,i⟩

theorem from_host {u : ColAddr} {r : Nat} (c : Context E π p F)
    (host : u.resolve 0 (p.length+r) = some ⟨π,r⟩) (h : i ≤ r) :
    u.resolve 0 (p.length+i) = some ⟨π,i⟩ := by
  rcases h.eq_or_lt with rfl|lt
  · exact host
  exact (ColAddr.resolve_of_resolve_lt host (Nat.add_lt_add_left lt _)).symm.trans
    ((ColAddr.resolve_spec 0 ⟨π,r⟩ ⟨π,i⟩ (p.length+i)).mpr ⟨.inr ⟨rfl,lt⟩,c.number i⟩)

theorem host_at (c : Context E π p F) (r a j : Nat) :
    ColAddr.resolve 0 ⟨π ++ [(r,a)],j⟩ (p.length+r) = some ⟨π,r⟩ := by
  let e : EntryAddr := ⟨⟨π,r⟩,a⟩
  rw [← c.number]
  exact EntryAddr.resolve_host (e := e) (c := ⟨π ++ [(r,a)],j⟩) (List.prefix_refl _)

theorem trace (w : Walk StdM (code E) v n) (f : Follows StdM s v n) :
    ∃ π p F, Traced E s v n π p F := by
  suffices ∀ k ≤ n, ∃ π p F, Traced E s v k π p F from this _ le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[],[],E,⟨rfl,rfl,fun i o e => (Nat.not_lt_zero i (ColAddr.resolve_lt e)).elim⟩,
      w.1,level_zero StdM _,fun _ _ l => (Nat.not_lt_zero _ l).elim,
      fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    intro l
    obtain ⟨π,p,F,c,word,base,old,prev⟩ := ih (Nat.le_of_succ_le l)
    let r := gate StdM v k
    let a := StdM.right (StdM.right (node StdM v k))
    have link := w.2 k l
    change r < len StdM (line StdM v k) ∧ a < len StdM (get StdM (line StdM v k) r) ∧
      line StdM v (k+1) = StdM.right (get StdM (get StdM (line StdM v k) r) a) at link
    rw [word,length] at link
    obtain ⟨hr,ha,hn⟩ := link
    rw [cellAt hr,len_col] at ha
    rw [cellAt hr,first_height _ _ ha] at hn
    simp only [R4Validity.entries,List.getElem_map,R4Validity.cell] at hn
    rw [R4Validity.entries,List.length_map] at ha
    have host := host_at c r a
    have here (i) (h : i ≤ r) : get StdM s (p.length+i) = encode (R4Validity.col (F.cols[i]'(h.trans_lt hr))) := by
      have t := (f k l i (Nat.lt_succ_of_le h)).2
      change get StdM s (numAt StdM v k i) = get StdM (line StdM v k) i at t
      rw [numAt,base,add_std,word,cellAt (h.trans_lt hr)] at t;exact t
    have size : (p ++ (R4Validity.enc F).columns.take (r+1)).length = p.length+r+1 := by
      rw [List.length_append,List.length_take,R4Validity.columns,List.length_map,min_eq_left hr,Nat.add_assoc]
    have climb (i) (h : i ≤ r) (j) : ColAddr.resolve 0 ⟨π ++ [(r,a)],j⟩ (p.length+i) = some ⟨π,i⟩ :=
      from_host c (host j) h
    have ctx := c.child (j := r) (k := a) (List.getElem?_eq_getElem hr) (List.getElem?_eq_getElem ha)
    refine ⟨π ++ [(r,a)],_,_,ctx,?_,?_,?_,?_⟩
    · exact hn
    · change level StdM v (StdM.S k) = _
      rw [level_step,base,add_std,size];rfl
    · intro j u hu o res
      rw [size] at hu
      by_cases b : u < p.length
      · rw [← ColAddr.resolve_of_resolve_lt (host j) (by omega : u < p.length+r)] at res
        exact old r u b o res
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp b)
      have t : i ≤ r := by omega
      obtain rfl := Option.some.inj (res.symm.trans (climb i t j))
      rw [c.current (List.getElem?_eq_getElem (t.trans_lt hr))];exact here i t
    intro d hd i hi
    rcases (Nat.le_of_lt_succ hd).eq_or_lt with rfl|lt
    · exact ⟨π,p,F,c,word,base,hi.trans_lt hr,fun j => by rw [numAt,base,add_std];exact climb _ hi j⟩
    obtain ⟨ρ,q,G,t,u,b,g,res⟩ := prev d lt i hi
    refine ⟨ρ,q,G,t,u,b,g,fun j => ?_⟩
    have h := ColAddr.resolve_lt (res r)
    rw [c.number] at h
    rw [← ColAddr.resolve_of_resolve_lt (host j) h];exact res r

theorem visible (t : Traced E s v n π p F) (a : Attached StdM s (level StdM v n) (line StdM v n) s)
    (hj : j < F.cols.length) : Visible E s ⟨π,j⟩ := by
  obtain ⟨c,u,b,old,_⟩ := t
  intro i o res
  rw [← get_std]
  by_cases h : i < p.length
  · exact old j i h o res
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
  have l := ColAddr.resolve_lt res
  rw [c.number] at l
  have g : k < j := Nat.lt_of_add_lt_add_left l
  have r : ColAddr.resolve 0 ⟨π,j⟩ (p.length+k) = some ⟨π,k⟩ :=
    (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,g⟩,c.number _⟩
  obtain rfl := Option.some.inj (res.symm.trans r)
  rw [b,u] at a
  rw [← add_std,a.2.2 k (by rw [length];exact g.trans hj),cellAt (g.trans hj),
    c.current (List.getElem?_eq_getElem (g.trans hj))];rfl
end
end R5WCrossOpen
