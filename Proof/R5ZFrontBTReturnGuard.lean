import R5ZFrontBTReturnAddress
import R5ZStableProtectBTPass

/-! 双裸之后尚无外号时，严格两裸询问不能穿过入口。故随后的公用动作不改本出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
open R5ZSupportBT (word_remove shrink old spanBefore removeBase)
open R5ZStableProtectBT (Pre ReadGuard)
open R5ZStableManyBT (RowsOK ScanTo scan_rows)
open R5Z.HistRun (Fit fit_append fit_cons fit_shift unpack)
variable {A B P R T U : Stack} {z p u i : ℕ} {b c : Column} {F G H V X : Forest}

def Blocked (z : ℕ) (A : Stack) := 0 < z ∧ z ≤ A.length ∧
  ∀ i, z ≤ i → i < A.length → ∀ q, PhysBT.send (PhysBT.read A i) two = some q → z ≤ q

theorem Blocked.off (a : Blocked z A) (h : z ≤ i) (l : i < A.length) : ¬ Public A i := by
  intro g
  induction g with
  | stop => exact (a.1.not_ge h)
  | @next j q v r _ ih => exact ih (a.2.2 _ h l q r) (v.trans l)

theorem block_duo (h : 0 < A.length) (u p : ℕ) : Blocked A.length (A ++ [duo u p]) := by
  refine ⟨h,by simp,?_⟩
  intro i l k q e
  have eq : i = A.length := by simp at k;omega
  subst i
  rw [PhysBT.read,List.getElem?_append_right le_rfl,Nat.sub_self,PhysBT.send,if_neg (lt_irrefl _)] at e
  have eq : keys (PhysBT.row A.length (duo u p)) = two := rfl
  change g (PhysBT.row A.length (duo u p)) two = some q at e
  have posEq : pos (PhysBT.row A.length (duo u p)) two = 2 := by rw [pos,eq];simp [cursor,two,cursor_nil_right]
  rw [g,rest,posEq] at e;contradiction

theorem Blocked.add (a : Blocked z A) (t : ∀ e ∈ c, z ≤ e.1) : Blocked z (A ++ [c]) := by
  refine ⟨a.1,by simp;have := a.2.1;omega,?_⟩
  intro i h l q e
  rcases lt_or_ge i A.length with k|k
  · rw [PhysBT.read,List.getElem?_append_left k] at e;exact a.2.2 i h k q e
  have eq : i = A.length := by simp at l;omega
  subst i
  rw [PhysBT.send,if_neg (lt_irrefl _),PhysBT.read,List.getElem?_append_right le_rfl,Nat.sub_self,
    g,rest,List.head?_drop] at e
  obtain ⟨v,m,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨d,b,rfl⟩ := List.mem_map.mp (show v ∈ priceRow A.length c from List.mem_of_getElem? m)
  exact t d b

theorem sat_row (m : ∃ e ∈ c, e.1 < z) (R T : Stack) :
    removeBase z (forest (c::R)) = removeBase z (forest (c::T)) := by
  obtain ⟨⟨p,V⟩,a,h⟩ := m
  obtain ⟨l,y,rfl⟩ := List.mem_iff_append.mp a
  obtain ⟨L,r⟩ := final_layout 0 [] l
  have d (W : Stack) : gword (forest ((l ++ (p,V)::y)::W)) = L ++ finalAtom 0 l p ::
      (gwordAt 1 V ++ (gwordLater 0 y ++ gwordCols 0 W)) := by
    rw [show gword (forest ((l ++ (p,V)::y)::W)) = gwordAt 0 (forest ([] ++ (l ++ (p,V)::y)::W)) from rfl,
      full_layout,r,List.append_assoc,List.cons_append]
  apply gword_injective
  rw [word_remove,word_remove,d,d,saturated (w:=p) h (final_parent _ _ _) L (gwordAt 1 V ++ (gwordLater 0 y ++ gwordCols 0 R)),
    saturated (w:=p) h (final_parent _ _ _) L (gwordAt 1 V ++ (gwordLater 0 y ++ gwordCols 0 T))]

theorem shrink_cons (n : ℕ) (a : Atom) (s : List Atom) : shrink n (a::s) =
    if old n a then [GAtom.map (·-n) a] else GAtom.map (·-n) a :: shrink n s := by
  have f : spanBefore n (a::s) = if old n a then 1 else spanBefore n s+1 := rfl
  rw [shrink,f];split <;> rfl

theorem shrink_congr {s t : List Atom} (h : shrink z s = shrink z t) (l : List Atom) :
    shrink z (l ++ s) = shrink z (l ++ t) := by
  induction l with
  | nil => exact h
  | cons a l ih => rw [List.cons_append,List.cons_append,shrink_cons,shrink_cons,ih]

theorem untouched (a : Blocked z A) (h : Pre ReadGuard A R T) :
    removeBase z (forest T) = removeBase z (forest R) := by
  induction h with
  | nil => rfl
  | @cons A R T U b r _ _ _ ih =>
    by_cases m : ∃ e ∈ b, e.1 < z
    · exact sat_row m _ _
    push Not at m
    have p := a.add m
    have g := (r.resolve_right (fun q => p.off a.2.1 (by simp) q.1)).2
    subst T
    have u := congrArg gword (ih p)
    rw [word_remove,word_remove] at u
    apply gword_injective
    rw [word_remove,word_remove,forest,forest,show b::U = [b] ++ U from rfl,show b::R = [b] ++ R from rfl,
      R5ZBTFirst.gword_append,R5ZBTFirst.gword_append];exact shrink_congr u _

theorem at_cons : At z (forest (b::R)) X ↔
    (∃ u p, b = duo u p ∧ X = cutBody z (forest R)) ∨
    (∃ p F, (p,F) ∈ b ∧ At (z+1) F X) ∨ At (z+1) (forest R) X := by
  constructor
  · intro a
    rcases a.split with ⟨B,u,p,T,e,h⟩|⟨B,c,T,p,F,e,m,g⟩
    · cases B with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact .inl ⟨_,_,rfl,h.trans (cut_eq _ _).symm⟩
      | cons d B =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact .inr (.inr ⟨_,_,_,_,here _ _ _ _,by rw [h,List.length_cons,show z+(B.length+1)=z+1+B.length by omega]⟩)
    cases B with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact .inr (.inl ⟨_,_,m,g⟩)
    | cons d B =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      rw [List.length_cons,show z+(B.length+1)=z+1+B.length by omega] at g
      exact .inr (.inr (g.inside m _))
  rintro (⟨u,p,rfl,rfl⟩|⟨p,F,m,g⟩|v)
  · exact ⟨_,_,_,_,here z [] _ _,cut_eq _ _⟩
  · exact At.inside (P:=[]) m g R
  exact At.prepend (P:=[b]) v

theorem join_suffix (m : Contains z F G) (f : Fit z V) :
    Contains z (forest (F.cols ++ (shift z F.cols.length V).cols))
      (forest (G.cols ++ (shift z G.cols.length V).cols)) := by
  intro X v n
  rcases v.separate f with y|y
  · rw [unpack] at y
    obtain ⟨Y,b,s⟩ := m X y n
    obtain ⟨Z,g,a⟩ := b.extend (G:=forest (G.cols ++ (shift z G.cols.length V).cols)) (List.prefix_append _ _)
    exact ⟨_,g,s.trans a⟩
  exact ⟨_,(y.moveMany le_rfl G.cols.length).prepend,List.prefix_refl _⟩

theorem guard_from (d : RowsOK A (forest (b::R))) (r : ReadGuard A b R T) :
    Contains (A.length+1) (forest T) (forest R) := by
  rcases r with ⟨_,rfl⟩|⟨g,J,V,⟨L,e,rfl⟩,eq,rfl⟩
  · exact fun _ y _ => ⟨_,y,List.prefix_refl _⟩
  obtain ⟨s,en,store,_⟩ := d.enter g
  have rank := d.inside.legal.2.2
  rw [List.length_append,List.length_singleton] at rank
  have ph := HistLocal.physical s en rank store e
  have y := execute_from s.host s.entry e (fun t m => (ph.each t m).1)
  have f := (fit_cons.mp d.legal.1).2
  rw [eq] at f
  have a := (fit_append.mp f).2
  rw [unpack,fit_shift le_rfl] at a
  conv => rhs; rw [eq]
  exact join_suffix y a

theorem pre_from (d : RowsOK A (forest R)) (pre : Pre ReadGuard A R U) (lo : 0 < A.length) :
    Contains A.length (forest U) (forest R) := by
  induction pre with
  | nil => exact fun _ a _ => ⟨_,a,List.prefix_refl _⟩
  | @cons A R T U b r _ next _ ih =>
    intro X v n
    rcases at_cons.mp v with ⟨u,p,rfl,rfl⟩|k|k
    · have m := block_duo lo u p
      obtain rfl := (r.resolve_right (fun g => m.off le_rfl (by simp) g.1)).2
      exact ⟨_,at_cons.mpr (.inl ⟨u,p,rfl,congrArg top (untouched m next)⟩),List.prefix_refl _⟩
    · exact ⟨_,at_cons.mpr (.inr (.inl k)),List.prefix_refl _⟩
    have scan : ScanTo A (b::R) (A ++ [b]) T := by
      rcases r with ⟨off,rfl⟩|⟨on,J,F,⟨_,e,rfl⟩,sp,rfl⟩
      · exact .pass .start off
      exact .apply .start on e sp
    have y := ih (scan_rows d scan) (by simp)
    rw [List.length_append,List.length_singleton] at y
    obtain ⟨Y,a,s⟩ := y.trans (guard_from d r) X k n
    exact ⟨Y,at_cons.mpr (.inr (.inr a)),s⟩

theorem tail_at (H X : Forest) : At 0 (R5ZStableBT.decodeHead H) X ↔
    At 1 (tail (R5ZStableBT.decodeHead H)) X := by
  change At 0 (forest ([]::(R5ZStableBT.decodeHead H).cols.tail)) X ↔ _
  rw [at_cons];simp [duo,tail]
end R5ZFrontBTReturn
