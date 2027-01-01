import R5ZYZoneLocal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
open R5Z.Failure (Local)
variable {w z l c : Word} {bs cs : Blocks}

theorem flat_foot (h : (code t).Peak e G b) (p : Letter.Thin t) (pos : 0 < b)
    (hold : ∀ j, e ≤ j → j < len t → (code t).Touch b j) :
    Footing (code t) e (fun i => (code t) G i e) := by
  have left := h.left
  have up {i j} (y : e ≤ j) (w : j < (code t).n) (v : (code t) G i e) : (code t) G i j := by
    have f := (h.high v).2 rfl
    obtain ⟨g,u⟩ := hold j y (w.trans_eq (code_n _))
    rcases f.eq_or_lt with rfl|f
    · exact lower u (Loc.of_bit (p.link pos (left.trans h.bound))) (minG u)
    exact Table.trans ((branch h.bit f le_rfl).mp v) u (minG u)
  refine ⟨by omega,p.link (by omega) h.bound,h.bound.le,?_⟩
  intro g i j k y u
  constructor
  · intro bit
    have r : (code t) g i e := by
      rcases y.eq_or_lt with rfl|y
      · exact bit
      by_contra f
      obtain ⟨a,b,_,_,t',m⟩ := code_order t y k bit f
      have eq := (h.high t').1.antisymm (minG t')
      subst b
      exact m (up y.le u t')
    obtain rfl := (h.high r).1.antisymm (minG r)
    exact ⟨rfl,r⟩
  rintro ⟨rfl,v⟩;exact up y u v

theorem flat_word (h : (code t).Peak e G b) (p : Letter.Thin t) (pos : 0 < b)
    (hold : ∀ j, e ≤ j → j < len t → (code t).Touch b j) (bias : num t.val b = m+1)
    (locality : Local (code t) e) :
    ∃ s : Expr, t.val.drop e = s.val.tail.map (· + m) ∧ Relative s ∧ ∃ l, s.val = 1 :: l := by
  obtain ⟨s,f⟩ := (flat_foot h p pos hold).pick (code_order _)
  have k := f.length
  have q := h.bound
  rw [code_n,len] at k
  have top : ∀ i, (code t) G i e → i ≤ b := fun _ u => (h.high u).2 rfl
  obtain ⟨l,u,_⟩ := s.property.resolve_left (by intro e;rw [e,List.length_nil] at k;omega)
  exact ⟨s,f.word h.left h.bit top bias,(f.local_iff h.left h.bit top bias).mp locality,_,u⟩

theorem zone_local (p : Letter.Thin t) (q : Local (code t) 2)
    (a₀ : 0 < w.length) (eq : t.val = (w ++ m :: z) ++ (m+1) :: l)
    (u₀ : 0 < m) (u₁ : ∀ i ∈ z, m < i) (u₂ : ∀ i ∈ l, m < i) :
    ∃ s : Expr, s.val = 1 :: 2 :: unbias m l ∧ Relative s := by
  let e := (w ++ m :: z).length
  have width : w.length < e := by simp [e]
  have upper : e < len t := by unfold len;rw [eq,List.length_append,List.length_cons];unfold e;omega
  have base : num t.val w.length = m := at_append (w:=z ++ (m+1) :: l) (by rw [eq,List.append_assoc];rfl)
  have low (i : ℕ) (a : w.length < i) (b : i < len t) : num t.val w.length < num t.val i := by
    rw [base,val_num b]
    have r : t.val[i] ∈ t.val.drop (w.length+1) := by
      apply List.mem_drop_iff_getElem.mpr
      refine ⟨i-(w.length+1),by change _ < len t;omega,?_⟩
      simp only [Nat.add_sub_of_le a]
    have d : t.val.drop (w.length+1) = z ++ (m+1) :: l := by
      rw [eq,List.append_assoc,←List.drop_drop,List.drop_left];rfl
    rw [d] at r
    rcases List.mem_append.mp r with r|r
    · exact u₁ _ r
    rcases List.mem_cons.mp r with r|r
    · omega
    exact u₂ _ r
  have h := weak_peak width upper (fun i a b => low i a (b.trans upper))
    ((at_append eq).trans (by rw [base])) p a₀
  have hold : ∀ j, e ≤ j → j < len t → (code t).Touch w.length j := by
    intro j b z
    exact under_digits (width.trans_le b) z (fun i a y => low i a (y.trans_lt z))
  obtain ⟨s,y,k,r,h'⟩ := flat_word h p a₀ hold (base.trans (Nat.sub_add_cancel u₀).symm)
    (fun ⦃_ _ _⦄ f => q (by omega))
  have tail : (2 :: unbias m l).map (· + (m-1)) = (m+1) :: l := by
    rw [List.map_cons,show 2+(m-1)=m+1 by omega,unbias,List.map_map]
    congr 1
    exact (List.map_congr_left (g:=id) (by intro i a;have := u₂ i a;dsimp;omega)).trans (List.map_id _)
  unfold e at y
  rw [eq,List.drop_left,h',List.tail_cons] at y
  have f := List.map_injective_iff.mpr (show Function.Injective (· + (m-1)) from fun _ _ x => Nat.add_right_cancel x) (y.symm.trans tail.symm)
  exact ⟨s,by rw [h',f],k⟩

end R5ZYZone
