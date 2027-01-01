import R5ZTreeYSiblings
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}
open R5ZZoneYRun

/-- 单枚孩子可以出现在同胞列的任意位置。 -/
theorem visible_child (b : Input t) (q : Failure.Local (code t) 2)
    (a₀ : 2 ≤ a) (j : a < z.length) (h : num t.val a = m) (v : ∀ i x, 2 ≤ i → i ≤ a → z.length ≤ x → (code t).Touch i x → (code t) second 1 i)
    (y : ∀ i, a < i → i < z.length → m+2 ≤ num t.val i)
    (d : Double c) (e : t.val = z ++ c.map (· + (m-2)) ++ l) : Internal c ∧ c < t.val.drop 2 := by
  have a' : a < len t := by rw [len,e,List.length_append,List.length_append];omega
  have m₀ : 4 ≤ m := h ▸ (by rw [val_num a'];exact b.strong.high a₀ a')
  have val : num t.val z.length = m+2 := by
    obtain ⟨_,rfl,_⟩ := d
    rw [List.append_assoc,List.map_cons,List.cons_append] at e
    exact (at_append e).trans (by omega)
  have x : z.length < len t := by obtain ⟨_,rfl,_⟩ := d;rw [len,e];simp
  have p := plus_two b a₀ j x (fun i t r => by have := y i t r;omega)
    (fun i l s => v i _ l (le_of_not_gt (fun z => by have := y _ z s.lt;have := larger s;omega)) le_rfl s) (by omega)
  have r : 2+(z.length-2) = z.length := by omega
  have g : (code t).Peak (2+(z.length-2)) second 1 := by rwa [r]
  apply child b q g d _ (by omega)
  rw [r,val,show m+2-4 = m-2 by omega,e,List.append_assoc,List.drop_left]
  exact List.prefix_append _ _

theorem packet (b : Input t) (q : Failure.Local (code t) 2)
    (a₀ : 2 ≤ a) (j : a < z.length) (h : num t.val a = m) (v : ∀ i x, 2 ≤ i → i ≤ a → z.length ≤ x → (code t).Touch i x → (code t) second 1 i)
    (y : ∀ i, a < i → i < z.length → m+2 ≤ num t.val i)
    (p : Pieces bs) (e : t.val = z ++ kidsOut m bs ++ l) :
    Sorted bs ∧ ∀ c ∈ bs, Internal c ∧ c < t.val.drop 2 := by
  have a' : a < len t := by rw [len,e,List.length_append,List.length_append];omega
  have m₀ : 4 ≤ m := h ▸ (by rw [val_num a'];exact b.strong.high a₀ a')
  have f : kidsOut m bs = bs.flatten.map (· + (m-2)) := by
    rw [kidsOut,List.map_congr_left (g:=(· + (m-2))) (by intro i _;omega)]
  rw [f] at e
  refine ⟨sorted q p e (by omega),?_⟩
  intro c mem
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem mem
  have k : ∀ i ∈ xs.flatten.map (· + (m-2)), m+2 ≤ i := by
    intro i r;obtain ⟨w,g,rfl⟩ := List.mem_map.mp r
    obtain ⟨d,u,o⟩ := List.mem_flatten.mp g
    obtain ⟨_,rfl,k⟩ := p d (by rw [eq];exact List.mem_append_left _ u)
    rcases List.mem_cons.mp o with rfl|s
    · omega
    have := k _ s;omega
  rw [eq,List.flatten_append,List.flatten_cons,List.map_append,List.map_append,
    ←List.append_assoc,←List.append_assoc,List.append_assoc] at e
  let r := xs.flatten.map (· + (m-2))
  have y' : ∀ i, a < i → i < (z ++ r).length → m+2 ≤ num t.val i := by
    intro i s o
    rcases lt_or_ge i z.length with i'|i'
    · exact y i s i'
    rw [e,num,List.append_assoc,List.getElem?_append_left o,List.getElem?_append_right i',
      List.getElem?_eq_getElem (by rw [List.length_append] at o;omega)]
    exact k _ (List.getElem_mem _)
  exact visible_child b q a₀ (by rw [List.length_append];omega) h
    (fun i x k r j t => v i x k r (by rw [List.length_append] at j;omega) t) y' (p c mem) e

theorem children (i : Internal w) : Sorted (parts w).1 ∧
    ∀ c ∈ (parts w).1, Internal c ∧ c < w := by
  obtain ⟨hh,p,_,r⟩ := R5ZTreeY.decompose i
  obtain ⟨d,t,y,q⟩ := i
  have b := input_raw y d
  have j : 2 < (fullHead (treeHead w)).length := by obtain ⟨_,f,_⟩ := hh.2;simp [fullHead,f]
  have z := packet b q le_rfl j b.four (by
    intro i x m n _ _;obtain rfl := m.antisymm n;exact (slot_four b.strong b.first).1)
    (by
      intro a l k
      have e : t.val = fullHead (treeHead w) ++ raw (parts w).1 (parts w).2 := y.trans (congrArg fullHead r)
      obtain ⟨v,h,c⟩ := hh.2
      rw [e,num,List.getElem?_append_left k,List.getElem?_eq_getElem k]
      have f : (fullHead (treeHead w))[a] ∈ v := by
        have s : (fullHead (treeHead w)).drop 3 = v := by rw [h];rfl
        rw [←s];exact List.mem_drop_iff_getElem.mpr ⟨a-3,by omega,by simp [Nat.add_sub_of_le l]⟩
      exact (c _ f).le) p (l:=lowOut 4 (parts w).2) (by
        rw [List.append_assoc];exact y.trans (congrArg fullHead r))
  rw [y] at z;exact z
end R5ZTreeY
