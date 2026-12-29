import R5SeriesNineRun

/-! 任意长度的双头后缀。普通列 j 与弱词第 j+2 列相配，两个父号都按此对应。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series.Figure
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (Stamp dbl Trace)
open TBMS.Native (Column)
noncomputable section

def Public (i : ℕ) := i = 0 ∨ 2 ≤ i

def At (A : Table) (cs : List TBMS.Native.Column) (j : ℕ) := ∃ r m,
  Stamp A (j+2) (r+2) (m+2) ∧ Public r ∧ Public m ∧ cs[j]? = some (dbl r m)

structure Shape (K : ℕ) (A : Table) (cs : List TBMS.Native.Column) : Prop where
  wide : 3 ≤ cs.length
  len : A.n = cs.length+2
  beginY : A.take 5 = beginAt (K+2)
  beginB : cs.take 3 = (code (Ord.Jk (K+1))).columns
  cross : Cross A 2 1
  attached : Attached A 0 2
  atCol : ∀ {j}, 2 ≤ j → j < cs.length → At A cs j

variable {A B : Table} {cs ys : List TBMS.Native.Column} {j k n K r m : ℕ} {x : Cut}

theorem At.change (a : At A cs j) (s : ∀ {g i}, A g i (j+2) ↔ B g i (j+2))
    (e : ys[j]? = cs[j]?) : At B ys j := by
  obtain ⟨r,m,p,u,v,b⟩ := a
  exact ⟨r,m,p.same s,u,v,e.trans b⟩

theorem Shape.take (p : Shape K A cs) (h : 3 ≤ n) : Shape K (A.take (n+2)) (cs.take n) := by
  have u := p.wide
  refine ⟨by rw [List.length_take];omega,by rw [take_n,p.len,List.length_take];omega,
    by rw [take_take _ (by omega),p.beginY],by rw [List.take_take,min_eq_left h,p.beginB],
    p.cross.take _,p.attached.take _,?_⟩
  intro j l b
  rw [List.length_take] at b
  exact (p.atCol l (by omega)).change (take_same _ _ (by omega : j+2<n+2)).symm
    (List.getElem?_take_of_lt (by omega))

theorem Shape.trace (p : Shape K A cs) : ∃ P, Trace A cs P ∧ ∀ {i}, Public i → i < cs.length → P (i+2) i := by
  obtain ⟨n,h⟩ := Nat.exists_eq_add_of_le p.wide
  induction n generalizing A cs with
  | zero =>
    have s := p.beginY
    rw [take_long (by rw [p.len,h])] at s
    have q := p.beginB
    rw [List.take_of_length_le (by omega)] at q
    refine ⟨_,(show Trace A cs _ from by rw [s,q];exact grid_start K),?_⟩
    intro i v l
    rcases v with rfl|v
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨by omega,by omega⟩
  | succ n ih =>
    let j := 3+n
    have e : cs.length = j+1 := h
    obtain ⟨r,m,s,u,v,b⟩ := p.atCol (j:=j) (by unfold j;omega) (by omega)
    have a := p.take (n:=j) (by unfold j;omega)
    have l : (cs.take j).length = j := by rw [List.length_take];omega
    obtain ⟨P,t,f⟩ := ih a l
    have h1 := lt s.low
    have h2 := lt s.high
    have c := Trace.mark (by rw [p.len,e] : A.n=j+2+1) p.cross t s
      (f u (by omega)) (f v (by omega))
    have q : cs.take j ++ [dbl r m] = cs := by
      have z := List.take_succ_eq_append_getElem (l:=cs) (i:=j) (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at b
      rw [← Option.some.inj b,← z,← e,List.take_length]
    rw [q] at c
    refine ⟨_,c,?_⟩
    intro i v w
    rcases (show i ≤ j by omega).eq_or_lt with rfl|w'
    · exact .inr ⟨rfl,l.symm⟩
    exact .inl (f v (by omega))

theorem Shape.eq (p : Shape K A (code x).columns) {y : OmegaY.Expansion.Dynamics.GeneratedExpr}
    (e : board y = A) : OmegaY.PTO.rho y = R5TriProbe.R x := by
  obtain ⟨_,q,_⟩ := p.trace
  have r := Grid.solve _ q rfl
  have a : A.take 2 = base (K+2) := by
    rw [← take_take _ (by decide : 2 ≤ 5),p.beginY,begin2 (by omega : 1 ≤ K+2)]
  have b := wt_take (A:=A) (d:=2) (m:=4) (by decide) (by have := p.wide;rw [p.len];omega)
  rw [← take_take _ (by decide : 4 ≤ 5),p.beginY,begin4 (by omega : 1 ≤ K+2),
    R5Series.lifted (by omega : 1 ≤ K+2),r.eq] at b
  rw [← core,e,wt_power (cross_zero _ _) (by decide : 0 < 2) p.attached,a,r.eq,
    show wt 0 (base (K+2)) = OmegaY.PTO.b (K+2) from core _]
  exact R5TriAnchor.attach_fixed (fixed (by omega)) r.fixed b

end
end R5Series.Figure
