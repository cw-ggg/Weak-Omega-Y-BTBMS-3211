import R5SeriesRowsCopy

/-! 末峰回到首公开位时，把弱侧较大的一列截到指定底行祖先。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open Grid (H GH)
open Layer (EndPoint Points)
noncomputable section
variable {A B : Table} {e r x n a i j k d m o b t : ℕ} {h g : Addr} {f l : ℕ → ℕ}
  {u v : Family} {δ : Bool}

def clipped (A : Table) (x r : ℕ) : Column := fun h i => A h i x ∧ i ≤ r

theorem fits (A : Table) (x r : ℕ) : Fits A x (clipped A x r) := by
  refine ⟨fun ⦃_ _⦄ a => (A.fits x).shape a.1,?_,fun ⦃_ _ _⦄ a b c => ⟨Table.lower a.1 b c,a.2⟩,?_,?_⟩
  · intro h i g t s l v
    exact (and_iff_left (l.le.trans s.2)).trans (branch s.1 l v)
  · exact (A.finite x).subset (fun _ e => by obtain ⟨i,h,_⟩ := e;exact ⟨i,h⟩)
  intro h i z r' g t l b
  obtain ⟨k,u,k1,k2,q,s⟩ := Table.order z.1 t l.1 b
  exact ⟨k,u,k1,k2,q,fun a => s a.1⟩

theorem clip (w : A.n = x+1) (c : Cross A 2 1) (p : A.Peak x H 2) (y : 2 ≤ r)
    (s : A G r x) : ∃ B, B.n = x+1 ∧ Cross B 2 1 ∧ B.take x = A.take x ∧ wt 2 B ≤ wt 2 A ∧
      EndPoint B x r := by
  let B := A.put x _ (fits A x r)
  have b {g i} : B g i x ↔ A g i x ∧ i ≤ r := put_last _
  have f {h i j} (t : B h i j) : A h i j := by
    rcases (Nat.le_of_lt_succ (show j < x+1 from bound t)).eq_or_lt with rfl|q
    · exact (b.mp t).1
    exact (put_same _ q).mp t
  have a : Cross B 2 1 := fun ⦃_ _ _⦄ l v y => c l v (f y)
  have k : B.Peak x H 2 := ⟨b.mpr ⟨p.bit,y⟩,fun e => p.high (f e)⟩
  refine ⟨B,rfl,a,?_,?_,k,y,(k.right_iff y).mpr ⟨b.mpr ⟨s,le_rfl⟩,GH⟩,?_⟩
  · apply Table.ext
    · rw [take_n,take_n,w];rfl
    intro g i j h;rw [take_bit,take_bit,put_same _ (lt_min_iff.mp h).1]
  · have a' : Cross B 2 2 := fun ⦃_ _ _⦄ l v y => ⟨(a l v y).1,by decide⟩
    apply Maps.le (d:=2) (e:=2) a' c (by rw [w];rfl)
    intro g i j l _ v
    have e {m} (k : 2 ≤ m) : mv 2 2 m = m := by unfold mv;split <;> omega
    rw [e l,e (l.trans (lt v).le),a.mapEq (f:=mv 2 2) (t:=id) (by intros;rfl) (fun _ t => e t) l v,Addr.map_id]
    exact f v
  intro g i h v
  obtain ⟨o,l⟩ := (k.right_iff h).mp v
  exact ⟨(Grid.dichotomy a k.left.le o l.le).resolve_right l.ne,(b.mp o).2⟩

theorem Mark.pivot (q : Mark true A x (j+1) f m u) : A.Peak x (Row (f j)) (u j).1 := by
  have w : j+1 ≤ m := q.width
  have a := Nat.lt_succ_self j
  refine ⟨q.reaches a w,?_⟩
  intro h i v
  obtain ⟨k,c,rfl⟩ := q.lines.cover v
  refine ⟨inc.monotone (q.lines.mono (Nat.le_of_lt_succ c) a),?_⟩
  intro s
  have e := inc.injective s
  obtain rfl := (q.lines.prior c a e.le).antisymm (q.lines.prior a c e.ge)
  exact q.nearest rfl c w v

end
end R5Series.Rows
