import R5SeriesFigureInner

/-! 单出口代换和两侧的真实一步展开相容。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child Ready Live)
open R5WReselectReview (Cut)
open R5TriProbe (R)
noncomputable section
variable {A B C : Table} {K d e r i j n m a : ℕ} {g : Addr} {y u v : GeneratedExpr}
  {x t z : Cut} {p q : Data}

def Active (q : Data) := ∃ v z, q = raw v z ∧ Live (code z) ∧
  ∃ i g a, (board v).n = i+1 ∧ (board v).Peak i g a ∧ 2 ≤ a

theorem raw_inj (h : raw u t = raw v z) : u = v ∧ t = z :=
  ⟨Subtype.ext (Subtype.ext (congrArg Prod.fst h)),Subtype.ext (Subtype.ext (congrArg Prod.snd h))⟩

theorem Local.info (s : Local K (raw v z)) : Inner K v z := by
  obtain ⟨v',z',h,a⟩ := s
  obtain ⟨rfl,rfl⟩ := raw_inj h;exact a

theorem Active.info (s : Active (raw v z)) : Live (code z) ∧
    ∃ i g a, (board v).n = i+1 ∧ (board v).Peak i g a ∧ 2 ≤ a := by
  obtain ⟨v',z',h,a⟩ := s
  obtain ⟨rfl,rfl⟩ := raw_inj h;exact a

theorem Active.less (s : Active q) (n : ℕ) : (next q n).2 < q.2 := by
  obtain ⟨v,z,rfl,h,_⟩ := s
  rw [raw_next]
  exact (rank_lt z (child z n)).mp (R5PointAnchor.smaller h.ne n)

theorem public_active (w : Reach K p) : Active p := by
  obtain ⟨v,z,rfl,t⟩ := w.good
  have d := t.wide
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (code z).columns.length ≠ 0)
  obtain ⟨r,a,h,_,_,f⟩ := t.atCol (j:=i) (by omega) (by omega)
  have k := List.take_succ_eq_append_getElem (l:=(code z).columns) (i:=i) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at f
  rw [show i+1 = (code z).columns.length from e.symm,List.take_length,Option.some.inj f] at k
  have eq : code z = (TBMS.Native.Expr.ofColumns ((code z).columns.take i)).snoc (Grid.dbl r a) := by
    apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    rw [TBMS.Native.Expr.columns,TBMSY.Band.list_columns];exact k
  exact ⟨_,_,rfl,⟨_,_,_,_,eq⟩,_,_,_,by rw [t.len,e],h.peak,by omega⟩

theorem Bridge.transfer (b : Bridge K e r C (board v) (board u))
    (w : (board v).n = i+1) (p : (board v).Peak i g a) (l : 2 ≤ a) (n : ℕ) :
    Bridge K e r C (board (OmegaY.PTO.child v n)) (board (OmegaY.PTO.child u n)) := by
  obtain ⟨q,_⟩ := Affine.align b.left b.right b.len w b.forward b.back p l
  have z := p.left
  have eq := b.len
  have ea := mv_ge (e:=e) l
  have g := b.exit.root.trans b.exit.early
  have t : (board u).n = mv 2 e i + 1 := by unfold mv;split <;> omega
  have d : mv 2 e i - mv 2 e a = i-a := by unfold mv;split_ifs <;> omega
  rw [native v w p,native u t q]
  exact ⟨b.real.copy w p n,b.image.copy t q n,
    by rw [term_n];exact (l.trans z.le).trans (border_ge _ _ _),
    by rw [term_n,term_n,border,border,d];unfold mv;split <;> omega,
    by rw [term_cut _ _ (l.trans z.le),b.base],
    by intro _;rw [term_cut _ _ (ea.trans_lt q.left),b.front (by omega)],
    b.attached.next p l n,b.attached'.next q (g.le.trans ea) n,b.exit.next q ea n,
    Maps.child b.left b.forward p l q n,
    move_map b.right b.back q ea p (mv_cancel (l.trans z.le)) (back_addr b.left l p.bit) (mv_cancel l) n⟩

theorem plug_active (b : Last j p) (r : tierY p.1 = K) (s : Local K q)
    (h : q.2 < p.2) (g : Active q) : Active (plug j p q) := by
  obtain ⟨y,x,rfl,d⟩ := host b r
  obtain ⟨v,z,rfl,l⟩ := s
  obtain ⟨u,t,c,f,_⟩ := d.inner_place l ((rank_lt x z).mpr h)
  have e : plug j (raw y x) (raw v z) = raw u t :=
    Prod.ext (d.inner_mount l c) (R4Validity.enc_injective ((mount_code d l.ready).trans f.symm))
  obtain ⟨live,i,g,a,w,p,l⟩ := g.info
  obtain ⟨q,_⟩ := Affine.align c.left c.right c.len w c.forward c.back p l
  have o := c.len
  have z := p.left
  rw [e]
  exact ⟨_,_,rfl,by rw [f];exact Socket.out_live live,_,_,_,by unfold mv;split <;> omega,
    q,(by omega : 2 ≤ j+2).trans (mv_ge l)⟩

theorem Inside.active (a : Inside K p) : Active p := by
  induction a with
  | start w => exact public_active w
  | attach b r h l ih => exact plug_active b r h.matched.localRank l ih

theorem plug_next (b : Last j p) (r : tierY p.1 = K) (s : Local K q)
    (h : q.2 < p.2) (g : Active q) (n : ℕ) (a : Local K (next q n)) :
    next (plug j p q) n = plug j p (next q n) := by
  obtain ⟨y,x,rfl,d⟩ := host b r
  obtain ⟨v,z,rfl,l⟩ := s
  obtain ⟨u,t,c,f,_⟩ := d.inner_place l ((rank_lt x z).mpr h)
  have e : plug j (raw y x) (raw v z) = raw u t :=
    Prod.ext (d.inner_mount l c) (R4Validity.enc_injective ((mount_code d l.ready).trans f.symm))
  obtain ⟨live,i,g,a',w,p,l⟩ := g.info
  rw [e,raw_next,raw_next]
  rw [raw_next] at a
  have m := c.transfer w p l n
  refine Prod.ext (d.inner_mount a.info m).symm ?_
  apply R4Validity.enc_injective
  exact (Socket.step (cs:=(code x).columns.take j) (v:=j-1) (by rw [d.count];have := d.wide;omega) live f n).trans
    (mount_code d a.info.ready).symm

end
end R5Series.Figure.Nest
