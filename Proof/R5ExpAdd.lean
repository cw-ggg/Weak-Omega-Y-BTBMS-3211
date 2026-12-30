import R5ExpWord

/-! 将高位主项加在任意受界的局部指数之前。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Global.Exponents
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (Slice slice J root)
open R5Global.Power (Window Span liftY)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (EqualRank)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K d : ℕ} {s t u v y z : GeneratedExpr}

abbrev index (s : GeneratedExpr) := wt 2 (board s)

theorem win (a : Slice K (board s)) (l : index s < J K) : Window K s.val.val := by
  obtain ⟨t,b,e⟩ := Level.of_lt l
  have h : t = s := (typein_inj OmegaY.PTO.Before).mp (show rho t = rho s by
    rw [← R5Series.core t,← R5Series.core s,(slice b).rank,a.rank,e])
  rw [← h];exact b

theorem raised (h : Window K s.val.val) : ∃ y : GeneratedExpr,
    y.val.val = liftY s.val.val ∧ Window K y.val.val ∧ index y = rho s := by
  obtain ⟨y,e,d⟩ := Power.weak h
  have r : EqualRank s.val.val (R5WEquality.iso s).val.val :=
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩
  have q : Window K y.val.val := by rw [e];exact (Power.sound (p:=(s.val.val,_)) r h).2
  rw [← R5Series.core y,(slice q).rank] at d
  exact ⟨y,e,q,(isNormal_opow one_lt_omega0).strictMono.injective
    ((isNormal_mul_right (Level.pos K)).strictMono.injective d)⟩

theorem top_peak (a : WeakRoom s t) (b : Span K (board t) (board z)) (m : 2 ≤ (board s).n) :
    (board z).Peak ((board s).n+2) G 2 := by
  have l := b.len
  have w := a.len
  refine ⟨(b.inside le_rfl (by decide) (by omega) (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
  intro h i u
  rcases lt_or_ge i 2 with o|o
  · have y := (b.fromB (Nat.zero_le _) o (by omega) (bound u)).mp u
    exact ⟨y.1.le,fun _ => o.le⟩
  rcases lt_or_ge i 4 with q|q
  · have j := (b.inside o q (by omega) (bound u)).mp u
    exact ⟨j.1.le,fun _ => j.2.le⟩
  have d := b.back q (bound u) u
  rw [show mv 4 2 ((board s).n+2) = (board s).n by unfold mv;split <;> omega] at d
  have f := a.peak.high d
  have p := f.2 (le_antisymm f.1 (minG d))
  have e := mv_ge (e:=2) q
  omega

theorem room (h : Window K s.val.val) : ∃ z : GeneratedExpr, ∃ d,
    Slice K (board z) ∧ (board z).n = d+1 ∧ (board z).Peak d G 2 ∧
    z.val.val.take d = liftY s.val.val ∧ wt 2 ((board z).take d) = rho s ∧
    index z = rho s * ω ∧ index z < J K := by
  obtain ⟨u,c,e,v⟩ := Level.grow h
  obtain ⟨t,a⟩ := atom_room h.1
  obtain rfl : u = t := (typein_inj OmegaY.PTO.Before).mp (e.trans a.rank.symm)
  obtain ⟨z,b⟩ := Power.span c
  obtain ⟨r,y,l,m⟩ := raised c
  obtain rfl : r = z := Subtype.ext (Subtype.ext (y.trans (Power.word b).symm))
  let d := (board s).n+2
  have w : (board r).n = d+1 := by have := b.len;have := a.len;unfold d;omega
  have p := top_peak a b (slice h).bound
  have f : r.val.val.take d = liftY s.val.val := by
    have u := congrArg List.length (y.trans v)
    rw [List.length_append,List.length_singleton] at u
    rw [board,code_n,len] at w
    rw [y,v,show d = (liftY s.val.val).length by omega,List.take_left]
  refine ⟨r,d,slice l,w,p,f,?_,m.trans e,Level.bounded l⟩
  obtain ⟨j,i,k,o⟩ := raised h
  have z0 : OmegaY.Expansion.Dynamics.take r.val d = j.val := Subtype.ext (f.trans i.symm)
  rw [← o];unfold index board;rw [← code_take,z0]

theorem weak (h : Window K s.val.val) (b : Window K t.val.val) (l : index t < rho s * ω) :
    ∃ v : GeneratedExpr, Window K v.val.val ∧ index v = rho s + index t ∧
      v.val.val = liftY s.val.val ++ t.val.val.drop 2 := by
  obtain ⟨z,d,u,w,p,f,k,q,j⟩ := room h
  have c : index t < index z := l.trans_eq q.symm
  unfold index at c
  rw [wt_limit p w le_rfl] at c
  obtain ⟨n,e⟩ := Ordinal.lt_iSup_iff.mp c
  obtain ⟨A,B,r,g⟩ := (Shift.seed u w p n).descend e.le
  obtain ⟨y,rfl⟩ := r.source.real
  obtain ⟨v,rfl⟩ := r.target.real
  obtain rfl : y = t := Level.unique (win r.source (g.trans_lt (Level.bounded b))) b g
  have a : index v = rho s + index y := by unfold index;rw [r.rank,k]
  have i : index v < J K := by
    rw [a]
    apply lt_of_lt_of_le _ (q.symm.trans_lt j).le
    have m : rho s < rho s * ω := by
      simpa using (isNormal_mul_right (positive h.1.1)).strictMono one_lt_omega0
    exact cap_principal _ (positive h.1.1) m l
  refine ⟨v,win r.target i,a,?_⟩
  have same : OmegaY.Expansion.Dynamics.take v.val d = OmegaY.Expansion.Dynamics.take z.val d := by
    apply code_injective;rw [code_take,code_take];exact r.head
  have head : v.val.val.take d = liftY s.val.val := (congrArg Subtype.val same).trans f
  exact (List.take_append_drop d v.val.val).symm.trans (congrArg₂ List.append head r.words)

theorem less (h : Window K s.val.val) (b : Window K t.val.val) :
    t.val.val < liftY s.val.val ++ [3] ↔ index t < rho s * ω := by
  obtain ⟨u,c,e,v⟩ := Level.grow h
  obtain ⟨z,f,l,q⟩ := raised c
  rw [← v,← f,← R5Global.less,Level.equal b l,← e,← q]

theorem split (a : Window K y.val.val) (l : Level.root K ≤ index y) :
    ∃ s t : GeneratedExpr, Window K s.val.val ∧ Window K t.val.val ∧ index t < rho s * ω ∧
      y.val.val = liftY s.val.val ++ t.val.val.drop 2 := by
  obtain ⟨s,h,m,n⟩ := Level.start a l
  have b := (Ordinal.sub_le_self (index y) (rho s)).trans_lt n
  obtain ⟨t,k,u⟩ := Level.of_lt ((Ordinal.sub_le_self (index y) (rho s)).trans_lt (Level.bounded a))
  obtain ⟨v,c,d,f⟩ := weak h k (u.trans_lt b)
  have z : index v = index y := d.trans (by rw [show index t = _ from u,Ordinal.add_sub_cancel_of_le m])
  obtain rfl := Level.unique c a z
  exact ⟨s,t,h,k,u.trans_lt b,f⟩

end
end R5Global.Exponents
