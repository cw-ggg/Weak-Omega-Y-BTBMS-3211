import R5ZStableYRank
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop High
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial delta advance star hidden)
variable {w u t h d pre v x r z : Word} {g : Zones} {ds es ys xs bs : Blocks} {m n j : ℕ} {s : Tree}

variable {f : Word → Option Word}

theorem rename_visible (i : Internal d) (k : Increasing Y.score Y.score (Used d f))
    (e : rename f d = some z) : Internal z ∧ visible z = visible d := by
  refine ⟨R5ZRenameYFull.internal i k e,?_⟩
  obtain ⟨ys,p,rfl⟩ := Option.map_eq_some_iff.mp e
  have b := R5ZRenameY.fits i k p
  obtain ⟨g,h,l,rfl⟩ := actual i false
  rw [h] at b
  have j : replace (4 :: render g) ys = 4 :: render (refill g ys) := by
    change dropBase (render (refill (atHead false _) _)) = _;rw [h];rfl
  have y := (l.transfer (ys:=ys) (u:=[1,2,4]) b (fun _ _ _ _ => rfl)).1
  rw [j,visible_eq y,visible_eq l,keeps]

/-- 将已经读出的字母按同一张表换名，保留源头的调用范围。 -/
def Reindex (f : Word → Option Word) (bs es : Blocks) :=
  bs.mapM (rename f) = some es ∧
  Increasing Y.score Y.score (fun a b => ∃ d ∈ bs, Used d f a b)

theorem reindex_drop (a : RealHead w) (n : stable w = false) (p : promote w = some (book w,bs))
    (i : LettersOK bs) (e : Reindex f bs es) (k : Calls w es h) : RealHead h ∧ rank h < rank w := by
  rcases k with k|⟨z,m,y⟩
  · obtain ⟨r,_,_,l⟩ := highRank a k;exact ⟨r,l⟩
  obtain ⟨d,b,g⟩ := Table.memberRight (Table.map_iff.mp e.1) m
  have j := R5ZRenameY.restrict (w:=d) (f:=f) e.2 (fun _ _ r => ⟨d,b,r⟩)
  obtain ⟨q,l⟩ := rename_visible (i _ b) j g
  obtain ⟨r,t⟩ := treeSize q y
  refine ⟨r,?_⟩
  obtain ⟨u,v,ys,xs,ds,c,s,rfl⟩ := reading a p i
  rcases R5ZRaisedY.member b with f|⟨_,rfl⟩
  · have := budget c s
    have := (upper_split c s).2.2
    have z : visible d ≤ weight ds := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem f)
    exact rank_lt (by omega)
  have hv := (hat_data c.high (by decide)).1
  have real : RealHead (cap v) := ⟨i _ b,_,rfl,fun _ k => (by decide : 6 < 7).trans (hv _ k)⟩
  have lift := renamed_rank real j g
  rw [head_only lift.1,List.mem_singleton] at y
  rw [y,lift.2.2.2.1]
  exact (descend a n p i (.inr ⟨_,b,by rw [head_only real];simp⟩)).2

theorem reindex_self (a : RealHead w) (p : promote w = some (book w,bs)) (i : LettersOK bs)
    (e : Reindex f bs es) (u : ∀ d, compress w = some d → Increasing Y.score Y.score (Used d f)) :
    stable w = true ↔
    ∃ d z, compress w = some d ∧ rename f d = some z ∧ es = [z] := by
  constructor
  · intro n
    obtain ⟨d,c,k⟩ := (stable_compress a).mp n
    obtain rfl := (Prod.mk.inj (Option.some.inj (p.symm.trans k))).2
    obtain ⟨z,_,g⟩ := Table.memberLeft (Table.map_iff.mp e.1) (show d ∈ [d] from List.mem_cons_self)
    refine ⟨_,_,c,g,?_⟩
    apply Option.some.inj;rw [←e.1,List.mapM_cons,g];rfl
  rintro ⟨d,z,c,g,rfl⟩
  have h := renamed_rank a (lower_increasing a.1) c
  have l := renamed_rank h.1 (u d c) g
  by_contra n
  have k := reindex_drop a (Bool.eq_false_iff.mpr n) p i e (h:=z)
    (.inr ⟨_,List.mem_cons_self,by rw [head_only l.1];simp⟩)
  exact k.2.ne (l.2.2.2.1.trans h.2.2.2.1)
end R5ZStableY
