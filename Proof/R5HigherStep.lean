import R5HigherAction

/-! 两个方向的精确成功图与递归界。 -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Higher
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Series.Figure.Gate.Zero (Side Form CoreY CoreB)
open R5Series.Figure.Gate.Zero.Side (weak ordinary)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY stop)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Exponents.Tier (massY massB)
variable (g : Translation)

theorem readY : (read weak K (downY g K) w).map Prod.snd = some f ↔ Act K (Hit g) (w,f) := by
  have c : Oracle weak K g (downY g K) := fun {_ _} => downY_iff g
  have u (p : Data) := read_iff (p:=p) (a:=w) c (fun a b e => Prod.ext e ((a.equal b).mp e))
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v,y⟩,h,rfl⟩
    obtain ⟨a,e⟩ := (u _).mp h
    change v = w at e;subst v;exact a
  exact fun h => ⟨_,(u _).mpr ⟨h,rfl⟩,rfl⟩

theorem readB : (read ordinary K (downB g K) f).map Prod.fst = some w ↔ Act K (Hit g) (w,f) := by
  have c : Oracle ordinary K g (downB g K) := fun {_ _} => downB_iff g
  have u (p : Data) := read_iff (p:=p) (a:=f) c (fun a b e => Prod.ext ((a.equal b).mpr e) e)
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v,y⟩,h,rfl⟩
    obtain ⟨a,e⟩ := (u _).mp h
    change y = f at e;subst y;exact a
  exact fun h => ⟨_,(u _).mpr ⟨h,rfl⟩,rfl⟩

def more : Layers.Reader where
  readY K w := (read weak K (downY g K) w).map Prod.snd
  readB K f := (read ordinary K (downB g K) f).map Prod.fst
  inverse _ _ _ := (readY g).trans (readB g).symm
  sound := fun h => local_short ((readY g).mp h).short

def step := lift (more g)

theorem action : (step g).toOrdinary p.1 = some p.2 ↔ ∃ K q, p = send K q ∧ Act K (Hit g) q := by
  change forward (more g) p.1 = _ ↔ _
  rw [fwd]
  exact ⟨fun ⟨k,q,e,_,d⟩ => ⟨k,q,e,(readY g).mp d⟩,
    fun ⟨k,q,e,d⟩ => ⟨k,q,e,short_lt d.short,(readY g).mpr d⟩⟩

theorem sizes (a : Short K p) : massY (send K p).1 = p.1.length + (K+1) ∧
    massB (send K p).2 = width p + 2 + (K+1) := by
  have l := (Figure.Gate.Zero.lower a).1
  have m := (raised a).2.2.2
  unfold massY massB
  rw [m,show tag (send K p).1 = K+1 from Exponents.Tier.tag_change _ _]
  rw [send,changeY,low,List.length_append,List.length_drop,Exponents.sizeB,Figure.Nest.Floor.wide]
  simp only [List.length_cons,List.length_nil];exact ⟨by omega,trivial⟩

theorem smaller (a : Short K p) (b : Short K q) (y : p.1.length < q.1.length) (z : width p < width q) :
    massY (send K p).1 < massY (send K q).1 ∧ massB (send K p).2 < massB (send K q).2 := by
  rw [(sizes a).1,(sizes b).1,(sizes a).2,(sizes b).2];omega

variable {H T : Data → Prop}

theorem Act.map (h : Act K H p) (l : ∀ q, H q →
    massY q.1 < massY (send K p).1 → massB q.2 < massB (send K p).2 → T q) : Act K T p := by
  cases h with
  | form b => exact .form b
  | plus a b c d e =>
    obtain ⟨_,_,i,j,x,y⟩ := Figure.Gate.Zero.sizes a b
    have w := Figure.Gate.Zero.sum a b c
    obtain ⟨m,n⟩ := smaller a w i x
    obtain ⟨u,v⟩ := smaller b w j y
    exact .plus a b c (l _ d m n) (l _ e u v)
  | plug a b c d =>
    obtain ⟨i,j⟩ := Figure.Gate.Zero.sync b.1 a c
    have h := a.wide
    obtain ⟨m,n⟩ := smaller b (small a b c) (by omega) (by omega)
    exact .plug a b c (l _ d m n)

end R5Global.Layers.Higher
