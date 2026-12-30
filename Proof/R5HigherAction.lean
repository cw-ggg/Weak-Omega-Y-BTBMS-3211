import R5HigherDown

/-! 仅递归到整秩子项。加法与两种代换均在重新植入后严格缩短。 -/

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
open R5Series.Figure.Gate (occupy verified)
open R5Series.Figure.Gate.Zero (add Fits)
open R5Series.Figure.Gate.Reader (pick chosen missed)

inductive Act (K : ℕ) (H : Data → Prop) : Data → Prop
  | form {p : Data} : Form K p → Act K H p
  | plus {p q : Data} : Short K p → Short K q → Fits p q → H (send K p) → H (send K q) → Act K H (Figure.Gate.Zero.add p q)
  | plug {j r : ℕ} {p q : Data} : Roof K j r p → Short K q → q.2 < p.2 → H (send K q) → Act K H (pack j r p q)

theorem small (w : Roof K j r p) (b : Short K q) (l : q.2 < p.2) : Short K (pack j r p q) := by
  rcases Nat.eq_zero_or_pos r with rfl|g
  · obtain ⟨u,v⟩ := Figure.Gate.Zero.raised w b.1 l
    exact Figure.Gate.Zero.small w u v
  obtain ⟨u,v⟩ := occupy w g b.1 l
  exact ⟨.matched u,v.trans (Figure.All.double w.good).below⟩

theorem Act.short {H} (d : Act K H p) : Short K p := by
  cases d with
  | form a => exact a.short
  | plus a b f _ _ => exact Figure.Gate.Zero.sum a b f
  | plug w b l _ => exact small w b l

def Hit (g : Translation) (p : Data) := g.toOrdinary p.1 = some p.2

variable {α : Type} [DecidableEq α] {v : Side α} {a : α} {u : α → Option Data} {g : Translation}

def Oracle (v : Side α) (K : ℕ) (g : Translation) (u : α → Option Data) :=
  ∀ {x p}, u x = some p ↔ Used g K p ∧ v.key p = x

def read (v : Side α) (K : ℕ) (u : α → Option Data) (x : α) :=
  pick (v.inner K x) (fun _ => v.next K u x)

theorem valid (c : Oracle v K g u) (e : read v K u a = some p) : Act K (Hit g) p ∧ v.key p = a := by
  rcases chosen e with h|h
  · obtain ⟨b,d⟩ := (v.inner_iff _ _ _).mp h;exact ⟨.form b,d⟩
  rcases chosen h with t|t
  · simp only [Side.combine,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
      or_false] at t
    obtain ⟨_,q,hq,t,ht,⟨l,z⟩,rfl⟩ := t
    obtain ⟨⟨b,i⟩,_⟩ := (c (x:=_) (p:=_)).mp hq
    obtain ⟨⟨m,k⟩,_⟩ := (c (x:=_) (p:=_)).mp ht
    exact ⟨.plus b m l i k,z⟩
  rcases chosen t with h|h
  · obtain ⟨b,d⟩ := v.basic_sound K h;exact ⟨.form b,d⟩
  rcases chosen h with d|d
  · simp only [Figure.Gate.Reader.enter,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,
      and_false,or_false,verified] at d
    obtain ⟨⟨⟨k,r,b,_⟩,m⟩,q,hq,⟨l,z⟩,rfl⟩ := d
    obtain rfl : k = K := b.good.tier.1.symm.trans m
    rw [b.public.1] at z ⊢
    obtain ⟨⟨i,h⟩,_⟩ := (c (x:=_) (p:=_)).mp hq;exact ⟨.plug b i l h,z⟩
  simp only [Side.power,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false,Figure.Gate.Zero.check_iff] at d
  obtain ⟨b,q,hq,⟨l,z⟩,rfl⟩ := d
  obtain ⟨⟨i,h⟩,_⟩ := (c (x:=_) (p:=_)).mp hq;exact ⟨.plug b i l h,z⟩


theorem read_iff (c : Oracle v K g u)
    (i : ∀ {p q : Data}, Index K p → Index K q → v.key p = v.key q → p = q) :
    read v K u a = some p ↔ Act K (Hit g) p ∧ v.key p = a := by
  refine ⟨valid c,?_⟩
  rintro ⟨d,rfl⟩
  suffices read v K u (v.key p) ≠ none by
    obtain ⟨q,e⟩ := Option.ne_none_iff_exists'.mp this
    obtain ⟨b,t⟩ := valid c e;rw [e,i b.short.1 d.short.1 t]
  intro h
  simp only [read,Side.next,missed] at h
  cases d with
  | form b => exact Option.some_ne_none _ (((v.inner_iff K _ _).mpr ⟨b,rfl⟩).symm.trans h.1)
  | plus b d f l m =>
    obtain ⟨e,h1,h2⟩ := v.split b d f
    have z := h.2.1
    have a1 := (c (x:=_) (p:=_)).mpr ⟨⟨b,l⟩,rfl⟩
    have a2 := (c (x:=_) (p:=_)).mpr ⟨⟨d,m⟩,rfl⟩
    simp [Side.combine,e,a1,a2,h1,h2,f] at z
  | @plug j r p q w b l m =>
    have a1 := (c (x:=_) (p:=_)).mpr ⟨⟨b,m⟩,rfl⟩
    rcases Nat.eq_zero_or_pos r with rfl|t
    · have z := h.2.2.2.2
      obtain ⟨d,e,f,_⟩ := v.pack_eq w b.1 l
      simp [Side.power,d,e,f,a1,l,(Figure.Gate.Zero.check_iff _ _ _).mpr w] at z
    have z := h.2.2.2.1
    obtain ⟨d,e,f,_⟩ := v.read w t b.1 l
    have k := (verified _ _).mpr ⟨_,_,w,t⟩
    simp [Figure.Gate.Reader.enter,d,e,f,a1,k,w.good.tier.1,w.public.1,l] at z

end R5Global.Layers.Higher
