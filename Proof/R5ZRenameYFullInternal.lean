import R5ZRenameYFullCompare
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZRenameYFull
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a : ℕ} {f g : ℕ → ℕ}
variable {R : Word → Word → Prop} {w z l c pre post : Word}
open R5Z.Cantor R5Z.Cantor.Codec

theorem Track.transfer (p : Track R s t n f g) (a : Grid s n f) (b : Grid t n g)
    (one : g 1 = 1) (inc : Increasing Y.score Y.score R) (h : Strong s) (h' : Strong t)
    (safe : Failure.Local (code s) 2) (l : 2 ≤ i) (u₀ : (code t) second 1 i)
    (v₀ : (code t) second 1 (i+k)) (y : (code t).Over i k j) : False := by
  obtain ⟨r,r₀,rn,gr,gr',fr'⟩ := p.locate b one h'.toThin l u₀
  obtain ⟨x,_,xn,gx,gx',fx'⟩ := p.locate b one h'.toThin (by omega : 2 ≤ i+k) v₀
  have w := y.width
  have rx := b.mono.lt_iff_lt.mp (show g r < g x by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le rx.le
  have rr := a.mono rx
  obtain ⟨L,fl⟩ := Nat.exists_eq_add_of_le rr.le
  obtain ⟨o,left,right⟩ := p.common a b
  have ret : (code t).Return (g r) (g (r+d)) := by rw [gr,gx];exact R5Z.Thin.over_return y
  have old := left.forward (right.back rn xn ret)
  have end₀ := (a.mono xn).trans_eq (a.size.trans (code_n _).symm)
  rw [fl] at old end₀
  obtain ⟨u,pu⟩ := prediction (code_order _) (by omega : 0 < L) end₀ old
  obtain ⟨v,pv⟩ := prediction (code_order _) y.width (bound v₀) (R5Z.Thin.over_return y)
  have bad := pv.fails.mp ⟨_,y⟩
  rw [←gr] at pv gr'
  have cmp := p.compare a b inc h h' r₀ (by omega) xn fl (by omega) pu pv fr' gr' (by omega) (by omega)
  obtain ⟨_,over⟩ := pu.fails.mpr (cmp.mpr bad)
  exact safe (r₀.trans a.mono.le_apply) over

theorem walk_internal (inc : Increasing Y.score Y.score R) (walk : Walk R [1,2] w z)
    (i : Internal w) (p : Prepared z) : Internal z := by
  obtain ⟨sh,s,hs,safe⟩ := i
  obtain ⟨t,ht,h'⟩ := expr p.shape
  have h := (input_raw hs sh).strong
  have u : Above 2 w := by
    obtain ⟨l,e,b⟩ := sh;rw [e];exact List.forall_mem_cons.mpr
      ⟨by decide,fun _ j => (by decide : 2 < 4).trans (b _ j)⟩
  have path : Path R s t 2 2 := path_of_walk h.toThin h'.toThin walk (pre:=[2]) (post:=[2]) rfl
    List.mem_cons_self List.mem_cons_self (fun _ _ _ _ => rfl) u (walk.above u) hs ht
  obtain ⟨n,f,g,q,ef,eg⟩ := path
  have q₁ := q.cons (i:=1) (j:=1) (by rw [ef,eg];exact .keep (by omega)) (by rw [hs,ht];rfl)
  have q₀ := q₁.cons (i:=0) (j:=0) (.keep (by omega)) (by rw [hs,ht];rfl)
  obtain ⟨a,b⟩ := q₀.grids rfl rfl
  refine ⟨p.shape,t,ht,?_⟩
  intro i k j l y
  obtain ⟨x,z⟩ := visible p ht l y
  exact q₀.transfer a b rfl inc h h' safe l x z y

variable {φ : Word → Option Word}

theorem internal (i : Internal w) (k : Increasing Y.score Y.score (Used w φ))
    (e : rename φ w = some z) : Internal z :=
  walk_internal k (walk i k (fun _ _ => id) e) i (prepared i k e)

theorem real (i : RealHead w) (k : Increasing Y.score Y.score (Used w φ))
    (e : rename φ w = some z) : RealHead z ∧ Permitted z ∧ R5ZYFirst.Native z := by
  have a := internal i.1 k e
  exact ⟨⟨a,head_rename i k e⟩,domain.mpr a,R5ZYFirst.native_iff.mpr a⟩
end R5ZRenameYFull
