import R5ZHZYCoreBound
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef
open OneY.PairPTO.ACA Second R5ZHZYTrace R5WLogic R5WDescent R5ZHZYScan
open R5HighFuse (Tables Form All mask)
open R5ZHZYScan.Times
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} (X : Input H R d u (k+1) b)

def InGrid := ∃ N c, Check.NatAt V (k+2) N ∧ Index.Times V H.height N c ∧
  ∀ e, before X.code 0 e → Mem V (X.layout.events.code e) c

variable {X} {D : Clock X} {B : Tab H (k+1)}
theorem store (D : Clock X) (g : Bare.Global H (k+2)) (h : InGrid X)
    (read : R5ZHZYTrace.Readable B) : ∃ w, view V w = D.bits B := by
  obtain ⟨N,c,n,p,l⟩ := h
  obtain ⟨N',c',f,z,n',p',r,a⟩ := g
  obtain rfl := Check.unique H _ n n'
  have inc := PacketTower.monotone H p p' (fun _ e => e) (fun _ e => e)
  have room := room H r a p'
  let C := X.layout.events
  let P := fun w => ∃ i, Mem V i C.bound ∧ ∃ x : Old V, Graph.Pair V w i x.val ∧ D.bits B i x
  have small : Def V {id} P := by
    refine PacketTower.exists_mem (Term.const C.bound) (exOld H (P:=fun t x => Graph.Pair V t.1 t.2 x.val ∧ D.bits B t.2 x) ?_)
    intro Y Δ π m x t
    have i := m.term (Term.snd {id} (id : U → U))
    refine (PacketTower.pair (m.term (PacketTower.ident.fst id)) i t).and ?_
    exact D.known read (fun _ => X.startCut) (by rintro _ rfl;exact Term.const _) _ x i t
  obtain ⟨w,eq⟩ := HeadClock.sliced H z small
  refine ⟨w,?_⟩
  funext i x
  apply propext
  constructor
  · rintro ⟨y,m,e⟩
    obtain ⟨_,j,_,t,f,v⟩ := (eq y).mp m
    obtain ⟨rfl,b⟩ := f.injective e
    obtain rfl : t = x := Subtype.ext b
    exact v
  rintro ⟨e,rfl,t,v⟩
  obtain ⟨y,m,a⟩ := room _ (inc _ (l e t)) x
  exact ⟨y,(eq _).mpr ⟨m,_,(C.cover _).mpr ⟨e,rfl⟩,x,a,e,rfl,t,v⟩,a⟩

theorem graph (M : Bare.Ground V) (g : Bare.Global M.toHeadData (k+2))
    {X : Input M.toHeadData R d u (k+1) b} {D : Clock X} {f : Form 1 1 3} {z : Old V}
    (h : InGrid X) (c : Correct X D f z) (mid : Middle X) :
    ∃ w, X.CoreGraph w ∧ (X.decode w (middle X.code)).take = X.mid := by
  obtain ⟨B,r,p,a,_⟩ := solve M g c mid
  obtain ⟨w,t⟩ := store D g h r.readable
  refine ⟨w,?_,?_⟩
  · unfold Input.CoreGraph
    rw [t]
    exact p
  unfold Input.decode
  rw [t]
  exact a.mid
end
end R5ZHZYCore
