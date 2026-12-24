import R5WInternalMeaning

/-! A local invariant independent of the decoder, its history and its audit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WInternal
open R5WCode OneY.PairPTO.ACA Second Geo R5KProgram
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) (T : BitTest (good m))

def Arrays (u : N) := ∀ x ≤ u, ArrayOK R x

def Ordered (a b : N) := ¬(R.left a < R.left b ∨ R.left a = R.left b ∧
  Earlier R (R.right a) (R.right b))

def ValidSlot (m : Nat) (p : N → N → Prop) (r e : N) :=
  R.zero < R.left e ∧ R.left e ≤ r ∧ Inner R r (R.right e) ∧
  Arrays R (cap R r (m+1)) ∧ Earlier R (R.right e) (cap R r (m+1)) ∧
  p (R.S r) (R.right e)

def Physical (m : Nat) (u : N) := Arrays R u ∧
  ∃ p : N → N → Prop, Bin R.M p ∧ p R.zero u ∧ ∀ b x, p b x →
    b ≤ u ∧ x ≤ u ∧ add R b x ≤ u ∧
    ∀ i < len R x, let c := get R x i
                   ∀ j < len R c, ValidSlot R m p (add R b i) (get R c j) ∧
                     (R.S j < len R c → Ordered R (get R c j) (get R c (R.S j)))

theorem add_fn {a b : N → N} (ha : Fn R.M a) (hb : Fn R.M b) :
    Fn R.M (fun i => add R (a i) (b i)) := by
  apply R.M.graph
  intro f g hf hg
  refine (R.run_def PA.add ((ha.comp hf).pair (hb.comp hf)) hg).of_eq ?_
  intro i
  rw [← R.p,R.run_iff ((PA.numbers R.toRaw).add_eval _ _)]
  exact eq_comm

theorem at_bin (u : N) : Bin R.M (At R T u) := fun a b =>
  (a.le (R.M.K u)).and ((b.le (R.M.K u)).and (((add_fn R a b).le (R.M.K u)).and
    (R.relation _ a b)))

theorem physical {u : N} (h : Audit R D T u) : Physical R m u := by
  obtain ⟨core,init,law⟩ := h
  refine ⟨fun x hx => (core x hx).1,At R T u,at_bin R T u,init,?_⟩
  intro b x ht
  refine ⟨ht.1,ht.2.1,ht.2.2.1,?_⟩
  intro i hi c j hj
  have hrow := law b ht.1 x ht.2.1 ht i hi j hj
  obtain ⟨⟨v,l,inner,capOK,lt,sub⟩,ord⟩ := hrow
  have small (a) (ha : a ≤ u) : Core R D a := fun y hy =>
    ⟨(core y (hy.trans ha)).1,fun z hz => (core y (hy.trans ha)).2 z (hz.trans ha)⟩
  refine ⟨⟨v,l,inner,fun t ht => (capOK t ht).1,
    (core_pair R D (small _ sub.2.1) capOK).mp lt,sub⟩,?_⟩
  intro j' t
  have sub' := (law b ht.1 x ht.2.1 ht i hi (R.S j) j').1.2.2.2.2.2
  exact ord j' (t.imp_right fun e => ⟨e.1,(meaning R D core sub.2.1 sub'.2.1).mpr e.2⟩)
end
end R5WInternal
