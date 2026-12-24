import R5WTerminalPure
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R5WDescent R5WBranches R5WFreeze R5WInternal
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {x y z g a : X → Old V}

def Packed (H : HeadData V) (x a r z g : Old V) :=
  ¬Mem (part V) x (NatPlus.wObj H) ∧ ∃ u v, Graph.Pair (part V) x a u ∧
    Graph.Pair (part V) u r v ∧ Graph.Pair (part V) v z g

def Prev (H : HeadData V) (x r : Old V) := ∃ a z g, Packed H x a r z g

def Chain (H : HeadData V) (x y : Old V) := ∀ s, Mem (part V) x s →
  (∀ u v, Mem (part V) u s → Prev H u v → Mem (part V) v s) → Mem (part V) y s

def Place (H : HeadData V) (x z : Old V) := (Mem (part V) x (NatPlus.wObj H) ∧ x = z) ∨
  ∃ a r g, Packed H x a r z g

def CopyAt (H : HeadData V) (x z y : Old V) := (Mem (part V) x (NatPlus.wObj H) ∧ y = z) ∨
  ∃ a r t g, Packed H x a r t g ∧ Packed H y a r z g

theorem packed (H : HeadData V) (b : O H) (r : Old V) (i : Num V) (g : Old V) :
    Packed H (pack H b r i g) (obj H b) r (numeral H i) g := by
  refine ⟨?_,_,_,NameCode.pair_spec H _ _,NameCode.pair_spec H _ _,NameCode.pair_spec H _ _⟩
  intro h; obtain ⟨_,e⟩ := NatPlus.numbers H _ h
  exact pack_ne e.symm

section
variable {r s u v w f t p q : Old V} {b : O H} {i : Num V}

theorem Packed.unique (l : Packed H u v r p f) (k : Packed H u w s q t) :
    v = w ∧ r = s ∧ p = q ∧ f = t := by
  obtain ⟨_,_,_,a,h,c⟩ := l
  obtain ⟨_,_,_,d,j,e⟩ := k
  obtain ⟨rfl,rfl⟩ := a.injective d
  obtain ⟨rfl,rfl⟩ := h.injective j
  exact ⟨rfl,rfl,c.injective e⟩

theorem Packed.eq (l : Packed H u v r p f) (k : Packed H w v r p f) : u = w := by
  obtain ⟨_,_,_,a,h,c⟩ := l
  obtain ⟨_,_,_,d,j,e⟩ := k
  obtain rfl := Image.pair_unique H.model c e
  obtain rfl := Image.pair_unique H.model h j
  exact Image.pair_unique H.model a d

theorem place [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} (l : Load R H u i f) : Place H u p ↔ p = numeral H i := by
  rcases l.2 with ⟨rfl,_⟩|⟨b,r,rfl⟩
  · exact ⟨fun h => (h.resolve_right (by rintro ⟨_,_,_,w⟩; exact w.1 (NatPlus.mem H i))).2.symm,
      fun h => .inl ⟨NatPlus.mem H i,h.symm⟩⟩
  have h := packed H b r i f
  refine ⟨fun a => ?_,by rintro rfl; exact .inr ⟨_,_,_,h⟩⟩
  obtain ⟨_,_,_,w⟩ := a.resolve_left fun e => h.1 e.1
  exact (w.unique h).2.2.1

theorem chain_num : Chain H (numeral H i) u ↔ u = numeral H i := by
  obtain ⟨s,h⟩ := Image.double H.model (numeral H i) (numeral H i)
  refine ⟨fun p => ?_,by rintro rfl;exact fun _ m _ => m⟩
  have a := p s ((h _).mpr (.inl rfl)) (by
    rintro t _ m ⟨_,_,_,l⟩
    obtain rfl := ((h t).mp m).elim id id
    exact (l.1 (NatPlus.mem H i)).elim)
  exact ((h _).mp a).elim id id

theorem chain_pack : Chain H (pack H b r i f) u ↔
    u = pack H b r i f ∨ Chain H r u := by
  have h := packed H b r i f
  constructor
  · intro c
    refine or_iff_not_imp_left.mpr fun ne s m l => ?_
    obtain ⟨t,a⟩ := NameCode.adjoin H s (pack H b r i f)
    apply Or.resolve_right ((a u).mp (c t ((a _).mpr (.inr rfl)) ?_)) ne
    rintro w v k ⟨_,_,_,p⟩
    apply (a _).mpr;left
    rcases (a _).mp k with e|rfl
    · exact l _ _ e ⟨_,_,_,p⟩
    exact (p.unique h).2.1.symm ▸ m
  rintro (rfl|c) s m l
  · exact m
  exact c s (l _ _ m ⟨_,_,_,h⟩) l

theorem copy_num : CopyAt H (numeral H i) p u ↔ u = p :=
  ⟨fun c => (c.resolve_right (by rintro ⟨_,_,_,_,l,_⟩;exact l.1 (NatPlus.mem H i))).2,
    fun e => .inl ⟨NatPlus.mem H i,e⟩⟩

theorem copy_pack {j : Num V} : CopyAt H (pack H b r i f) (numeral H j) u ↔ u = pack H b r j f := by
  have h := packed H b r i f
  refine ⟨fun c => ?_,by rintro rfl;exact .inr ⟨_,_,_,_,h,packed H b r j f⟩⟩
  obtain ⟨_,_,_,_,l,t⟩ := c.resolve_left (fun e => h.1 e.1)
  obtain ⟨rfl,rfl,_,rfl⟩ := l.unique h
  exact t.eq (packed ..)
end

theorem packed_form {r : X → Old V} (H : HeadData V) (w : Term Γ x) (d : Term Γ a)
    (l : Term Γ r) (v : Term Γ z) (h : Term Γ g) :
    Form V Γ (fun i => Packed H (x i) (a i) (r i) (z i) (g i)) := by
  refine (Form.mem w (Term.const _)).neg.and (Form.ex H ?_)
  intro Y Δ π k u t
  refine Form.ex H ?_
  intro Z Θ ρ n b p
  let m := k.trans n
  exact (Form.pair (m.term w) (m.term d) (n.term t)).and
    ((Form.pair (n.term t) (m.term l) p).and (Form.pair p (m.term v) (m.term h)))

theorem prev_form (H : HeadData V) (w : Term Γ x) (d : Term Γ y) :
    Form V Γ (fun i => Prev H (x i) (y i)) := by
  refine Form.ex H ?_
  intro Y Δ π k b t
  refine Form.ex H ?_
  intro Z Θ ρ n c p
  refine Form.ex H ?_
  intro T Λ σ m f q
  let l := k.trans (n.trans m)
  exact packed_form H (l.term w) ((n.trans m).term t) (l.term d) (m.term p) q

theorem chain_form (H : HeadData V) (w : Term Γ x) (d : Term Γ y) :
    Form V Γ (fun i => Chain H (x i) (y i)) := by
  refine Form.all H ?_
  intro Y Δ π k s t
  refine (Form.mem (k.term w) t).imp (Form.imp (Form.all H ?_) (Form.mem (k.term d) t))
  intro Z Θ ρ n u p
  refine Form.all H ?_
  intro T Λ σ m v q
  exact (Form.mem (m.term p) ((n.trans m).term t)).imp
    ((prev_form H (m.term p) q).imp (Form.mem q ((n.trans m).term t)))

theorem place_form (H : HeadData V) (w : Term Γ x) (d : Term Γ y) :
    Form V Γ (fun i => Place H (x i) (y i)) := by
  refine ((Form.mem w (Term.const _)).and (Form.eq w d)).or (Form.ex H ?_)
  intro Y Δ π k b t
  refine Form.ex H ?_
  intro Z Θ ρ n c p
  refine Form.ex H ?_
  intro T Λ σ m f q
  let l := k.trans (n.trans m)
  exact packed_form H (l.term w) ((n.trans m).term t) (m.term p) (l.term d) q

theorem copy_form (H : HeadData V) (w : Term Γ x) (d : Term Γ z) (u : Term Γ y) :
    Form V Γ (fun i => CopyAt H (x i) (z i) (y i)) := by
  refine ((Form.mem w (Term.const _)).and (Form.eq u d)).or (Form.ex H ?_)
  intro Y Δ π k b t
  refine Form.ex H ?_
  intro Z Θ ρ n c p
  refine Form.ex H ?_
  intro T Λ σ m f q
  refine Form.ex H ?_
  intro A Ω τ j g v
  let l := k.trans (n.trans (m.trans j))
  have a := (n.trans (m.trans j)).term t
  have r := (m.trans j).term p
  exact (packed_form H (l.term w) a r (j.term q) v).and (packed_form H (l.term u) a r (l.term d) v)
end
end R5WTerminal
